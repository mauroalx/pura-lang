//! The call-scoped native context: the run's heap is private to this module, so native
//! implementations (in the parent module) read their arguments only through read-only views and construct results only
//! through the typed constructors below; every constructor is an integrity check point.

use std::io::Write;
use std::rc::Rc;

use pura_bytecode::{ClosedArg, ClosedEntry, PrimTy, TypeDef};

use super::NativeFailure;

mod admit;
mod build;
mod coll;
use crate::limits::Limits;
use crate::resources::{ErrorObj, Handle, HandleFault, HandleTable, Reservation};
#[cfg(test)]
pub(crate) use admit::take_events as take_admission_events;
#[cfg(test)]
pub(crate) use admit::ElemKind;
pub(crate) use admit::{BytesSink, ListAdmission, StrAdmission};
pub(crate) use build::Out;
#[cfg(test)]
pub(crate) use build::MAX_BUILD_DEPTH;
#[cfg(test)]
pub(crate) use coll::get_tally_take;
pub(crate) use coll::Kind as CollKind;
pub(crate) use coll::{
    map_get_fused, map_get_int_scalar, map_remove_fused, map_remove_fused_inl, OptPayload, Scalar,
};
pub(crate) use coll::{member, set_key_int, Member};
#[cfg(test)]
pub(crate) use coll::{GET_SCALAR, GET_SCALAR_OFF};
use pura_bytecode::ValTy;

use crate::value::{alloc_or_release, HObj, Heap, Value};

/// The execution context of one native call (v6): the module's type tables, the output sink, the native's return
/// type resolved for this module, the run's handle table, the limits and the step counter (natives with
/// data-dependent work precharge it under a finite step policy).
pub struct NativeCtx<'a> {
    /// The module's type tables (private: `wrap` validates against them; a native cannot redirect them).
    type_defs: &'a [TypeDef],
    instances: &'a [ClosedEntry],
    // Private: a native cannot repoint these; it reaches the output by reference, the handle table only
    // through reserve/rollback/occupy/state (never the table itself), the step counter only through a charge-only view.
    out: &'a mut dyn Write,
    handles: &'a mut HandleTable,
    limits: &'a Limits,
    steps: &'a mut u64,
    /// For a disposer call: the resource state the VM released from the handle table before the call (`None` when the
    /// handle was already stale). A disposer reaches its resource only through this, so it is released at most once.
    // A disposer call lends the slot it owns; an ordinary call has no slot (`None`), so the context and the ordinary
    // call path own nothing that needs dropping (checked below): building and leaving a context runs no drop code.
    disposing: Option<&'a mut Option<Box<dyn std::any::Any>>>,
    /// The run's heap: natives read arguments and construct results only through it (typed construction).
    heap: &'a mut Heap,
    /// The authoritative declared return type (private: construction and the return check use it, so a native cannot
    /// forge what it is checked against; natives read it through `declared_ret()`).
    declared_ret: ValTy,
    /// The handle table's occupancy count when this call began: only handles issued during the call are freed when a
    /// result is rejected (an argument handle the program still holds is never freed).
    handle_epoch: u64,
}

// The native-call context holds only borrows and plain values: constructing and leaving it runs no drop code.
const _: () = assert!(!std::mem::needs_drop::<NativeCtx<'static>>());

impl<'a> NativeCtx<'a> {
    /// The instance id `wrap` may build for `variant` with a payload of type `payload` (`None`: no payload), or `None`
    /// when the declared return type is not an intrinsic enum instance, the variant does not exist, the payload's
    /// presence does not match the variant, or its type is not the instantiated payload type. O(1).
    fn wrap_target(&self, variant: u32, payload: Option<ValTy>) -> Option<u32> {
        let ValTy::Composite(type_idx) = self.declared_ret else {
            return None;
        };
        let inst = self.instances.get(type_idx as usize)?.as_instance()?;
        let TypeDef::Enum {
            variants,
            intrinsic: Some(_),
            ..
        } = self.type_defs.get(inst.base as usize)?
        else {
            return None;
        };
        let v = variants.get(variant as usize)?;
        match (v.payloads.as_slice(), payload) {
            ([], None) => Some(type_idx),
            ([pura_bytecode::TypeExpr::Param(k)], Some(found)) => {
                let want = match inst.args.get(usize::from(*k))? {
                    ClosedArg::Prim(p) => prim_ty(*p),
                    ClosedArg::Ref(id) => match self.instances.get(*id as usize)? {
                        ClosedEntry::Instance(_) => ValTy::Composite(*id),
                        ClosedEntry::Func(_) => ValTy::Func(*id),
                        ClosedEntry::Coll(_) => ValTy::Coll(*id),
                    },
                };
                // A collection payload carries its kind only; the element types are proven by verification.
                let conforms = match (found, want) {
                    (ValTy::CollKind(k), ValTy::Coll(id)) => matches!(
                        self.instances.get(id as usize),
                        Some(ClosedEntry::Coll(c)) if c.ctor == k
                    ),
                    _ => want == found,
                };
                conforms.then_some(type_idx)
            }
            _ => None,
        }
    }

    /// The context of one native call (built by the interpreter for each call).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        type_defs: &'a [TypeDef],
        instances: &'a [ClosedEntry],
        out: &'a mut dyn Write,
        ret: ValTy,
        handles: &'a mut HandleTable,
        limits: &'a Limits,
        steps: &'a mut u64,
        disposing: Option<&'a mut Option<Box<dyn std::any::Any>>>,
        heap: &'a mut Heap,
    ) -> Self {
        NativeCtx {
            type_defs,
            instances,
            out,
            declared_ret: ret,
            handle_epoch: handles.epoch(),
            handles,
            limits,
            steps,
            disposing,
            heap,
        }
    }

    /// Whether a value's runtime type identity `found` conforms to the declared type `expected`: equal, or a collection
    /// kind against a closed collection type of that constructor (element types are established by verification).
    #[inline]
    pub(crate) fn conforms(&self, found: ValTy, expected: ValTy) -> bool {
        // The common case first (every non-collection return): exact equality.
        if found == expected {
            return true;
        }
        match (found, expected) {
            (ValTy::CollKind(k), ValTy::Coll(id)) => {
                matches!(self.instances.get(id as usize), Some(ClosedEntry::Coll(c)) if c.ctor == k)
            }
            _ => found == expected,
        }
    }

    /// The authoritative declared return type (what the interpreter checks the result against).
    #[must_use]
    pub(crate) fn declared_ret(&self) -> ValTy {
        self.declared_ret
    }

    /// Read-only view of the run's heap (call-scoped): argument inspection and formatting. A view cannot be held
    /// across a construction (the borrow checker forbids it), so a native copies out what it needs first.
    #[must_use]
    pub(crate) fn view(&self) -> &Heap {
        self.heap
    }

    /// The parts `print` needs together: type tables, output, a step charger (charge-only: the counter itself is never
    /// exposed, so a native cannot reset it) and a heap view.
    #[allow(clippy::type_complexity)]
    pub(super) fn print_parts(
        &mut self,
    ) -> (
        &[TypeDef],
        &[ClosedEntry],
        &mut dyn Write,
        StepCharger<'_>,
        &Heap,
    ) {
        (
            self.type_defs,
            self.instances,
            &mut *self.out,
            StepCharger {
                steps: &mut *self.steps,
                limits: self.limits,
            },
            &*self.heap,
        )
    }

    /// The run's output sink.
    pub(crate) fn out(&mut self) -> &mut dyn Write {
        &mut *self.out
    }

    /// Reserves a resource-handle slot (the table itself is never exposed: a native cannot replace or reset it).
    ///
    /// # Errors
    /// The table's own refusal (exhaustion).
    pub(crate) fn handle_reserve(&mut self) -> Result<Reservation, HandleFault> {
        self.handles.reserve()
    }

    /// Returns an unused reservation.
    pub(crate) fn handle_rollback(&mut self, r: Reservation) {
        self.handles.rollback(r);
    }

    /// Occupies a reserved slot with a resource state.
    pub(crate) fn handle_occupy(
        &mut self,
        r: Reservation,
        ty: u16,
        state: Box<dyn std::any::Any>,
    ) -> Handle {
        self.handles.occupy(r, ty, state)
    }

    /// The live resource state of `h`.
    ///
    /// # Errors
    /// A stale or foreign handle.
    pub(crate) fn handle_state(
        &mut self,
        h: Handle,
    ) -> Result<&mut Box<dyn std::any::Any>, HandleFault> {
        self.handles.get_mut(h)
    }

    /// The run's limits.
    #[must_use]
    #[allow(dead_code)] // for natives that need the run's limits
    pub(crate) fn limits(&self) -> &Limits {
        self.limits
    }

    /// Whether this is a disposer call that still holds its resource state.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn is_disposing(&self) -> bool {
        matches!(self.disposing, Some(Some(_)))
    }

    /// For a disposer call: the resource state released before the call, by reference.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn disposing_state(&self) -> Option<&dyn std::any::Any> {
        self.disposing.as_deref().and_then(|d| d.as_deref())
    }

    /// For a disposer call: takes the resource state released before the call (at most once).
    pub(crate) fn take_disposing(&mut self) -> Option<Box<dyn std::any::Any>> {
        self.disposing.as_deref_mut().and_then(Option::take)
    }

    /// Test-only: the context's heap, to build a nested context over the same heap.
    #[cfg(test)]
    pub(crate) fn heap_for_test(&mut self) -> &mut Heap {
        self.heap
    }

    /// Ends ownership of a value the native produced but does not return: heap references are released through the
    /// heap; a resource handle's table slot is freed and its state dropped (as run-end teardown would, but now), so a
    /// rejected result never leaves an occupied, unreachable slot. Only a handle issued during this call is
    /// freed: a pre-existing handle (e.g. an argument echoed back) may still be held by the program and is left alone; a
    /// stale handle frees nothing.
    pub(crate) fn discard(&mut self, v: Value) {
        if let Value::Handle(h) = v {
            self.handles.release_if_issued_since(h, self.handle_epoch);
        } else {
            v.release(self.heap);
        }
    }
    /// A value of the resolved intrinsic `Option`/`Result` return type: `variant` with `payload` (if any).
    pub(super) fn wrap(
        &mut self,
        variant: u32,
        payload: Option<Value>,
    ) -> Result<Value, NativeFailure> {
        // Every native heap operation is an integrity check point, centrally here as in `alloc`.
        if self.heap.fault() {
            if let Some(p) = payload {
                self.discard(p);
            }
            return Err(NativeFailure::HeapIntegrity);
        }
        // The declared intrinsic `Option`/`Result` instance: the variant must exist, the payload must be present
        // exactly when the variant has one, and its type must be the instance's argument for that payload (the
        // verifier fixes intrinsic payloads to `Param(k)`). Every rejection releases the payload (no leak).
        let expected = self.declared_ret;
        let found = match &payload {
            None => ValTy::Unit,
            Some(p) => match p.ty(self.heap) {
                Ok(t) => t,
                Err(_) => {
                    if let Some(p) = payload {
                        p.release(self.heap);
                    }
                    return Err(NativeFailure::HeapIntegrity);
                }
            },
        };
        let Some(type_idx) = self.wrap_target(variant, payload.as_ref().map(|_| found)) else {
            if let Some(p) = payload {
                self.discard(p);
            }
            return Err(NativeFailure::ReturnContract { expected, found });
        };
        let mut fields = Vec::new();
        if fields
            .try_reserve_exact(usize::from(payload.is_some()))
            .is_err()
        {
            if let Some(p) = payload {
                self.discard(p);
            }
            return Err(NativeFailure::HeapStorage);
        }
        // A resource-handle payload is inline (the heap does not own it): on allocation failure its table slot is
        // freed here, so a rejected result never leaves an occupied, unreachable slot.
        let handle = match payload {
            Some(Value::Handle(h)) => Some(h),
            _ => None,
        };
        fields.extend(payload);
        alloc_or_release(
            self.heap,
            HObj::Comp {
                type_idx,
                variant,
                fields,
            },
        )
        .map_err(|e| {
            if let Some(h) = handle {
                self.handles.release_if_issued_since(h, self.handle_epoch);
            }
            NativeFailure::from_heap(e)
        })
    }

    /// Opens the admission of a string result of at most `cap` bytes, charging `work + cap` units first (see
    /// `admit`). While it lives, nothing else allocates through this context.
    ///
    /// # Errors
    /// `StepBudget`, `HeapBytes`, `HeapObjectLimit`, `HeapStorage` or `HeapIntegrity` when admission refuses; nothing
    /// changed in the heap.
    pub(crate) fn admit_str(
        &mut self,
        cap: usize,
        work: u64,
    ) -> Result<StrAdmission<'_>, NativeFailure> {
        StrAdmission::admit(self.heap, self.steps, self.limits, cap, work)
    }

    /// Opens the admission of a list of at most `len` elements against the declared list type `want` (the call's
    /// declared return type, or a payload position of it), charging `work` units first. `opaque` names the opaque
    /// text type the elements may have. A `want` that is not a list of strings or of that opaque type is refused
    /// (`ReturnContract`) before anything is admitted.
    ///
    /// # Errors
    /// As [`admit_str`](NativeCtx::admit_str), plus `CollectionLength` beyond the collection length cap.
    pub(crate) fn admit_list(
        &mut self,
        want: ValTy,
        opaque: Option<crate::value::OpaqueTy>,
        len: u64,
        work: u64,
    ) -> Result<ListAdmission<'_>, NativeFailure> {
        let Some(elem) = admit::list_elem_kind(self.instances, want, opaque) else {
            return Err(NativeFailure::ReturnContract {
                expected: want,
                found: ValTy::CollKind(pura_bytecode::CollCtor::List),
            });
        };
        ListAdmission::admit(self.heap, self.steps, self.limits, elem, len, work)
    }

    /// Opens the admission of a list of at most `len` opaque values of type `ty` that becomes the `Ok` payload of the
    /// declared `Result` (the wrapper is reserved with the list; see `admit`), charging `work` units first. The declared
    /// return type must be a `Result` whose `Ok` type is a list of exactly `ty`; otherwise `ReturnContract`, before
    /// anything is admitted.
    ///
    /// # Errors
    /// As [`admit_list`](NativeCtx::admit_list).
    pub(crate) fn admit_ok_list(
        &mut self,
        ty: crate::value::OpaqueTy,
        len: u64,
        work: u64,
    ) -> Result<ListAdmission<'_>, NativeFailure> {
        let list = ValTy::CollKind(pura_bytecode::CollCtor::List);
        let refused = NativeFailure::ReturnContract {
            expected: self.declared_ret,
            found: list,
        };
        let Some(want) = self.declared_payload(pura_bytecode::Intrinsic::Result, 0) else {
            return Err(refused);
        };
        let Some(elem) = admit::list_elem_kind(self.instances, want, Some(ty)) else {
            return Err(refused);
        };
        let Some(wrapper) = self.wrap_target(0, Some(list)) else {
            return Err(refused);
        };
        ListAdmission::admit_wrapped(self.heap, self.steps, self.limits, elem, len, work, wrapper)
    }

    /// The instantiated payload type of variant `variant` of the declared return type, when the declared return type
    /// is an instance of the intrinsic enum `kind` and that variant has a payload.
    pub(crate) fn declared_payload(
        &self,
        kind: pura_bytecode::Intrinsic,
        variant: u32,
    ) -> Option<ValTy> {
        self.intrinsic_payload(self.declared_ret, kind, variant)
            .and_then(|(_, t)| t)
    }

    /// A new string (typed constructor of the native surface).
    pub(crate) fn new_str(&mut self, s: Rc<str>) -> Result<Value, NativeFailure> {
        self.alloc(HObj::Str(s))
    }

    /// A new opaque value of value type `ty` (its id in the run's catalog) with `payload` (typed constructor of the
    /// native surface). The call's return check compares the object's type with the declared one, so a native that
    /// builds a value of another opaque type than it declares is refused (`ReturnContract`).
    pub(crate) fn new_opaque(
        &mut self,
        ty: crate::value::OpaqueTy,
        payload: crate::value::OpaquePayload,
    ) -> Result<Value, NativeFailure> {
        // A value of a type has the representation the type declares (no other is ever built).
        if payload.repr() != ty.repr() {
            return Err(NativeFailure::ReturnContract {
                expected: self.declared_ret,
                found: ValTy::Opaque(ty.id()),
            });
        }
        self.alloc(HObj::Opaque { ty, payload })
    }

    /// A new `Error` value from an immutable error payload (typed constructor of the native surface).
    pub(crate) fn new_error_obj(&mut self, e: Rc<ErrorObj>) -> Result<Value, NativeFailure> {
        self.alloc(HObj::Error(e))
    }

    /// A new heap object. Private to this module: native implementations construct only through the typed
    /// constructors above (`new_str`, `new_error_obj`, `new_error`, `wrap`), so closures, cells and arbitrary composites
    /// are not constructible by natives, enforced by module privacy.
    fn alloc(&mut self, payload: HObj) -> Result<Value, NativeFailure> {
        // Every native heap operation is an integrity check point.
        if self.heap.fault() {
            crate::rheap::Payload::release_children(payload, &mut |h| self.heap.release(h));
            return Err(NativeFailure::HeapIntegrity);
        }
        alloc_or_release(self.heap, payload).map_err(NativeFailure::from_heap)
    }

    /// A new `Error` value with `msg`.
    pub(super) fn new_error(&mut self, msg: &str) -> Result<Value, NativeFailure> {
        self.alloc(HObj::Error(Rc::new(ErrorObj::new(Rc::from(msg)))))
    }
}

/// The runtime type of a primitive closed argument (the verifier's mapping).
fn prim_ty(p: PrimTy) -> ValTy {
    match p {
        PrimTy::Unit => ValTy::Unit,
        PrimTy::Bool => ValTy::Bool,
        PrimTy::Int => ValTy::Int,
        PrimTy::Float => ValTy::Float,
        PrimTy::Str => ValTy::Str,
        PrimTy::Error => ValTy::Error,
        PrimTy::Handle(id) => ValTy::Handle(id),
        PrimTy::Opaque(id) => ValTy::Opaque(id),
    }
}

/// The load-time form of `NativeCtx::wrap_target`'s checks for an `Option` result that a fused match consumes
/// (`compact::option_match_at`): `Some` exactly when `ret` is an intrinsic enum instance whose variant 0 has no payload
/// and whose variant 1 has one parameter payload (the shape `map_get` and `map_remove` build: `None`, `Some(x)`), and
/// that payload's instantiated type, as `wrap_target` computes it, is an inline scalar (`Int`, `Float`, `Bool`,
/// `Unit`). Any other payload type (a heap value, a handle) is refused: its lifetime could be observed. O(1).
pub(crate) fn opt_payload_of(
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
    ret: ValTy,
) -> Option<OptPayload> {
    let ValTy::Composite(type_idx) = ret else {
        return None;
    };
    let inst = instances.get(type_idx as usize)?.as_instance()?;
    let TypeDef::Enum {
        variants,
        intrinsic: Some(pura_bytecode::Intrinsic::Option),
        ..
    } = type_defs.get(inst.base as usize)?
    else {
        return None;
    };
    if variants.len() != 2 {
        return None;
    }
    let ([], [pura_bytecode::TypeExpr::Param(k)]) = (
        variants.first()?.payloads.as_slice(),
        variants.get(1)?.payloads.as_slice(),
    ) else {
        return None;
    };
    let ClosedArg::Prim(p) = inst.args.get(usize::from(*k))? else {
        return None;
    };
    let want = prim_ty(*p);
    matches!(want, ValTy::Int | ValTy::Float | ValTy::Bool | ValTy::Unit)
        .then_some(OptPayload { want })
}

/// A charge-only view of the run's step counter (`print`'s data-dependent precharge).
pub(super) struct StepCharger<'s> {
    steps: &'s mut u64,
    limits: &'s Limits,
}

impl StepCharger<'_> {
    /// Charges `n` steps under the run's policy.
    ///
    /// # Errors
    /// The step budget is exhausted.
    pub(super) fn charge(&mut self, n: u64) -> Result<(), NativeFailure> {
        crate::exec::charge_steps(self.steps, self.limits, n).map_err(|_| NativeFailure::StepBudget)
    }
}

/// The capability of a **leaf** native: typed reads of the run's heap, typed construction, and
/// the context's collection operations (which charge the run's step counter and respect its limits) — and nothing else:
/// no output sink, no resource table, no disposal state, no frame, code or interpreter access. A leaf implementation
/// receives only this, so a leaf that reaches the embedder does not compile. Built only by the host's dispatch.
pub(crate) struct LeafCtx<'c, 'a>(&'c mut NativeCtx<'a>);

impl<'c, 'a> LeafCtx<'c, 'a> {
    pub(super) fn new(ctx: &'c mut NativeCtx<'a>) -> Self {
        LeafCtx(ctx)
    }
    pub(crate) fn view(&self) -> &Heap {
        self.0.view()
    }
    pub(crate) fn new_str(&mut self, s: Rc<str>) -> Result<Value, NativeFailure> {
        self.0.new_str(s)
    }
    pub(crate) fn new_error_obj(&mut self, e: Rc<ErrorObj>) -> Result<Value, NativeFailure> {
        self.0.new_error_obj(e)
    }
    pub(crate) fn new_opaque(
        &mut self,
        ty: crate::value::OpaqueTy,
        payload: crate::value::OpaquePayload,
    ) -> Result<Value, NativeFailure> {
        self.0.new_opaque(ty, payload)
    }
    pub(crate) fn build(&mut self, out: Out) -> Result<Value, NativeFailure> {
        self.0.build(out)
    }
    pub(crate) fn declared_ret(&self) -> ValTy {
        self.0.declared_ret()
    }
    pub(crate) fn declared_payload(
        &self,
        kind: pura_bytecode::Intrinsic,
        variant: u32,
    ) -> Option<ValTy> {
        self.0.declared_payload(kind, variant)
    }
    pub(crate) fn admit_list(
        &mut self,
        want: ValTy,
        opaque: Option<crate::value::OpaqueTy>,
        len: u64,
        work: u64,
    ) -> Result<ListAdmission<'_>, NativeFailure> {
        self.0.admit_list(want, opaque, len, work)
    }
    pub(super) fn wrap(
        &mut self,
        variant: u32,
        payload: Option<Value>,
    ) -> Result<Value, NativeFailure> {
        self.0.wrap(variant, payload)
    }
    pub(crate) fn coll_clear(&mut self, c: &Value, k: CollKind) -> Result<Value, NativeFailure> {
        self.0.coll_clear(c, k)
    }
    pub(crate) fn coll_clone(&mut self, c: &Value, k: CollKind) -> Result<Value, NativeFailure> {
        self.0.coll_clone(c, k)
    }
    pub(crate) fn list_remove(&mut self, xs: &Value, i: &Value) -> Result<Value, NativeFailure> {
        self.0.list_remove(xs, i)
    }
    pub(crate) fn list_get(&mut self, xs: &Value, i: &Value) -> Result<Value, NativeFailure> {
        self.0.list_get(xs, i)
    }
    pub(crate) fn map_get(&mut self, mv: &Value, k: &Value) -> Result<Value, NativeFailure> {
        self.0.map_get(mv, k)
    }
    pub(crate) fn map_insert(
        &mut self,
        mv: &Value,
        k: &Value,
        v: &Value,
    ) -> Result<Value, NativeFailure> {
        self.0.map_insert(mv, k, v)
    }
    pub(crate) fn map_remove(&mut self, mv: &Value, k: &Value) -> Result<Value, NativeFailure> {
        self.0.map_remove(mv, k)
    }
    pub(crate) fn set_from(&mut self, xs: &Value) -> Result<Value, NativeFailure> {
        self.0.set_from(xs)
    }
}
