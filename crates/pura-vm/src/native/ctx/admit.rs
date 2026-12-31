//! Scoped admission: a native admits the memory and work of an input-sized result **before** it builds anything, and
//! builds it only through the admission.
//!
//! The builder **is** the admission: [`StrAdmission`] and [`ListAdmission`] own the heap reservation and borrow the
//! run's heap mutably for as long as they live, so no other allocation can go through the native's context while a
//! result is being built (the borrow checker refuses it), and the builder cannot outlive its admission.
//!
//! * **Refusal before effects.** Opening an admission charges its work, then reserves one object and its payload
//!   bytes (a refusal changes no heap count), and only then allocates the Rust buffer, sized exactly. No
//!   input-dependent allocation happens before the reservation succeeds.
//! * **Bounded building.** A builder never grows beyond what was admitted: appending past the admitted capacity, or
//!   pushing more elements than admitted, is an integrity failure of the native (`HeapIntegrity`), with nothing
//!   installed.
//! * **Cancel releases exactly.** Dropping a builder without finishing it drops the buffer first and then returns the
//!   reservation (a list admission releases the list and every element already pushed): the heap's counts are as
//!   before the admission.
//! * **Finish transfers ownership and charge.** Finishing converts the reservation into the object's charge in one
//!   step (`Heap::alloc` with the builder's own reservation; no second admission and no window). For a string, the
//!   copy from the builder's buffer into the shared string the heap holds momentarily needs both (the old and the new
//!   storage): that copy is admitted, as bytes, while the reservation still covers the buffer.
//! * **Mid-failure.** Any failure while building or finishing leaves the accounting as it was before the admission.
//! * **Wrapped results.** A list built as the `Ok` payload of the declared `Result` reserves its wrapper object when
//!   the admission opens (before the list), so finishing installs the wrapper from that reservation: no admission can
//!   be refused after the list was built.
//! * **Opaque elements.** An opaque element is built only in the representation its type declares (a text or a byte
//!   string); another representation is refused (`ReturnContract`) before anything is admitted.

use std::rc::Rc;

use pura_bytecode::ValTy;

use super::coll::fail;
use crate::collections::{list, Meter};
use crate::limits::Limits;
use crate::native::NativeFailure;
use crate::rheap::Reservation;
use crate::value::{HObj, Handle, Heap, OpaquePayload, OpaqueTy, Value};

// Test-only record of the admission events on this thread, in order (path and ordering evidence).
#[cfg(test)]
thread_local! {
    pub(crate) static EVENTS: std::cell::RefCell<Vec<&'static str>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[inline(always)]
fn event(_e: &'static str) {
    #[cfg(test)]
    EVENTS.with(|v| v.borrow_mut().push(_e));
}

/// Test-only: takes the admission events recorded on this thread.
#[cfg(test)]
pub(crate) fn take_events() -> Vec<&'static str> {
    EVENTS.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

/// Charges the work of an admission before anything else happens: the operation's base step and `work + cap` units
/// (the input it reads and the bytes it writes; 64 units per step, as collection operations).
fn charge(steps: &mut u64, limits: &Limits, work: u64, cap: u64) -> Result<(), NativeFailure> {
    let mut m = Meter::start(steps, limits).map_err(fail)?;
    let units = work.checked_add(cap).ok_or(NativeFailure::StepBudget)?;
    m.units(units).map_err(fail)
}

/// A string being built under a reservation, without a heap borrow of its own (the admissions below hold it).
struct PendingStr {
    reservation: Option<Reservation>,
    buf: String,
    cap: usize,
}

impl PendingStr {
    /// Reserves one object of `cap` payload bytes, then allocates the buffer (in that order: a refusal allocates
    /// nothing).
    fn admit(heap: &mut Heap, cap: usize) -> Result<PendingStr, NativeFailure> {
        PendingStr::admit_with(heap, cap, 0)
    }

    /// As [`admit`](PendingStr::admit), reserving `extra` payload bytes beyond the text (the object the text is
    /// installed in, when it is more than the text).
    fn admit_with(heap: &mut Heap, cap: usize, extra: u64) -> Result<PendingStr, NativeFailure> {
        if heap.fault() {
            return Err(NativeFailure::HeapIntegrity);
        }
        let bytes = u64::try_from(cap)
            .ok()
            .and_then(|b| b.checked_add(extra))
            .ok_or(NativeFailure::HeapBytes)?;
        let r = heap.reserve(bytes).map_err(NativeFailure::from_heap)?;
        event("reserve");
        let mut buf = String::new();
        if buf.try_reserve_exact(cap).is_err() {
            heap.unreserve(r);
            event("unreserve");
            return Err(NativeFailure::HeapStorage);
        }
        event("buffer");
        Ok(PendingStr {
            reservation: Some(r),
            buf,
            cap,
        })
    }

    fn push_str(&mut self, s: &str) -> Result<(), NativeFailure> {
        if s.len() > self.cap - self.buf.len() {
            return Err(NativeFailure::HeapIntegrity);
        }
        self.buf.push_str(s);
        Ok(())
    }

    fn push_char(&mut self, c: char) -> Result<(), NativeFailure> {
        if c.len_utf8() > self.cap - self.buf.len() {
            return Err(NativeFailure::HeapIntegrity);
        }
        self.buf.push(c);
        Ok(())
    }

    /// Installs the text as a heap object built by `make`, converting the reservation into its charge. The copy into
    /// the shared string is admitted first, as bytes, while the reservation still covers the buffer.
    fn finish(
        &mut self,
        heap: &mut Heap,
        make: impl FnOnce(Rc<str>) -> HObj,
    ) -> Result<Handle, NativeFailure> {
        let Some(r) = self.reservation.take() else {
            return Err(NativeFailure::HeapIntegrity);
        };
        let len = self.buf.len() as u64;
        if let Err(e) = heap.admit_transient_bytes(len) {
            self.buf = String::new();
            heap.unreserve(r);
            event("unreserve");
            return Err(NativeFailure::from_heap(e));
        }
        event("copy");
        let text: Rc<str> = Rc::from(std::mem::take(&mut self.buf));
        match heap.alloc(r, make(text)) {
            Ok(h) => {
                event("alloc");
                Ok(h)
            }
            // `alloc` returned its own reservation; the payload owns no handle.
            Err((e, _payload)) => Err(NativeFailure::from_heap(e)),
        }
    }

    /// Drops the buffer, then returns the reservation (if it was not consumed).
    fn cancel(&mut self, heap: &mut Heap) {
        self.buf = String::new();
        if let Some(r) = self.reservation.take() {
            heap.unreserve(r);
            event("unreserve");
        }
    }
}

/// A heap object made by `make` from a copy of `text`, admitted before the copy exists (`extra` payload bytes beyond
/// the text). The caller charged the work.
pub(super) fn admit_text(
    heap: &mut Heap,
    text: &str,
    extra: u64,
    make: impl FnOnce(Rc<str>) -> HObj,
) -> Result<Value, NativeFailure> {
    let mut p = PendingStr::admit_with(heap, text.len(), extra)?;
    let r = p.push_str(text).and_then(|()| p.finish(heap, make));
    p.cancel(heap);
    r.map(Value::Obj)
}

/// A byte string being built under a reservation (the bytes counterpart of [`PendingStr`]).
struct PendingBytes {
    reservation: Option<Reservation>,
    buf: Vec<u8>,
    cap: usize,
}

impl PendingBytes {
    /// Reserves one object of `cap` payload bytes, then allocates the buffer (a refusal allocates nothing).
    fn admit(heap: &mut Heap, cap: usize) -> Result<PendingBytes, NativeFailure> {
        if heap.fault() {
            return Err(NativeFailure::HeapIntegrity);
        }
        let bytes = u64::try_from(cap).map_err(|_| NativeFailure::HeapBytes)?;
        let r = heap.reserve(bytes).map_err(NativeFailure::from_heap)?;
        event("reserve");
        let mut buf = Vec::new();
        if buf.try_reserve_exact(cap).is_err() {
            heap.unreserve(r);
            event("unreserve");
            return Err(NativeFailure::HeapStorage);
        }
        event("buffer");
        Ok(PendingBytes {
            reservation: Some(r),
            buf,
            cap,
        })
    }

    fn push(&mut self, b: &[u8]) -> Result<(), NativeFailure> {
        if b.len() > self.cap - self.buf.len() {
            return Err(NativeFailure::HeapIntegrity);
        }
        self.buf.extend_from_slice(b);
        Ok(())
    }

    /// Installs the bytes as a heap object built by `make`, converting the reservation into its charge; the copy into
    /// the shared byte string is admitted first, as bytes, while the reservation still covers the buffer.
    fn finish(
        &mut self,
        heap: &mut Heap,
        make: impl FnOnce(Rc<[u8]>) -> HObj,
    ) -> Result<Handle, NativeFailure> {
        let Some(r) = self.reservation.take() else {
            return Err(NativeFailure::HeapIntegrity);
        };
        let len = self.buf.len() as u64;
        if let Err(e) = heap.admit_transient_bytes(len) {
            self.buf = Vec::new();
            heap.unreserve(r);
            event("unreserve");
            return Err(NativeFailure::from_heap(e));
        }
        event("copy");
        let bytes: Rc<[u8]> = Rc::from(std::mem::take(&mut self.buf));
        match heap.alloc(r, make(bytes)) {
            Ok(h) => {
                event("alloc");
                Ok(h)
            }
            // `alloc` returned its own reservation; the payload owns no handle.
            Err((e, _payload)) => Err(NativeFailure::from_heap(e)),
        }
    }

    /// Drops the buffer, then returns the reservation (if it was not consumed).
    fn cancel(&mut self, heap: &mut Heap) {
        self.buf = Vec::new();
        if let Some(r) = self.reservation.take() {
            heap.unreserve(r);
            event("unreserve");
        }
    }
}

/// The sink a native fills one admitted byte-string element through (it cannot grow beyond the admission).
pub(crate) struct BytesSink<'p>(&'p mut PendingBytes);

impl BytesSink<'_> {
    /// Appends `b`; more than the admitted capacity is an integrity failure (nothing appended).
    pub(crate) fn push(&mut self, b: &[u8]) -> Result<(), NativeFailure> {
        self.0.push(b)
    }

    /// The bytes appended so far.
    pub(crate) fn len(&self) -> usize {
        self.0.buf.len()
    }
}

/// The admission of one string result of at most `cap` bytes (see the module documentation).
pub(crate) struct StrAdmission<'h> {
    heap: &'h mut Heap,
    pending: PendingStr,
}

impl<'h> StrAdmission<'h> {
    /// Charges `work + cap` units, then reserves and allocates (see the module documentation).
    pub(crate) fn admit(
        heap: &'h mut Heap,
        steps: &mut u64,
        limits: &Limits,
        cap: usize,
        work: u64,
    ) -> Result<StrAdmission<'h>, NativeFailure> {
        charge(steps, limits, work, cap as u64)?;
        let pending = PendingStr::admit(heap, cap)?;
        Ok(StrAdmission { heap, pending })
    }

    /// Appends `s`; more than the admitted capacity is an integrity failure (nothing appended).
    pub(crate) fn push_str(&mut self, s: &str) -> Result<(), NativeFailure> {
        self.pending.push_str(s)
    }

    /// Appends `c`; more than the admitted capacity is an integrity failure (nothing appended).
    pub(crate) fn push_char(&mut self, c: char) -> Result<(), NativeFailure> {
        self.pending.push_char(c)
    }

    /// Installs the string in the heap (ownership and charge transferred to the heap object).
    pub(crate) fn finish(mut self) -> Result<Value, NativeFailure> {
        self.pending.finish(self.heap, HObj::Str).map(Value::Obj)
    }
}

impl Drop for StrAdmission<'_> {
    fn drop(&mut self) {
        self.pending.cancel(self.heap);
    }
}

/// What the elements of an admitted list are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ElemKind {
    Str,
    Opaque(OpaqueTy),
}

/// The admission of one list result of at most `len` elements, built against the declared list type (see the module
/// documentation). The list object and its element storage, for exactly `len` elements, are admitted when it opens;
/// each element is admitted before it is built.
pub(crate) struct ListAdmission<'h> {
    heap: &'h mut Heap,
    steps: &'h mut u64,
    limits: &'h Limits,
    list: Option<Handle>,
    elem: ElemKind,
    remaining: u64,
    /// For a list built as the payload of the declared `Result`'s `Ok`: the reservation of the wrapper object and the
    /// wrapper's instance id (see the module documentation).
    wrapper: Option<(Reservation, u32)>,
}

/// The heap payload bytes of an `Ok`/`Some` wrapper with one field (what `HObj::Comp` charges for it).
const WRAPPER_BYTES: u64 = std::mem::size_of::<Value>() as u64;

impl<'h> ListAdmission<'h> {
    /// Charges `work` units, then admits the list of `len` elements (refused beyond the collection length cap).
    pub(crate) fn admit(
        heap: &'h mut Heap,
        steps: &'h mut u64,
        limits: &'h Limits,
        elem: ElemKind,
        len: u64,
        work: u64,
    ) -> Result<ListAdmission<'h>, NativeFailure> {
        if heap.fault() {
            return Err(NativeFailure::HeapIntegrity);
        }
        let h = {
            let mut m = Meter::start(steps, limits).map_err(fail)?;
            m.units(work).map_err(fail)?;
            list::new(heap, len, &mut m).map_err(fail)?
        };
        event("list");
        Ok(ListAdmission {
            heap,
            steps,
            limits,
            list: Some(h),
            elem,
            remaining: len,
            wrapper: None,
        })
    }

    /// As [`admit`](ListAdmission::admit), for a list that becomes the payload of variant `variant` of instance
    /// `wrapper` (the declared `Result`, checked by the caller): the wrapper object is reserved first, then the list is
    /// admitted; a refusal of either changes nothing.
    pub(crate) fn admit_wrapped(
        heap: &'h mut Heap,
        steps: &'h mut u64,
        limits: &'h Limits,
        elem: ElemKind,
        len: u64,
        work: u64,
        wrapper: u32,
    ) -> Result<ListAdmission<'h>, NativeFailure> {
        if heap.fault() {
            return Err(NativeFailure::HeapIntegrity);
        }
        // One meter for the whole opening, as `admit`: the base step and the work first, then the list's units.
        let h = {
            let mut m = Meter::start(steps, limits).map_err(fail)?;
            m.units(work).map_err(fail)?;
            let r = heap
                .reserve(WRAPPER_BYTES)
                .map_err(NativeFailure::from_heap)?;
            event("wrapper");
            match list::new(heap, len, &mut m) {
                Ok(h) => (h, r),
                Err(e) => {
                    heap.unreserve(r);
                    event("unreserve");
                    return Err(fail(e));
                }
            }
        };
        let (h, r) = h;
        event("list");
        Ok(ListAdmission {
            heap,
            steps,
            limits,
            list: Some(h),
            elem,
            remaining: len,
            wrapper: Some((r, wrapper)),
        })
    }

    /// Admits one more element of at most `cap` bytes of text, builds it with `fill`, and pushes it. A refusal or a
    /// failure of `fill` leaves the list as it was (the element's reservation is returned).
    fn push_text(
        &mut self,
        kind: ElemKind,
        cap: usize,
        fill: impl FnOnce(&mut PendingStr) -> Result<(), NativeFailure>,
    ) -> Result<(), NativeFailure> {
        if self.elem != kind || self.remaining == 0 || self.list.is_none() {
            return Err(NativeFailure::HeapIntegrity);
        }
        charge(self.steps, self.limits, 0, cap as u64)?;
        let mut p = PendingStr::admit(self.heap, cap)?;
        if let Err(e) = fill(&mut p) {
            p.cancel(self.heap);
            return Err(e);
        }
        let installed = match kind {
            ElemKind::Str => p.finish(self.heap, HObj::Str),
            ElemKind::Opaque(ty) => p.finish(self.heap, |t| HObj::Opaque {
                ty,
                payload: OpaquePayload::Text(t),
            }),
        };
        let v = match installed {
            Ok(e) => Value::Obj(e),
            Err(e) => {
                p.cancel(self.heap);
                return Err(e);
            }
        };
        self.push_built(v)
    }

    /// Pushes an element already built under its own admission (the list's storage was admitted when it opened).
    fn push_built(&mut self, v: Value) -> Result<(), NativeFailure> {
        let Some(h) = self.list.as_ref() else {
            v.release(self.heap);
            return Err(NativeFailure::HeapIntegrity);
        };
        let mut m = Meter::after_base(self.steps, self.limits);
        if let Err((e, v)) = list::push(self.heap, h, v, &mut m) {
            v.release(self.heap);
            return Err(fail(e));
        }
        self.remaining -= 1;
        Ok(())
    }

    /// Admits one more opaque element of type `ty`, a byte string of at most `cap` bytes, builds it with `fill`, and
    /// pushes it. `ty` must be the list's element type and declare the byte-string representation (otherwise
    /// `ReturnContract`, before anything is admitted). A refusal or a failure of `fill` leaves the list as it was.
    pub(crate) fn push_opaque_bytes<E: From<NativeFailure>>(
        &mut self,
        ty: OpaqueTy,
        cap: usize,
        fill: impl FnOnce(&mut BytesSink<'_>) -> Result<(), E>,
    ) -> Result<(), E> {
        if self.elem != ElemKind::Opaque(ty) || ty.repr() != pura_natives::ValueRepr::Bytes {
            return Err(NativeFailure::ReturnContract {
                expected: self.elem_ty(),
                found: ValTy::Opaque(ty.id()),
            }
            .into());
        }
        if self.remaining == 0 || self.list.is_none() {
            return Err(NativeFailure::HeapIntegrity.into());
        }
        charge(self.steps, self.limits, 0, cap as u64)?;
        let mut p = PendingBytes::admit(self.heap, cap)?;
        if let Err(e) = fill(&mut BytesSink(&mut p)) {
            p.cancel(self.heap);
            return Err(e);
        }
        let installed = p.finish(self.heap, |b| HObj::Opaque {
            ty,
            payload: OpaquePayload::Bytes(b),
        });
        let v = match installed {
            Ok(e) => Value::Obj(e),
            Err(e) => {
                p.cancel(self.heap);
                return Err(e.into());
            }
        };
        Ok(self.push_built(v)?)
    }

    /// The element type, as a refusal reports it.
    fn elem_ty(&self) -> ValTy {
        match self.elem {
            ElemKind::Str => ValTy::Str,
            ElemKind::Opaque(t) => ValTy::Opaque(t.id()),
        }
    }

    /// Pushes a string element copied from `s` (admitted before it is built).
    pub(crate) fn push_str(&mut self, s: &str) -> Result<(), NativeFailure> {
        self.push_text(ElemKind::Str, s.len(), |p| p.push_str(s))
    }

    /// Pushes an opaque text element of type `ty` copied from `s` (admitted before it is built). `ty` must declare the
    /// text representation (otherwise `ReturnContract`, before anything is admitted).
    pub(crate) fn push_opaque_text(&mut self, ty: OpaqueTy, s: &str) -> Result<(), NativeFailure> {
        if ty.repr() != pura_natives::ValueRepr::Text {
            return Err(NativeFailure::ReturnContract {
                expected: self.elem_ty(),
                found: ValTy::Opaque(ty.id()),
            });
        }
        self.push_text(ElemKind::Opaque(ty), s.len(), |p| p.push_str(s))
    }

    /// Test-only: the heap the admission holds, read-only.
    #[cfg(test)]
    pub(crate) fn heap_for_test(&self) -> &Heap {
        self.heap
    }

    /// The finished list (ownership transferred to the caller; its charge was made when it was admitted), installed in
    /// its wrapper from the wrapper's reservation when the admission has one.
    pub(crate) fn finish(mut self) -> Result<Value, NativeFailure> {
        let Some(h) = self.list.take() else {
            return Err(NativeFailure::HeapIntegrity);
        };
        event("list_done");
        let Some((r, type_idx)) = self.wrapper.take() else {
            return Ok(Value::Obj(h));
        };
        let mut fields = Vec::new();
        if fields.try_reserve_exact(1).is_err() {
            self.heap.unreserve(r);
            self.heap.release(h);
            return Err(NativeFailure::HeapStorage);
        }
        fields.push(Value::Obj(h));
        let payload = HObj::Comp {
            type_idx,
            variant: 0,
            fields,
        };
        match self.heap.alloc(r, payload) {
            Ok(w) => {
                event("wrapped");
                Ok(Value::Obj(w))
            }
            // `alloc` returned its own reservation; the list is released with the refused payload.
            Err((e, payload)) => {
                crate::rheap::Payload::release_children(payload, &mut |c| self.heap.release(c));
                Err(NativeFailure::from_heap(e))
            }
        }
    }
}

impl Drop for ListAdmission<'_> {
    fn drop(&mut self) {
        if let Some(h) = self.list.take() {
            self.heap.release(h);
            event("list_release");
        }
        if let Some((r, _)) = self.wrapper.take() {
            self.heap.unreserve(r);
            event("unreserve");
        }
    }
}

/// The list element kind a declared list type admits, or `None` when `want` is not a list of strings or of an opaque
/// text type (the only element kinds the admission builds).
pub(crate) fn list_elem_kind(
    instances: &[pura_bytecode::ClosedEntry],
    want: ValTy,
    opaque: Option<OpaqueTy>,
) -> Option<ElemKind> {
    let ValTy::Coll(id) = want else {
        return None;
    };
    let pura_bytecode::ClosedEntry::Coll(c) = instances.get(id as usize)? else {
        return None;
    };
    if c.ctor != pura_bytecode::CollCtor::List {
        return None;
    }
    match c.args.first()? {
        pura_bytecode::ClosedArg::Prim(pura_bytecode::PrimTy::Str) => Some(ElemKind::Str),
        pura_bytecode::ClosedArg::Prim(pura_bytecode::PrimTy::Opaque(i)) => {
            opaque.filter(|t| t.id() == *i).map(ElemKind::Opaque)
        }
        _ => None,
    }
}
