//! Typed construction of a native's result against its declared type.
//!
//! A native describes its result as an [`Out`] tree of plain Rust data and the context builds the value **against the
//! call's declared return type**, node by node: each node must be the shape the declared type has at that position (a
//! list where the type is a `List`, `Some`/`None` where it is the intrinsic `Option`, a string where it is `String`, …),
//! and every element of a list is built against the list's element type. An `Out` names no type, so a native cannot
//! choose what its result is checked against; and it cannot hold a value of a type the declared type does not have at
//! that position (there is no way to put an existing heap value, a handle or a function into an `Out`). A tree whose
//! shape differs from the declared type is refused with `ReturnContract` (an integrity failure of the run) before the
//! value exists: every object built so far is released, nothing escapes.
//!
//! Work and memory are admitted before they are used: the steps for every node are charged before the first object is
//! built, each list's storage is admitted for its exact length before its elements are built (the collection
//! backend's construction path), and each text leaf (a string, an error message) is admitted before its heap text is
//! made (scoped admission, `admit`): a leaf borrows the native's text, so no input-sized text exists before its
//! admission. The recursion follows the declared type, whose nesting the verifier bounds (L4 instantiation depth), and
//! is also refused beyond [`MAX_BUILD_DEPTH`].
//!
//! An `Out` tree is for results of a **bounded** shape: a tree of more than [`MAX_OUT_NODES`] nodes is refused
//! (`ReturnContract`, a defect of the native). A result whose size follows the input (a list with one element per part
//! of a text) is built with a list admission instead, which admits each element before it exists.

use std::rc::Rc;

use pura_bytecode::{ClosedArg, ClosedEntry, Intrinsic, TypeDef, TypeExpr, ValTy};

use super::{prim_ty, NativeCtx};
use crate::collections::{list, Meter};
use crate::native::NativeFailure;
use crate::resources::ErrorObj;
use crate::value::{alloc_or_release, HObj, Value};

/// The deepest result a native may build (a structural bound on the recursion; declared types are shallower).
pub(crate) const MAX_BUILD_DEPTH: u32 = 64;
/// The most nodes an `Out` tree may have (typed construction is for results of a bounded shape; input-sized results use
/// a list admission).
pub(crate) const MAX_OUT_NODES: u64 = 256;

/// A native's result, described in Rust and built by [`NativeCtx::build`] against the declared return type.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Out<'a> {
    // The scalar leaves complete the vocabulary; the current catalog natives build them only in tests.
    #[allow(dead_code)]
    Int(i64),
    #[allow(dead_code)]
    Float(f64),
    #[allow(dead_code)]
    Bool(bool),
    #[allow(dead_code)]
    Unit,
    /// A new string copied from this text (admitted before it is made).
    Str(&'a str),
    /// A new `Error` with a message copied from this text (admitted before it is made).
    Error(&'a str),
    /// A list (the declared type must be a `List`; every element is built against its element type). For a list of a
    /// bounded length only (see the module documentation); the current catalog natives build none.
    #[allow(dead_code)]
    List(Vec<Out<'a>>),
    /// `None` of the declared intrinsic `Option`.
    None,
    /// `Some(x)` of the declared intrinsic `Option`.
    Some(Box<Out<'a>>),
    /// `Ok(x)` of the declared intrinsic `Result`.
    Ok(Box<Out<'a>>),
    /// `Err(x)` of the declared intrinsic `Result`.
    Err(Box<Out<'a>>),
    /// An opaque value of the value type with id `ty` in the run's catalog (the declared type at this position must be
    /// exactly that value type: an opaque value of another type is refused). The current catalog natives build none.
    #[allow(dead_code)]
    Opaque {
        ty: crate::value::OpaqueTy,
        payload: crate::value::OpaquePayload,
    },
}

impl Out<'_> {
    /// The run-time type a node of this kind has when it is not a composite (what a refusal reports as found).
    fn found(&self) -> ValTy {
        match self {
            Out::Int(_) => ValTy::Int,
            Out::Float(_) => ValTy::Float,
            Out::Bool(_) => ValTy::Bool,
            Out::Unit => ValTy::Unit,
            Out::Str(_) => ValTy::Str,
            Out::Error(_) => ValTy::Error,
            Out::List(_) => ValTy::CollKind(pura_bytecode::CollCtor::List),
            Out::Opaque { ty, .. } => ValTy::Opaque(ty.id()),
            // A composite node has no type of its own: it is reported as the unit of the refusal.
            Out::None | Out::Some(_) | Out::Ok(_) | Out::Err(_) => ValTy::Unit,
        }
    }

    /// The number of nodes (each charged one work unit before anything is built), or `None` beyond
    /// [`MAX_BUILD_DEPTH`].
    fn nodes(&self, depth: u32) -> Option<u64> {
        if depth > MAX_BUILD_DEPTH {
            return None;
        }
        Some(match self {
            Out::List(xs) => {
                let mut n = 1u64;
                for x in xs {
                    n = n.checked_add(x.nodes(depth + 1)?)?;
                }
                n
            }
            Out::Some(x) | Out::Ok(x) | Out::Err(x) => x.nodes(depth + 1)?.checked_add(1)?,
            _ => 1,
        })
    }
}

impl NativeCtx<'_> {
    /// Builds `out` against the declared return type (see the module documentation).
    ///
    /// # Errors
    /// `ReturnContract` when the tree's shape differs from the declared type; `StepBudget`, `HeapBytes`,
    /// `HeapObjectLimit`, `CollectionLength` or `HeapStorage` when admission refuses; `HeapIntegrity` on a heap fault.
    pub(crate) fn build(&mut self, out: Out<'_>) -> Result<Value, NativeFailure> {
        if self.heap.fault() {
            return Err(NativeFailure::HeapIntegrity);
        }
        let want = self.declared_ret;
        let Some(nodes) = out.nodes(0).filter(|n| *n <= MAX_OUT_NODES) else {
            return Err(NativeFailure::ReturnContract {
                expected: want,
                found: out.found(),
            });
        };
        {
            let mut m = Meter::start(&mut *self.steps, self.limits).map_err(super::coll::fail)?;
            m.units(nodes).map_err(super::coll::fail)?;
        }
        self.build_at(out, want, 0)
    }

    /// The run-time type of a closed type argument (the verifier's mapping).
    fn arg_val_ty(&self, a: &ClosedArg) -> Option<ValTy> {
        Some(match a {
            ClosedArg::Prim(p) => prim_ty(*p),
            ClosedArg::Ref(id) => match self.instances.get(*id as usize)? {
                ClosedEntry::Instance(_) => ValTy::Composite(*id),
                ClosedEntry::Func(_) => ValTy::Func(*id),
                ClosedEntry::Coll(_) => ValTy::Coll(*id),
            },
        })
    }

    /// For `want` an instance of the intrinsic enum `kind`: the instantiated payload type of `variant` (which has
    /// exactly one parameter payload in both intrinsic enums' payload variants), or `None`.
    pub(super) fn intrinsic_payload(
        &self,
        want: ValTy,
        kind: Intrinsic,
        variant: u32,
    ) -> Option<(u32, Option<ValTy>)> {
        let ValTy::Composite(type_idx) = want else {
            return None;
        };
        let inst = self.instances.get(type_idx as usize)?.as_instance()?;
        let TypeDef::Enum {
            variants,
            intrinsic: Some(k),
            ..
        } = self.type_defs.get(inst.base as usize)?
        else {
            return None;
        };
        if *k != kind {
            return None;
        }
        match variants.get(variant as usize)?.payloads.as_slice() {
            [] => Some((type_idx, None)),
            [TypeExpr::Param(p)] => {
                let t = self.arg_val_ty(inst.args.get(usize::from(*p))?)?;
                Some((type_idx, Some(t)))
            }
            _ => None,
        }
    }

    fn build_at(&mut self, out: Out<'_>, want: ValTy, depth: u32) -> Result<Value, NativeFailure> {
        let refuse = |out: &Out| NativeFailure::ReturnContract {
            expected: want,
            found: out.found(),
        };
        if depth > MAX_BUILD_DEPTH {
            return Err(refuse(&out));
        }
        match (out, want) {
            (Out::Int(i), ValTy::Int) => Ok(Value::Int(i)),
            (Out::Float(x), ValTy::Float) => Ok(Value::Float(x)),
            (Out::Bool(b), ValTy::Bool) => Ok(Value::Bool(b)),
            (Out::Unit, ValTy::Unit) => Ok(Value::Unit),
            (Out::Str(s), ValTy::Str) => self.admit_text(s, 0, HObj::Str),
            (Out::Error(m), ValTy::Error) => {
                self.admit_text(m, std::mem::size_of::<ErrorObj>() as u64, |t| {
                    HObj::Error(Rc::new(ErrorObj::new(t)))
                })
            }
            (Out::Opaque { ty, payload }, ValTy::Opaque(w)) if ty.id() == w => {
                self.alloc(HObj::Opaque { ty, payload })
            }
            (Out::List(xs), ValTy::Coll(id)) => {
                let elem = match self.instances.get(id as usize) {
                    Some(ClosedEntry::Coll(c)) if c.ctor == pura_bytecode::CollCtor::List => {
                        match c.args.first().and_then(|a| self.arg_val_ty(a)) {
                            Some(t) => t,
                            None => return Err(NativeFailure::HeapIntegrity),
                        }
                    }
                    _ => return Err(refuse(&Out::List(xs))),
                };
                self.build_list(xs, elem, depth)
            }
            (Out::None, w) => self.build_variant(w, Intrinsic::Option, 0, None, depth),
            (Out::Some(x), w) => self.build_variant(w, Intrinsic::Option, 1, Some(*x), depth),
            (Out::Ok(x), w) => self.build_variant(w, Intrinsic::Result, 0, Some(*x), depth),
            (Out::Err(x), w) => self.build_variant(w, Intrinsic::Result, 1, Some(*x), depth),
            (out, _) => Err(refuse(&out)),
        }
    }

    /// A list of `xs` built against element type `elem`: storage admitted for exactly `xs.len()` elements first (no
    /// growth afterwards), then each element built and moved in. A refusal releases the list and everything in it.
    fn build_list(
        &mut self,
        xs: Vec<Out<'_>>,
        elem: ValTy,
        depth: u32,
    ) -> Result<Value, NativeFailure> {
        let n = xs.len() as u64;
        let h = {
            // The nodes were charged by `build`; this meter charges the construction's own base step.
            let mut m = Meter::start(&mut *self.steps, self.limits).map_err(super::coll::fail)?;
            list::new(self.heap, n, &mut m).map_err(super::coll::fail)?
        };
        for x in xs {
            let v = match self.build_at(x, elem, depth + 1) {
                Ok(v) => v,
                Err(e) => {
                    self.heap.release(h);
                    return Err(e);
                }
            };
            let mut m = crate::collections::Meter::after_base(&mut *self.steps, self.limits);
            if let Err((e, v)) = list::push(self.heap, &h, v, &mut m) {
                v.release(self.heap);
                self.heap.release(h);
                return Err(super::coll::fail(e));
            }
        }
        Ok(Value::Obj(h))
    }

    /// `variant` of the intrinsic `kind` instance `want`, with `payload` built against the variant's payload type.
    fn build_variant(
        &mut self,
        want: ValTy,
        kind: Intrinsic,
        variant: u32,
        payload: Option<Out<'_>>,
        depth: u32,
    ) -> Result<Value, NativeFailure> {
        let refuse = NativeFailure::ReturnContract {
            expected: want,
            found: ValTy::Unit,
        };
        let Some((type_idx, payload_ty)) = self.intrinsic_payload(want, kind, variant) else {
            return Err(refuse);
        };
        let field = match (payload, payload_ty) {
            (None, None) => None,
            (Some(p), Some(t)) => Some(self.build_at(p, t, depth + 1)?),
            _ => return Err(refuse),
        };
        let mut fields = Vec::new();
        if fields
            .try_reserve_exact(usize::from(field.is_some()))
            .is_err()
        {
            if let Some(f) = field {
                f.release(self.heap);
            }
            return Err(NativeFailure::HeapStorage);
        }
        fields.extend(field);
        alloc_or_release(
            self.heap,
            HObj::Comp {
                type_idx,
                variant,
                fields,
            },
        )
        .map_err(NativeFailure::from_heap)
    }
}

impl NativeCtx<'_> {
    /// A heap text object made by `make` from a copy of `text`, admitted first (`extra` payload bytes beyond the text:
    /// an error's node). The node's steps were charged by `build`.
    fn admit_text(
        &mut self,
        text: &str,
        extra: u64,
        make: impl FnOnce(Rc<str>) -> HObj,
    ) -> Result<Value, NativeFailure> {
        super::admit::admit_text(self.heap, text, extra, make)
    }
}
