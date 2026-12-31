//! Export of a run's result to host values: before the run's heap is torn down, the result is
//! copied out of the heap as a self-contained graph that preserves sharing (an object reachable through several paths
//! is exported once) and cycles (through cells). The traversal is iterative, visits each reachable object once (bounded
//! by the live graph, itself bounded by `max_objects`), reads the heap without changing it, and allocates fallibly: a
//! refused allocation is `HeapStorageUnavailable` (ResourceLimit). Strings and `Error` values are shared immutable
//! payloads (`Rc` clones); type environments of function values and closures are exported as their closed type
//! arguments. Crate-internal: `run`'s entry returns `Unit`; no public API changes.

use std::collections::HashMap;
use std::rc::Rc;

use pura_bytecode::ClosedArg;

use crate::error::VmError;
use crate::resources::ErrorObj;
use crate::value::{HObj, Heap, TypeEnvs, Value};

/// An exported value: inline, or a reference to a node of the export graph.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum EVal {
    Int(i64),
    Float(f64),
    Bool(bool),
    Unit,
    /// A plain function value with its closed type arguments (`None`: non-generic).
    Func {
        func: u32,
        sig: u32,
        targs: Option<Rc<Vec<ClosedArg>>>,
    },
    Handle(crate::resources::Handle),
    /// Node `i` of [`Exported::nodes`].
    Ref(u32),
}

/// One exported heap object (equality: `Error` payloads compare by identity of the shared immutable payload).
#[derive(Clone, Debug)]
pub(crate) enum ENode {
    Str(Rc<str>),
    Comp {
        type_idx: u32,
        variant: u32,
        fields: Vec<EVal>,
    },
    Cell(EVal),
    Closure {
        func: u32,
        sig: u32,
        targs: Option<Rc<Vec<ClosedArg>>>,
        caps: Vec<EVal>,
    },
    Error(Rc<ErrorObj>),
    /// An opaque value: its value-type id and its immutable payload (shared).
    Opaque {
        ty: crate::value::OpaqueTy,
        payload: crate::value::OpaquePayload,
    },
}

impl PartialEq for ENode {
    fn eq(&self, other: &Self) -> bool {
        use ENode as N;
        match (self, other) {
            (N::Str(a), N::Str(b)) => a == b,
            (N::Opaque { ty: a, payload: p }, N::Opaque { ty: b, payload: q }) => a == b && p == q,
            (
                N::Comp {
                    type_idx: a,
                    variant: b,
                    fields: c,
                },
                N::Comp {
                    type_idx: x,
                    variant: y,
                    fields: z,
                },
            ) => a == x && b == y && c == z,
            (N::Cell(a), N::Cell(b)) => a == b,
            (
                N::Closure {
                    func: a,
                    sig: b,
                    targs: c,
                    caps: d,
                },
                N::Closure {
                    func: w,
                    sig: x,
                    targs: y,
                    caps: z,
                },
            ) => a == w && b == x && c == y && d == z,
            (N::Error(a), N::Error(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

/// A run's exported result: the root value and the objects it reaches (node 0 is the root object when the root is a
/// reference), each exactly once.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Exported {
    pub(crate) root: EVal,
    pub(crate) nodes: Vec<ENode>,
}

impl Exported {
    /// The result as an inline [`Value`], if it is one.
    pub(crate) fn into_inline(self) -> Option<Value> {
        Some(match self.root {
            EVal::Int(x) => Value::Int(x),
            EVal::Float(x) => Value::Float(x),
            EVal::Bool(x) => Value::Bool(x),
            EVal::Unit => Value::Unit,
            EVal::Handle(h) => Value::Handle(h),
            EVal::Func {
                func,
                sig,
                targs: None,
            } => Value::Func(crate::value::PlainFunc { func, sig, tenv: 0 }),
            EVal::Func { .. } | EVal::Ref(_) => return None,
        })
    }
}

fn oom(_: std::collections::TryReserveError) -> VmError {
    VmError::HeapStorageUnavailable
}

/// Discovery state: heap slot → node id, and the slot of each node id (in id order).
struct Walk<'h> {
    heap: &'h Heap,
    tenvs: &'h TypeEnvs,
    ids: HashMap<u32, u32>,
    order: Vec<u32>,
}

impl Walk<'_> {
    /// The exported form of `v`; a newly reached object gets the next node id (built later, in id order).
    fn val(&mut self, v: &Value) -> Result<EVal, VmError> {
        Ok(match v {
            Value::Int(x) => EVal::Int(*x),
            Value::Float(x) => EVal::Float(*x),
            Value::Bool(x) => EVal::Bool(*x),
            Value::Unit => EVal::Unit,
            Value::Handle(h) => EVal::Handle(*h),
            // Collections and weak references are not exported in A5 (no exported form; fail closed, like a
            // collection object below).
            Value::Weak(_) => return Err(VmError::HeapIntegrity),
            Value::Func(f) => EVal::Func {
                func: f.func,
                sig: f.sig,
                targs: self.tenvs.get(f.tenv).cloned(),
            },
            Value::Obj(h) => {
                let slot = self.heap.index_of(h).map_err(|_| VmError::HeapIntegrity)?;
                if let Some(&id) = self.ids.get(&slot) {
                    return Ok(EVal::Ref(id));
                }
                let id =
                    u32::try_from(self.order.len()).map_err(|_| VmError::HeapStorageUnavailable)?;
                self.ids.try_reserve(1).map_err(oom)?;
                self.order.try_reserve(1).map_err(oom)?;
                self.ids.insert(slot, id);
                self.order.push(slot);
                EVal::Ref(id)
            }
        })
    }

    fn vals(&mut self, vs: &[Value]) -> Result<Vec<EVal>, VmError> {
        let mut out = Vec::new();
        out.try_reserve_exact(vs.len()).map_err(oom)?;
        for v in vs {
            out.push(self.val(v)?);
        }
        Ok(out)
    }
}

/// Exports `v` from `heap` (see the module documentation).
///
/// # Errors
/// [`VmError::HeapIntegrity`] for an invalid reference (the fault is latched), or [`VmError::HeapStorageUnavailable`].
pub(crate) fn export(v: &Value, heap: &Heap, tenvs: &TypeEnvs) -> Result<Exported, VmError> {
    let mut w = Walk {
        heap,
        tenvs,
        ids: HashMap::new(),
        order: Vec::new(),
    };
    let root = w.val(v)?;
    let mut nodes: Vec<ENode> = Vec::new();
    let mut k = 0;
    while k < w.order.len() {
        let obj = heap.get_at(w.order[k]).ok_or(VmError::HeapIntegrity)?;
        let node = match obj {
            HObj::Str(s) => ENode::Str(s.clone()),
            HObj::Error(e) => ENode::Error(e.clone()),
            HObj::Opaque { ty, payload } => ENode::Opaque {
                ty: *ty,
                payload: payload.clone(),
            },
            HObj::Comp {
                type_idx,
                variant,
                fields,
            } => ENode::Comp {
                type_idx: *type_idx,
                variant: *variant,
                fields: w.vals(fields)?,
            },
            HObj::Cell(c) => ENode::Cell(w.val(c)?),
            // Every upvalue is closed before its frame exits: an open one cannot outlive the run (fail closed).
            HObj::OpenCell(_) => return Err(VmError::HeapIntegrity),
            // Collections cannot be created by a program yet (no instruction builds one); fail closed.
            HObj::List { .. } | HObj::Map(_) | HObj::Set(_) => return Err(VmError::HeapIntegrity),
            HObj::Closure {
                func,
                sig,
                tenv,
                caps,
            } => ENode::Closure {
                func: *func,
                sig: *sig,
                targs: tenvs.get(*tenv).cloned(),
                caps: w.vals(caps)?,
            },
        };
        nodes.try_reserve(1).map_err(oom)?;
        nodes.push(node);
        k += 1;
    }
    Ok(Exported { root, nodes })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::{alloc_or_release, cell_set, new_heap};

    fn dup(v: &Value, heap: &mut Heap) -> Value {
        v.dup(heap).unwrap()
    }

    /// Sharing and cycles: a record holding the same string twice and a cell that holds a closure capturing that cell
    /// exports each object once (shared references become the same node), terminates on the cycle, and leaves every
    /// count unchanged (read-only traversal).
    #[test]
    fn export_preserves_sharing_and_cycles_and_changes_nothing() {
        let mut heap = new_heap(u32::MAX, u64::MAX).unwrap();
        let tenvs = TypeEnvs::default();
        let s = alloc_or_release(&mut heap, HObj::Str(Rc::from("x"))).unwrap();
        let cell = alloc_or_release(&mut heap, HObj::Cell(Value::Unit)).unwrap();
        let cap = dup(&cell, &mut heap);
        let clo = alloc_or_release(
            &mut heap,
            HObj::Closure {
                func: 3,
                sig: 4,
                tenv: 0,
                caps: vec![cap],
            },
        )
        .unwrap();
        let old = cell_set(&cell, clo, &mut heap).unwrap();
        old.release(&mut heap);
        let fields = vec![
            dup(&s, &mut heap),
            dup(&s, &mut heap),
            dup(&cell, &mut heap),
            Value::Int(-1),
        ];
        let rec = alloc_or_release(
            &mut heap,
            HObj::Comp {
                type_idx: 7,
                variant: 0,
                fields,
            },
        )
        .unwrap();
        let live = heap.live();
        let x = export(&rec, &heap, &tenvs).unwrap();
        assert_eq!(heap.live(), live);
        assert_eq!(x.root, EVal::Ref(0));
        assert_eq!(
            x.nodes.len(),
            4,
            "record, string, cell, closure — each once"
        );
        assert_eq!(
            x.nodes[0],
            ENode::Comp {
                type_idx: 7,
                variant: 0,
                fields: vec![EVal::Ref(1), EVal::Ref(1), EVal::Ref(2), EVal::Int(-1)]
            }
        );
        assert_eq!(x.nodes[1], ENode::Str(Rc::from("x")));
        assert_eq!(x.nodes[2], ENode::Cell(EVal::Ref(3)));
        assert_eq!(
            x.nodes[3],
            ENode::Closure {
                func: 3,
                sig: 4,
                targs: None,
                caps: vec![EVal::Ref(2)]
            },
            "the cycle closes on the already exported cell"
        );
        assert!(!heap.fault());
        // Cleanup: break the cycle, then release.
        cell_set(&cell, Value::Unit, &mut heap)
            .unwrap()
            .release(&mut heap);
        for v in [rec, cell, s] {
            v.release(&mut heap);
        }
        assert_eq!(heap.live(), 0);
    }

    /// Inline roots export as themselves (no nodes); a deep chain exports iteratively (no native recursion).
    #[test]
    fn inline_roots_and_deep_chains() {
        let mut heap = new_heap(u32::MAX, u64::MAX).unwrap();
        let tenvs = TypeEnvs::default();
        for (v, e) in [
            (Value::Int(i64::MIN), EVal::Int(i64::MIN)),
            (Value::Bool(true), EVal::Bool(true)),
            (Value::Unit, EVal::Unit),
        ] {
            let x = export(&v, &heap, &tenvs).unwrap();
            assert_eq!((x.root, x.nodes.len()), (e, 0));
        }
        let mut v = Value::Int(0);
        for _ in 0..200_000 {
            v = alloc_or_release(&mut heap, HObj::Cell(v)).unwrap();
        }
        let x = export(&v, &heap, &tenvs).unwrap();
        assert_eq!(x.nodes.len(), 200_000);
        assert_eq!(x.nodes[199_999], ENode::Cell(EVal::Int(0)));
        v.release(&mut heap);
        assert_eq!(heap.live(), 0);
    }

    /// A stale reference is an integrity fault (latched), never a partial export.
    #[test]
    fn a_stale_reference_fails_closed() {
        let mut heap = new_heap(u32::MAX, u64::MAX).unwrap();
        let s = alloc_or_release(&mut heap, HObj::Str(Rc::from("x"))).unwrap();
        let Value::Obj(h) = &s else { unreachable!() };
        let stale = Value::Obj(h.clone_for_test());
        s.release(&mut heap);
        assert_eq!(
            export(&stale, &heap, &TypeEnvs::default()),
            Err(VmError::HeapIntegrity)
        );
        assert!(heap.fault());
        let _g = crate::rheap::lenient_scope();
        drop(stale);
    }
}
