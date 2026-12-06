//! Function-free (FF) classification of the types of captured mutable bindings.
//!
//! A closure may capture a `var` only if the binding's type is **function-free**: a primitive, or a record, enum or
//! generic instance whose definition holds no function type through its fields and payloads (transitively), with
//! function-free type arguments. A function type, a type parameter and an open application are not function-free.
//! Such a binding becomes a shared cell; a function-free cell content reaches no closure and no cell, which keeps the
//! heap acyclic.
//!
//! Definitions may nest to any depth, so the classification uses explicit frames, not recursion, and memoizes the
//! slot-function-freedom of each definition for the compilation (definitions do not change once bodies are checked).
//! Every node and child reference examined, and every memo lookup (hits included), is charged to the
//! capability-derivation budget before the work.

use std::collections::HashMap;

use crate::{Analyzer, FieldTy, GenericBase, Ty};

/// A type definition whose slots are classified.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum DefKey {
    Record(u32),
    Enum(u32),
    Generic(GenericBase),
}

/// A slot type still to examine: a concrete type, or a declared field type of a generic definition.
enum Item {
    Ty(Ty),
    Field(FieldTy),
}

/// One definition (or the queried type) being examined.
struct Frame {
    def: Option<DefKey>,
    pending: Vec<Item>,
    free: bool,
    waiting: Option<DefKey>,
}

/// Memoized slot-function-freedom per definition.
pub(crate) type FfMemo = HashMap<DefKey, bool>;

impl Analyzer {
    /// Whether `ty` is function-free; `None` when the capability-derivation budget ran out (already reported).
    pub(crate) fn function_free(&mut self, ty: Ty) -> Option<bool> {
        let mut stack = vec![Frame {
            def: None,
            pending: vec![Item::Ty(ty)],
            free: true,
            waiting: None,
        }];
        loop {
            let top = stack.last_mut().expect("a frame");
            if let Some(w) = top.waiting.take() {
                top.free &= *self.ff_memo.get(&w)?;
            }
            let mut descend = None;
            while top.free {
                let Some(item) = top.pending.pop() else { break };
                if !self.charge_caps_work() {
                    return None; // the node
                }
                let need = match item {
                    Item::Ty(t) => match t {
                        Ty::Int | Ty::Float | Ty::Bool | Ty::Str | Ty::Unit | Ty::Error => None,
                        Ty::Func(_) | Ty::OpenFunc(_) | Ty::Param(_) | Ty::OpenApp(_) => {
                            top.free = false;
                            None
                        }
                        Ty::Record(i) => Some(DefKey::Record(i)),
                        Ty::Enum(e) => Some(DefKey::Enum(e)),
                        Ty::Instance(id) => {
                            let inst = self.instances.get(id as usize)?.clone();
                            for _ in &inst.args {
                                if !self.charge_caps_work() {
                                    return None; // a child reference
                                }
                            }
                            top.pending.extend(inst.args.into_iter().map(Item::Ty));
                            Some(DefKey::Generic(inst.base))
                        }
                    },
                    Item::Field(f) => match f {
                        FieldTy::Param(_) => None,
                        // A function type in a declared slot makes the definition not slot-function-free.
                        FieldTy::Func(..) => {
                            top.free = false;
                            None
                        }
                        FieldTy::Closed(t) => {
                            top.pending.push(Item::Ty(t));
                            None
                        }
                        FieldTy::App(b, xs) => {
                            for _ in &xs {
                                if !self.charge_caps_work() {
                                    return None;
                                }
                            }
                            top.pending.extend(xs.into_iter().map(Item::Field));
                            Some(DefKey::Generic(b))
                        }
                    },
                };
                if let Some(k) = need {
                    if !self.charge_caps_work() {
                        return None; // the memo lookup
                    }
                    match self.ff_memo.get(&k) {
                        Some(v) => top.free &= *v,
                        None => {
                            top.waiting = Some(k);
                            descend = Some(k);
                            break;
                        }
                    }
                }
            }
            if let Some(k) = descend {
                let pending = self.slot_items(k)?;
                stack.push(Frame {
                    def: Some(k),
                    pending,
                    free: true,
                    waiting: None,
                });
                continue;
            }
            let done = stack.pop().expect("the top frame");
            match done.def {
                Some(k) => {
                    self.ff_memo.insert(k, done.free);
                }
                None => return Some(done.free),
            }
        }
    }

    /// The declared slot types of a definition, as items to examine.
    fn slot_items(&self, k: DefKey) -> Option<Vec<Item>> {
        Some(match k {
            DefKey::Record(i) => self
                .records
                .get(i as usize)?
                .fields
                .iter()
                .map(|(_, t)| Item::Ty(*t))
                .collect(),
            DefKey::Enum(e) => self
                .enums
                .get(e as usize)?
                .variants
                .iter()
                .flat_map(|v| v.payloads.iter().map(|t| Item::Ty(*t)))
                .collect(),
            DefKey::Generic(GenericBase::Record(g)) => self
                .generic_records
                .get(g as usize)?
                .fields
                .iter()
                .map(|(_, f)| Item::Field(f.clone()))
                .collect(),
            DefKey::Generic(GenericBase::Enum(g)) => self
                .generic_enums
                .get(g as usize)?
                .variants
                .iter()
                .flat_map(|(_, ps)| ps.iter().map(|f| Item::Field(f.clone())))
                .collect(),
        })
    }
}
