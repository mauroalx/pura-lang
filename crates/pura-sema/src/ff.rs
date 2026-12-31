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
//! A definition needed while it is still being examined is recursive (already an error of its own): it is classified
//! not function-free at once, without descending into it again.
//! Every node and child reference examined, and every memo lookup (hits included), is charged to the
//! capability-derivation budget before the work.

use std::collections::{HashMap, HashSet};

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

/// Memoized slot-function-freedom per definition, and whether a `false` result came from a recursive definition.
pub(crate) type FfMemo = HashMap<DefKey, (bool, bool)>;

/// The classification of a type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Ff {
    Free,
    /// Not function-free: it holds a function type, a type parameter or an open application.
    NotFree,
    /// Not established as function-free because a definition it reaches is recursive. Recursive definitions are
    /// rejected on their own (`E0024`), so a program with this result is already invalid.
    Recursive,
}

impl Analyzer {
    /// The classification of `ty`; `None` when the capability-derivation budget ran out (already reported).
    pub(crate) fn function_free(&mut self, ty: Ty) -> Option<Ff> {
        let mut stack = vec![Frame {
            def: None,
            pending: vec![Item::Ty(ty)],
            free: true,
            waiting: None,
        }];
        // The definitions whose frames are on the stack.
        let mut active: HashSet<DefKey> = HashSet::new();
        // Whether a recursive definition was met (directly, or through a memoized result that met one).
        let mut recursive = false;
        loop {
            let top = stack.last_mut().expect("a frame");
            if let Some(w) = top.waiting.take() {
                let (v, r) = *self.ff_memo.get(&w)?;
                top.free &= v;
                recursive |= r;
            }
            let mut descend = None;
            while top.free {
                let Some(item) = top.pending.pop() else { break };
                if !self.charge_caps_work() {
                    return None; // the node
                }
                let need = match item {
                    Item::Ty(t) => match t {
                        Ty::Int
                        | Ty::Float
                        | Ty::Bool
                        | Ty::Str
                        | Ty::Unit
                        | Ty::ErrorValue
                        | Ty::Handle(_)
                        | Ty::Opaque(_)
                        | Ty::Error => None,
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
                        Some(&(v, r)) => {
                            top.free &= v;
                            recursive |= r;
                        }
                        // A cycle through definitions: conservatively not function-free, no repeated descent.
                        None if active.contains(&k) => {
                            top.free = false;
                            recursive = true;
                        }
                        None => {
                            top.waiting = Some(k);
                            descend = Some(k);
                            break;
                        }
                    }
                }
            }
            if let Some(k) = descend {
                active.insert(k);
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
                    active.remove(&k);
                    self.ff_memo.insert(k, (done.free, recursive && !done.free));
                }
                None => {
                    return Some(match (done.free, recursive) {
                        (true, _) => Ff::Free,
                        (false, false) => Ff::NotFree,
                        (false, true) => Ff::Recursive,
                    })
                }
            }
        }
    }

    /// The declared slot types of a definition, as items to examine.
    fn slot_items(&self, k: DefKey) -> Option<Vec<Item>> {
        Some(match k {
            DefKey::Record(i) => self
                .records
                .get(i as usize)?
                .fields()
                .iter()
                .map(|(_, t)| Item::Ty(*t))
                .collect(),
            DefKey::Enum(e) => self
                .enums
                .get(e as usize)?
                .variants()
                .iter()
                .flat_map(|v| v.payloads.iter().map(|t| Item::Ty(*t)))
                .collect(),
            DefKey::Generic(GenericBase::Record(g)) => self
                .generic_records
                .get(g as usize)?
                .fields()
                .iter()
                .map(|(_, f)| Item::Field(f.clone()))
                .collect(),
            DefKey::Generic(GenericBase::Enum(g)) => self
                .generic_enums
                .get(g as usize)?
                .variants()
                .iter()
                .flat_map(|(_, ps)| ps.iter().map(|f| Item::Field(f.clone())))
                .collect(), // A collection's function-freedom follows its type arguments.
            DefKey::Generic(GenericBase::Coll(k)) => (0..k.arity() as u32)
                .map(|i| Item::Field(FieldTy::Param(i)))
                .collect(),
        })
    }
}
