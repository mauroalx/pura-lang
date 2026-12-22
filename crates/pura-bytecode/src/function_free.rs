//! Function-free (FF) classification of cell element types.
//!
//! A cell may hold only a value that reaches no closure and no cell, so its element type must be **function-free**:
//! a primitive; or a composite application `D<A…>` whose definition is *slot-function-free* (SFF) and whose arguments
//! are all function-free. A function type, a type parameter (in use position) and anything containing one is not
//! function-free. `SFF(D)` holds when every declared field or payload type of `D` is free of function types, through
//! nested definitions (a type parameter in a declaration is neutral: its argument is checked where `D` is used).
//!
//! The definition graph is acyclic (checked before this runs), but its depth is not bounded by the nesting limit, so
//! every traversal here uses an explicit stack. Results are memoized per definition and per closed-table entry for one
//! verification. All work is charged to the capability-derivation budget (L9) before it is done: one unit per type
//! node and per child reference examined, and one unit per memo lookup — on every query, hits included.

use crate::verify::VerifyError;
use crate::verify_generic::{slots, Budget};
use crate::{ClosedArg, ClosedEntry, TypeDef, TypeExpr};

pub(crate) struct FfEval {
    /// `SFF(D)` per definition, once computed.
    sff: Vec<Option<bool>>,
    /// FF per closed-table entry, once computed.
    closed: Vec<Option<bool>>,
}

/// One definition whose slots are being examined: the nodes still to examine, the result so far, and the definition
/// it is waiting for (whose `SFF` is not known yet).
struct Frame<'m> {
    def: usize,
    pending: Vec<&'m TypeExpr>,
    free: bool,
    waiting: Option<usize>,
}

impl FfEval {
    pub(crate) fn new(n_defs: usize, n_closed: usize) -> Self {
        FfEval {
            sff: vec![None; n_defs],
            closed: vec![None; n_closed],
        }
    }

    /// `SFF(D)`: charged 1 for the memo lookup; on a miss, every slot node and child reference of `D` (and of each
    /// definition it needs that is not memoized yet), plus 1 per lookup of a referenced definition.
    pub(crate) fn sff(
        &mut self,
        defs: &[TypeDef],
        d: usize,
        budget: &mut Budget<'_>,
    ) -> Result<bool, VerifyError> {
        budget.l9(1)?;
        if let Some(v) = self.sff.get(d).copied().flatten() {
            return Ok(v);
        }
        let mut stack: Vec<Frame<'_>> = vec![Self::frame(defs, d)?];
        while let Some(top) = stack.last_mut() {
            if let Some(w) = top.waiting.take() {
                let v = self.sff[w].ok_or(VerifyError::TypeArityMismatch {
                    what: "function-free classification out of order",
                })?;
                top.free &= v;
            }
            let mut descend = None;
            while top.free {
                let Some(t) = top.pending.pop() else { break };
                budget.l9(1)?; // the node
                match t {
                    TypeExpr::Prim(_) | TypeExpr::Param(_) => {}
                    TypeExpr::Func { .. } => top.free = false,
                    // A collection is function-free iff its arguments are (format v8).
                    TypeExpr::Coll { args, .. } => {
                        budget.l9(args.len() as u64)?;
                        top.pending.extend(args.iter());
                    }
                    TypeExpr::App { base, args } => {
                        budget.l9(args.len() as u64)?; // child references
                        top.pending.extend(args.iter());
                        budget.l9(1)?; // the referenced definition's memo lookup
                        let e = *base as usize;
                        match self.sff.get(e).copied() {
                            Some(Some(v)) => top.free &= v,
                            Some(None) => {
                                top.waiting = Some(e);
                                descend = Some(e);
                                break;
                            }
                            None => {
                                return Err(VerifyError::TypeArityMismatch {
                                    what: "type application base out of range",
                                })
                            }
                        }
                    }
                }
            }
            if let Some(e) = descend {
                stack.push(Self::frame(defs, e)?);
                continue;
            }
            let done = stack.pop().expect("the top frame");
            self.sff[done.def] = Some(done.free);
        }
        Ok(self.sff[d].unwrap_or(false))
    }

    fn frame(defs: &[TypeDef], d: usize) -> Result<Frame<'_>, VerifyError> {
        let def = defs.get(d).ok_or(VerifyError::TypeArityMismatch {
            what: "type application base out of range",
        })?;
        Ok(Frame {
            def: d,
            pending: slots(def).collect(),
            free: true,
            waiting: None,
        })
    }

    /// FF of a type expression in use position (a type parameter is not function-free): 1 unit per node and per
    /// child reference, plus `SFF` of every applied definition.
    pub(crate) fn open(
        &mut self,
        defs: &[TypeDef],
        te: &TypeExpr,
        budget: &mut Budget<'_>,
    ) -> Result<bool, VerifyError> {
        let mut stack: Vec<&TypeExpr> = vec![te];
        while let Some(t) = stack.pop() {
            budget.l9(1)?;
            match t {
                TypeExpr::Prim(_) => {}
                TypeExpr::Param(_) | TypeExpr::Func { .. } => return Ok(false),
                TypeExpr::Coll { args, .. } => {
                    budget.l9(args.len() as u64)?;
                    stack.extend(args.iter());
                }
                TypeExpr::App { base, args } => {
                    budget.l9(args.len() as u64)?;
                    if !self.sff(defs, *base as usize, budget)? {
                        return Ok(false);
                    }
                    stack.extend(args.iter());
                }
            }
        }
        Ok(true)
    }

    /// FF of closed-table entry `id`: 1 unit for the memo lookup on every query; on a miss, 1 for the entry, 1 per
    /// child reference, 1 per lookup of each referenced entry, and the `SFF` lookup of an instance's base.
    pub(crate) fn closed(
        &mut self,
        defs: &[TypeDef],
        table: &[ClosedEntry],
        id: u32,
        budget: &mut Budget<'_>,
    ) -> Result<bool, VerifyError> {
        budget.l9(1)?;
        let idx = id as usize;
        match self.closed.get(idx) {
            Some(Some(v)) => return Ok(*v),
            Some(None) => {}
            None => {
                return Err(VerifyError::TypeArityMismatch {
                    what: "closed-type index out of range",
                })
            }
        }
        // Entries reference only earlier entries (validated), so evaluating every unknown entry in increasing order
        // up to `id` would be enough; evaluate on demand instead, with an explicit stack.
        let mut stack: Vec<u32> = vec![id];
        while let Some(&e) = stack.last() {
            let ei = e as usize;
            if self.closed[ei].is_some() {
                stack.pop();
                continue;
            }
            let entry = table.get(ei).ok_or(VerifyError::TypeArityMismatch {
                what: "closed-type index out of range",
            })?;
            let (args, base): (&[ClosedArg], Option<u32>) = match entry {
                ClosedEntry::Func(_) => {
                    budget.l9(1)?;
                    self.closed[ei] = Some(false);
                    stack.pop();
                    continue;
                }
                ClosedEntry::Instance(inst) => (&inst.args, Some(inst.base)),
                // A collection is function-free iff its arguments are (format v8).
                ClosedEntry::Coll(c) => (&c.args, None),
            };
            // Any referenced entry not evaluated yet is evaluated first (its own charges apply when it is).
            if let Some(next) = args.iter().find_map(|a| match a {
                ClosedArg::Ref(r) if self.closed.get(*r as usize).copied().flatten().is_none() => {
                    Some(*r)
                }
                _ => None,
            }) {
                if next >= e {
                    return Err(VerifyError::TypeArityMismatch {
                        what: "closed-type reference is not acyclic / topologically ordered",
                    });
                }
                stack.push(next);
                continue;
            }
            budget.l9(1 + args.len() as u64)?; // the entry and its child references
            let mut free = true;
            for a in args {
                if let ClosedArg::Ref(r) = a {
                    budget.l9(1)?; // the referenced entry's memo lookup
                    free &= self.closed[*r as usize].unwrap_or(false);
                }
            }
            if let Some(b) = base {
                free = free && self.sff(defs, b as usize, budget)?;
            }
            self.closed[ei] = Some(free);
            stack.pop();
        }
        Ok(self.closed[idx].unwrap_or(false))
    }
}
