//! Local structural inference of type arguments.
//!
//! When a generic function is called, or a generic record or enum value is constructed, without explicit type
//! arguments, each type parameter is inferred by matching the open declared type of every argument position (a
//! parameter, field or payload type) against the already inferred type of the argument. The match is **structural**:
//! it descends into generic applications (`List<T>` against `List<Int>`, `Pair<T, U>` against `Pair<Int, Bool>`) and
//! function types (`fn(T) -> U` against `fn(Int) -> String`) when both sides have the same constructor and arity, and a
//! parameter position binds the parameter or compares with its earlier binding.
//!
//! The inference is **local**: it sees only the positions of one call or construction and their argument types — never
//! later uses, other statements or the bodies of other functions. It is **deterministic**: roots are visited left to
//! right and each type in pre-order, with an explicit stack and no hash-map iteration; the first binding of a
//! parameter wins and a later different one is a conflict (`E0031`). A constructor or arity mismatch binds nothing:
//! the argument check that follows reports it against the substituted declared type (`E0009`).
//!
//! **Budget.** The walk is driven by the open declared types only: every node of them is visited at most once, and
//! reading the matching children of an argument type costs the same number of steps. The caller charges the
//! declaration's precomputed structural cost (which counts every node of those open types) to the aggregate inference
//! budget **before** calling [`Analyzer::unify_structural`], and passes the charged amount as the walk's allowance. The
//! walk counts its steps and fails closed if they would exceed the allowance, so the work performed never exceeds the
//! work charged, and an exhausted walk is never treated as a successful inference.

use pura_span::Span;

use crate::{codes, Analyzer, FieldTy, Ty};

/// One argument position of a structural inference: its open declared type, the argument's inferred type, and where
/// a conflicting binding is reported.
pub(crate) struct InferRoot<'f> {
    pub(crate) declared: &'f FieldTy,
    pub(crate) actual: Ty,
    pub(crate) span: Span,
}

impl Analyzer {
    /// Infers type parameters `fixed..` of the generic declaration `name` from `roots` into `inferred` (see the module
    /// documentation). Parameters below `fixed` are already known (a member's owner parameters) and are never bound
    /// here; an argument at their position is checked by the caller. `allowance` is the number of walk steps already
    /// charged to the inference budget. Returns `false` when the walk would exceed it: a controlled diagnostic is
    /// reported and the caller fails closed.
    pub(crate) fn unify_structural(
        &mut self,
        roots: &[InferRoot<'_>],
        fixed: usize,
        inferred: &mut [Option<Ty>],
        name: &str,
        allowance: u64,
    ) -> bool {
        let mut stack: Vec<(&FieldTy, Ty, Span)> = Vec::with_capacity(roots.len());
        // Reverse pushes make the pops left to right.
        for r in roots.iter().rev() {
            stack.push((r.declared, r.actual, r.span));
        }
        let mut steps: u64 = 0;
        while let Some((declared, actual, span)) = stack.pop() {
            steps = steps.saturating_add(1);
            if steps > allowance {
                self.infer_exhausted = true;
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "generic inference work for `{name}` exceeded its charged budget ({allowance} steps)"
                    ),
                    span,
                );
                return false;
            }
            match declared {
                FieldTy::Closed(_) => {}
                FieldTy::Param(k) => {
                    let k = *k as usize;
                    if k < fixed {
                        continue;
                    }
                    let Some(slot) = inferred.get_mut(k) else {
                        continue;
                    };
                    // An erroneous argument binds the error type (already reported), so no cascade follows.
                    match *slot {
                        None => *slot = Some(actual),
                        Some(prev)
                            if prev != actual && prev != Ty::Error && actual != Ty::Error =>
                        {
                            *slot = Some(Ty::Error);
                            self.error(
                                codes::GENERICS_SEMA_PENDING,
                                format!(
                                    "conflicting types for type parameter #{} of `{name}`",
                                    k + 1
                                ),
                                span,
                            );
                        }
                        Some(_) => {}
                    }
                }
                // Below an erroneous argument every parameter position takes the error type.
                FieldTy::App(_, args) if actual == Ty::Error => {
                    for d in args.iter().rev() {
                        stack.push((d, Ty::Error, span));
                    }
                }
                FieldTy::Func(params, ret) if actual == Ty::Error => {
                    stack.push((ret, Ty::Error, span));
                    for p in params.iter().rev() {
                        stack.push((p, Ty::Error, span));
                    }
                }
                FieldTy::App(base, args) => {
                    let parts = match actual {
                        Ty::Instance(i) => {
                            self.instances.get(i as usize).map(|d| (d.base, &d.args))
                        }
                        Ty::OpenApp(i) => self.open_apps.get(i as usize).map(|d| (d.base, &d.args)),
                        _ => None,
                    };
                    if let Some((b, actual_args)) = parts {
                        if b == *base && actual_args.len() == args.len() {
                            for (d, &a) in args.iter().zip(actual_args.iter()).rev() {
                                stack.push((d, a, span));
                            }
                        }
                    }
                }
                FieldTy::Func(params, ret) => {
                    let parts = match actual {
                        Ty::Func(f) => self.func_types.get(f as usize),
                        Ty::OpenFunc(f) => self.open_funcs.get(f as usize),
                        _ => None,
                    };
                    if let Some(d) = parts {
                        if d.params.len() == params.len() {
                            // Pre-order: the parameters left to right, then the result.
                            stack.push((ret, d.ret, span));
                            for (p, &a) in params.iter().zip(d.params.iter()).rev() {
                                stack.push((p, a, span));
                            }
                        }
                    }
                }
            }
        }
        true
    }
}
