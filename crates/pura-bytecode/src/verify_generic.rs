//! Generic (bytecode v4, A1.3) verification machinery used by the load-time verifier.
//!
//! Everything here operates on a module **from any source** and trusts nothing from the decoder: the
//! structural pre-pass ([`prepass`]) re-validates every serialized type expression iteratively (scope,
//! arity, base range, `App` nesting depth, node and byte budgets) **before** any recursive traversal, so
//! the recursive helpers that follow are bounded by the validated nesting depth (L4).
//!
//! **Resource accounting** (the aggregate generic budgets; every charge happens **before** the work or
//! allocation it guards, with checked `u64` arithmetic). One [`Budget`] serves the whole module verification:
//! - **L5** (type-expression nodes) — the serialized baseline, counted exactly as at decode (one per
//!   `Prim`/`Param`/`App` node of every serialized `TypeExpr`), plus each canonical node **created** during
//!   verification: a frozen-universe instance that is absent from the serialized table, or a function-scoped
//!   symbolic node — 1 for the application node + 1 per primitive (or parameter) argument. Interning hits,
//!   lookups, traversals and re-substitutions that yield an existing node charge no L5.
//! - **L7** (substitution/canonicalization/traversal work) — a **single** counter shared by the growth
//!   analysis, the closure construction, the component resolution of the frozen universe, and the
//!   canonicalization done while verifying function bodies: 1 per type-expression node visited, 1 per closure
//!   work item, 1 per growth vertex, edge, and edge relaxation.
//! - **L9** (capability derivation) — 1 per node visited, per derivation-frame pass, per symbolic node and per
//!   frozen instance derived.
//! - **L10** (generic metadata bytes) — the decode wire rules (`TypeExpr` Prim 1 / Param 3 / App 7; instance
//!   entry 6 + 1 per primitive argument + 5 per reference argument), for serialized and generated structures.

use std::collections::{HashMap, HashSet};

use crate::verify::{ValTy, VerifyError, VerifyLimits};
use crate::{
    BytecodeModule, CapabilityBits, InstanceArg, InstanceEntry, Instr, PrimTy, TypeDef, TypeExpr,
    TypeRef,
};

// ---- Aggregate budgets ----------------------------------------------------------------------------

/// The aggregate generic budgets of **one** module verification (L5/L7/L9/L10). No phase owns a separate
/// allowance; every phase charges these same counters, so the limits bound the module's total work.
#[derive(Debug)]
pub(crate) struct Budget<'l> {
    limits: &'l VerifyLimits,
    pub(crate) l5: u64,
    pub(crate) l7: u64,
    pub(crate) l9: u64,
    pub(crate) l10: u64,
}

/// Add `n` to `counter` if the result stays within `max`; otherwise fail with `err` (no wrap, no partial
/// update, never saturating into success).
fn charge(counter: &mut u64, n: u64, max: u64, err: VerifyError) -> Result<(), VerifyError> {
    match counter.checked_add(n) {
        Some(v) if v <= max => {
            *counter = v;
            Ok(())
        }
        _ => Err(err),
    }
}

impl<'l> Budget<'l> {
    pub(crate) fn new(limits: &'l VerifyLimits) -> Self {
        Budget {
            limits,
            l5: 0,
            l7: 0,
            l9: 0,
            l10: 0,
        }
    }

    pub(crate) fn limits(&self) -> &'l VerifyLimits {
        self.limits
    }

    /// Charge `n` type-expression nodes (L5).
    pub(crate) fn l5(&mut self, n: u64) -> Result<(), VerifyError> {
        charge(
            &mut self.l5,
            n,
            self.limits.max_type_expr_nodes,
            VerifyError::TypeExprBudget,
        )
    }

    /// Charge `n` substitution/canonicalization/traversal steps (L7).
    pub(crate) fn l7(&mut self, n: u64) -> Result<(), VerifyError> {
        charge(
            &mut self.l7,
            n,
            self.limits.max_substitution_work,
            VerifyError::SubstitutionBudget,
        )
    }

    /// Charge `n` capability-derivation steps (L9).
    pub(crate) fn l9(&mut self, n: u64) -> Result<(), VerifyError> {
        charge(
            &mut self.l9,
            n,
            self.limits.max_capability_derivation_work,
            VerifyError::CapabilityBudget,
        )
    }

    /// Charge `n` generic-metadata bytes (L10).
    pub(crate) fn l10(&mut self, n: u64) -> Result<(), VerifyError> {
        charge(
            &mut self.l10,
            n,
            self.limits.max_generic_metadata_bytes,
            VerifyError::MetadataBudget,
        )
    }
}

// ---- Capabilities ---------------------------------------------------------------------------------

/// The ratified **primitive capability dictionary**: `Int`/`String` provide all four capabilities; `Bool`
/// is not `Comparable`; `Float` is not `Hashable`; `Unit` is `Equatable` only.
pub(crate) fn prim_caps(p: PrimTy) -> CapabilityBits {
    use CapabilityBits as C;
    match p {
        PrimTy::Int | PrimTy::Str => {
            CapabilityBits(C::EQUATABLE.0 | C::HASHABLE.0 | C::COMPARABLE.0 | C::PRINTABLE.0)
        }
        PrimTy::Bool => CapabilityBits(C::EQUATABLE.0 | C::HASHABLE.0 | C::PRINTABLE.0),
        PrimTy::Float => CapabilityBits(C::EQUATABLE.0 | C::COMPARABLE.0 | C::PRINTABLE.0),
        PrimTy::Unit => C::EQUATABLE,
    }
}

/// The capabilities a composite can derive at most: `Equatable`, `Hashable` and `Printable` (each iff
/// every component provides it). `Comparable` is never derivable for a composite.
const COMPOSITE_CAPS: CapabilityBits = CapabilityBits(
    CapabilityBits::EQUATABLE.0 | CapabilityBits::HASHABLE.0 | CapabilityBits::PRINTABLE.0,
);

/// The field/payload slots of a type definition, by reference, in declaration order (all record fields, or
/// every payload of every enum variant).
pub(crate) fn slots(def: &TypeDef) -> Box<dyn Iterator<Item = &TypeExpr> + '_> {
    match def {
        TypeDef::Record { fields, .. } => Box::new(fields.iter().map(|(_, t)| t)),
        TypeDef::Enum { variants, .. } => Box::new(variants.iter().flat_map(|v| v.payloads.iter())),
    }
}

fn def_at(defs: &[TypeDef], base: u32) -> Result<&TypeDef, VerifyError> {
    defs.get(base as usize)
        .ok_or(VerifyError::TypeArityMismatch {
            what: "type application base out of range",
        })
}

/// The result of evaluating one slot's capabilities during a derivation pass.
enum SlotCaps {
    Known(CapabilityBits),
    /// The slot needs the capabilities of `(base, argument capabilities)`, not yet derived.
    Missing(u32, Vec<u8>),
}

/// **Compositional, memoized, iterative** capability derivation (what capabilities a type itself provides).
///
/// The capabilities of an application `base<args…>` depend only on `base` and on the capability sets of
/// its arguments: `caps(App(b, args)) = COMPOSITE ∩ ⋂_slots caps(slot)`, where a slot's `Param(k)` takes
/// `caps(args[k])` and a nested `App(c, xs)` takes `caps(App(c, xs))` recursively. The memo is therefore keyed
/// by `(base, [caps(args[k])])` — a complete key: the definitions are immutable for the verification, and
/// nothing else enters the result. No substituted type tree is ever built. Definition-graph descent uses an
/// **explicit stack** (one frame per `(base, argument capabilities)` pending), so a long definition chain
/// cannot exhaust the host stack; the only native recursion walks a single slot expression, whose depth the
/// structural pre-pass bounded by L4. A cycle (impossible after the definition-graph check, but not
/// assumed) is a controlled error. Work is charged to L9 before it is done; a result is cached only once
/// every slot of its frame has been evaluated, so an exhausted or interrupted derivation caches nothing.
#[derive(Default)]
pub(crate) struct CapsEval {
    memo: HashMap<(u32, Vec<u8>), CapabilityBits>,
}

impl CapsEval {
    /// The capabilities of `App(base, args)` given the capability set of each argument (`argcaps`).
    pub(crate) fn app(
        &mut self,
        defs: &[TypeDef],
        base: u32,
        argcaps: Vec<u8>,
        budget: &mut Budget,
    ) -> Result<CapabilityBits, VerifyError> {
        budget.l9(1)?;
        let root = (base, argcaps);
        if let Some(&c) = self.memo.get(&root) {
            return Ok(c);
        }
        // `on_path` holds exactly the frames currently on the stack: one child is pushed at a time, so the
        // stack is always an ancestor chain and a repeated key is a genuine cycle.
        let mut on_path: HashSet<(u32, Vec<u8>)> = HashSet::new();
        on_path.insert(root.clone());
        let mut stack: Vec<(u32, Vec<u8>)> = vec![root.clone()];
        while let Some(top) = stack.last() {
            let (b, k) = (top.0, top.1.clone());
            budget.l9(1)?; // one evaluation pass over this frame's slots
            let def = def_at(defs, b)?;
            let mut acc = COMPOSITE_CAPS;
            let mut missing: Option<(u32, Vec<u8>)> = None;
            for s in slots(def) {
                match self.eval_slot(defs, s, &k, budget)? {
                    SlotCaps::Known(c) => acc = acc.intersect(c),
                    SlotCaps::Missing(cb, ck) => {
                        missing = Some((cb, ck));
                        break;
                    }
                }
            }
            match missing {
                None => {
                    on_path.remove(&(b, k.clone()));
                    self.memo.insert((b, k), acc);
                    stack.pop();
                }
                Some(child) => {
                    if !on_path.insert(child.clone()) {
                        return Err(VerifyError::TypeDefMalformed {
                            what: "cyclic type definition in capability derivation",
                        });
                    }
                    stack.push(child);
                }
            }
        }
        self.memo
            .get(&root)
            .copied()
            .ok_or(VerifyError::TypeDefMalformed {
                what: "capability derivation did not complete",
            })
    }

    /// Evaluate one slot expression under the frame's argument capabilities, using only memoized results for
    /// nested applications (a missing one is reported, never computed recursively here).
    fn eval_slot(
        &self,
        defs: &[TypeDef],
        te: &TypeExpr,
        argcaps: &[u8],
        budget: &mut Budget,
    ) -> Result<SlotCaps, VerifyError> {
        budget.l9(1)?;
        match te {
            TypeExpr::Prim(p) => Ok(SlotCaps::Known(prim_caps(*p))),
            TypeExpr::Param(k) => argcaps
                .get(*k as usize)
                .map(|&c| SlotCaps::Known(CapabilityBits(c)))
                .ok_or(VerifyError::TypeArityMismatch {
                    what: "type parameter index out of its enclosing scope",
                }),
            TypeExpr::App { base, args } => {
                def_at(defs, *base)?;
                let mut ks = Vec::with_capacity(args.len());
                for a in args {
                    match self.eval_slot(defs, a, argcaps, budget)? {
                        SlotCaps::Known(c) => ks.push(c.0),
                        missing @ SlotCaps::Missing(..) => return Ok(missing),
                    }
                }
                let key = (*base, ks);
                match self.memo.get(&key) {
                    Some(&c) => Ok(SlotCaps::Known(c)),
                    None => Ok(SlotCaps::Missing(key.0, key.1)),
                }
            }
        }
    }

    /// The capabilities of a **serialized** open type expression whose `Param(k)` has the declared bounds
    /// `gamma[k]`. When `entail` is set, also checks the universal bound-entailment rule at
    /// every application node: each argument's derived capabilities must contain the base parameter's bounds.
    /// The two judgments stay distinct: entailment is checked on the arguments, derivation is the returned value.
    pub(crate) fn type_expr(
        &mut self,
        defs: &[TypeDef],
        te: &TypeExpr,
        gamma: &[CapabilityBits],
        entail: bool,
        budget: &mut Budget,
    ) -> Result<CapabilityBits, VerifyError> {
        budget.l9(1)?;
        match te {
            TypeExpr::Prim(p) => Ok(prim_caps(*p)),
            TypeExpr::Param(k) => {
                gamma
                    .get(*k as usize)
                    .copied()
                    .ok_or(VerifyError::TypeArityMismatch {
                        what: "type parameter index out of its enclosing scope",
                    })
            }
            TypeExpr::App { base, args } => {
                let bounds = def_at(defs, *base)?.params();
                if bounds.len() != args.len() {
                    return Err(VerifyError::TypeArityMismatch {
                        what: "application arity != base parameter count",
                    });
                }
                let mut ks = Vec::with_capacity(args.len());
                for (a, bound) in args.iter().zip(bounds) {
                    let c = self.type_expr(defs, a, gamma, entail, budget)?;
                    if entail && !c.contains(*bound) {
                        return Err(VerifyError::BoundNotSatisfied {
                            what: "type application argument does not satisfy the base parameter's bounds",
                        });
                    }
                    ks.push(c.0);
                }
                self.app(defs, *base, ks, budget)
            }
        }
    }
}

// ---- Structural pre-pass --------------------------------------------------------------------------

/// Closure-relevant facts collected by the one-time linear scan of the serialized code (bounded by
/// `max_total_instructions`), so the closure never rescans function bodies per instantiation.
pub(crate) struct Prepass {
    /// Per function: the distinct `type_exprs` indices named by `TypeRef::Open` constructions.
    pub(crate) opens: Vec<Vec<u32>>,
    /// Per function: the pcs of `Call`s to a generic callee (non-empty `targs`).
    pub(crate) gcalls: Vec<Vec<usize>>,
    /// The distinct serialized instance ids named by `TypeRef::Instance` constructions (closure root R4).
    pub(crate) inst_roots: Vec<u32>,
}

/// L10 wire bytes of one serialized `TypeExpr` node (decode rule).
fn te_wire(t: &TypeExpr) -> u64 {
    match t {
        TypeExpr::Prim(_) => 1,
        TypeExpr::Param(_) => 3,
        TypeExpr::App { .. } => 7,
    }
}

/// Validate one serialized type expression **iteratively** (no native recursion): every `Param(k)` is in its
/// enclosing scope (`k < scope`), every `App` base is in range and applied with exactly its parameter count,
/// and `App` nesting stays within L4 (an `App` at depth `d` is rejected when `d ≥ max_instantiation_depth`,
/// the decode convention). Each node charges L5 + L10 before its children are examined.
fn validate_te(
    te: &TypeExpr,
    scope: usize,
    defs: &[TypeDef],
    budget: &mut Budget,
) -> Result<(), VerifyError> {
    let max_depth = budget.limits().max_instantiation_depth;
    let mut stack: Vec<(&TypeExpr, u32)> = vec![(te, 0)];
    while let Some((t, depth)) = stack.pop() {
        budget.l5(1)?;
        budget.l10(te_wire(t))?;
        match t {
            TypeExpr::Prim(_) => {}
            TypeExpr::Param(k) => {
                if (*k as usize) >= scope {
                    return Err(VerifyError::TypeArityMismatch {
                        what: "type parameter index out of its enclosing scope",
                    });
                }
            }
            TypeExpr::App { base, args } => {
                if depth >= max_depth {
                    return Err(VerifyError::InstantiationTooDeep);
                }
                if def_at(defs, *base)?.n_params() != args.len() {
                    return Err(VerifyError::TypeArityMismatch {
                        what: "application arity != base parameter count",
                    });
                }
                for a in args {
                    stack.push((a, depth + 1));
                }
            }
        }
    }
    Ok(())
}

/// The structural pre-pass, before any typing: L1 per declaration, the serialized
/// instance-table count (L3), non-empty code and `params_ty.len() == arity` per function, every serialized
/// type expression ([`validate_te`]: scope, arity, base range, L4, L5 serialized baseline, L10), and every
/// generic-relevant instruction operand (`Call` callee + `targs` count, construction `TypeRef`s). Collects
/// the closure-relevant facts in [`Prepass`].
pub(crate) fn prepass(
    module: &BytecodeModule,
    budget: &mut Budget,
) -> Result<Prepass, VerifyError> {
    let limits = budget.limits();
    let defs = &module.type_defs;
    let l1 = limits.max_type_params_per_decl as usize;
    // Early L3 bound on the serialized table: entries with arguments (applications of generic definitions
    // once arity is checked) are counted; the exact aggregate is enforced when the universe is built.
    let n_applied = module
        .instances
        .iter()
        .filter(|e| !e.args.is_empty())
        .count();
    if n_applied as u64 > u64::from(limits.max_distinct_instantiations) {
        return Err(VerifyError::InstantiationBudget);
    }
    for d in defs {
        if d.n_params() > l1 {
            return Err(VerifyError::TooManyTypeParams {
                what: "type definition",
            });
        }
    }
    for (fi, f) in module.functions.iter().enumerate() {
        // Every function needs at least one instruction, so the function table is bounded by the total
        // instruction budget (checked by the caller) before any per-function auxiliary structure is built.
        if f.code.is_empty() {
            return Err(VerifyError::EmptyFunctionCode { func: fi as u32 });
        }
        if f.generic_params.len() > l1 {
            return Err(VerifyError::TooManyTypeParams { what: "function" });
        }
        // A non-generic function has no type environment to resolve open types against, so its open-TypeExpr
        // table must be empty (v4 function layout: `n_type_exprs = 0`). Checked before the table is traversed.
        if f.generic_params.is_empty() && !f.type_exprs.is_empty() {
            return Err(VerifyError::OpenTableInNonGeneric { func: fi as u32 });
        }
        if f.params_ty.len() != f.arity as usize {
            return Err(VerifyError::SignatureArityMismatch {
                func: fi as u32,
                declared_params: f.params_ty.len() as u32,
                arity: u32::from(f.arity),
            });
        }
    }
    for d in defs {
        let scope = d.n_params();
        for s in slots(d) {
            validate_te(s, scope, defs, budget)?;
        }
    }
    let n_serialized = module.instances.len();
    let mut inst_seen = vec![false; n_serialized];
    let mut inst_roots = Vec::new();
    let mut opens = Vec::with_capacity(module.functions.len());
    let mut gcalls = Vec::with_capacity(module.functions.len());
    for (fi, f) in module.functions.iter().enumerate() {
        let fi32 = fi as u32;
        let scope = f.generic_params.len();
        for t in f
            .params_ty
            .iter()
            .chain(std::iter::once(&f.ret_ty))
            .chain(&f.type_exprs)
        {
            validate_te(t, scope, defs, budget)?;
        }
        let mut open_seen = vec![false; f.type_exprs.len()];
        let mut f_opens = Vec::new();
        let mut f_gcalls = Vec::new();
        for (pc, instr) in f.code.iter().enumerate() {
            let pcu = pc as u32;
            match instr {
                Instr::Call { func, targs, .. } => {
                    let callee = module.functions.get(func.0 as usize).ok_or(
                        VerifyError::FuncIndexOutOfRange {
                            func: fi32,
                            pc: pcu,
                        },
                    )?;
                    if targs.len() != callee.generic_params.len() {
                        return Err(VerifyError::TypeArityMismatch {
                            what: "call type-argument count != callee type-parameter count",
                        });
                    }
                    for t in targs {
                        validate_te(t, scope, defs, budget)?;
                    }
                    if !targs.is_empty() {
                        f_gcalls.push(pc);
                    }
                }
                Instr::NewRecord { ty, .. } | Instr::NewEnum { ty, .. } => match *ty {
                    TypeRef::Instance(i) => {
                        let seen = inst_seen.get_mut(i as usize).ok_or(
                            VerifyError::CompositeContract {
                                func: fi32,
                                pc: pcu,
                                what: "construction instance index out of range",
                            },
                        )?;
                        if !*seen {
                            *seen = true;
                            inst_roots.push(i);
                        }
                    }
                    TypeRef::Open(e) => {
                        if scope == 0 {
                            return Err(VerifyError::CompositeContract {
                                func: fi32,
                                pc: pcu,
                                what: "open TypeRef in a non-generic function",
                            });
                        }
                        let seen = open_seen.get_mut(e as usize).ok_or(
                            VerifyError::CompositeContract {
                                func: fi32,
                                pc: pcu,
                                what: "open-TypeExpr index out of range",
                            },
                        )?;
                        if !*seen {
                            *seen = true;
                            f_opens.push(e);
                        }
                    }
                },
                _ => {}
            }
        }
        opens.push(f_opens);
        gcalls.push(f_gcalls);
    }
    Ok(Prepass {
        opens,
        gcalls,
        inst_roots,
    })
}

// ---- Definition graph -----------------------------------------------------------------------------

/// Every composite base a definition references through its slots, **including bases nested inside
/// application arguments** (`Box<Node>` references both `Box` and `Node`). Slot depth is bounded by the
/// pre-pass; collected with an explicit stack.
fn def_refs(def: &TypeDef) -> Vec<usize> {
    let mut out = Vec::new();
    let mut stack: Vec<&TypeExpr> = slots(def).collect();
    while let Some(t) = stack.pop() {
        if let TypeExpr::App { base, args } = t {
            out.push(*base as usize);
            stack.extend(args.iter());
        }
    }
    out
}

/// The definition graph must be a DAG (no direct, indirect, or argument-nested recursion — recursive
/// composite types are rejected in this batch). Iterative three-colour DFS (stack-safe). Bases were range-
/// checked by the pre-pass; re-checked here (controlled error, never an index panic).
pub(crate) fn check_def_graph(defs: &[TypeDef]) -> Result<(), VerifyError> {
    let n = defs.len();
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(n);
    for d in defs {
        let refs = def_refs(d);
        if refs.iter().any(|&j| j >= n) {
            return Err(VerifyError::TypeDefMalformed {
                what: "composite reference index out of range",
            });
        }
        adj.push(refs);
    }
    let mut color = vec![0u8; n]; // 0 white, 1 on path, 2 done
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        color[start] = 1;
        while let Some(&(node, idx)) = stack.last() {
            if let Some(&c) = adj[node].get(idx) {
                if let Some(top) = stack.last_mut() {
                    top.1 += 1;
                }
                match color[c] {
                    0 => {
                        color[c] = 1;
                        stack.push((c, 0));
                    }
                    1 => {
                        return Err(VerifyError::TypeDefMalformed {
                            what: "recursive (cyclic) type definition",
                        })
                    }
                    _ => {}
                }
            } else {
                color[node] = 2;
                stack.pop();
            }
        }
    }
    Ok(())
}

// ---- Growth check ------------------------------------------------------------------------------------

/// Emit the growth edges of one application site: `args` (scoped to the caller declaration, whose
/// parameters are vertices `from..from + n_from`) applied to a callee whose parameters are vertices
/// `to..`. For each argument `j`, one traversal finds, for every caller parameter `i` occurring in it, the
/// **maximum** `App` depth of that occurrence (sound: any deepening is seen); each yields edge
/// `(from + i) → (to + j)` with that weight. Charges L7 per argument node scanned and per edge emitted.
fn app_site_edges(
    args: &[TypeExpr],
    from: usize,
    n_from: usize,
    to: usize,
    edges: &mut Vec<(usize, usize, i64)>,
    budget: &mut Budget,
) -> Result<(), VerifyError> {
    for (j, mu) in args.iter().enumerate() {
        let mut best: Vec<Option<u32>> = vec![None; n_from];
        let mut stack: Vec<(&TypeExpr, u32)> = vec![(mu, 0)];
        while let Some((t, d)) = stack.pop() {
            budget.l7(1)?;
            match t {
                TypeExpr::Prim(_) => {}
                TypeExpr::Param(i) => {
                    let slot = best
                        .get_mut(*i as usize)
                        .ok_or(VerifyError::TypeArityMismatch {
                            what: "type parameter index out of its enclosing scope",
                        })?;
                    *slot = Some(slot.map_or(d, |b| b.max(d)));
                }
                TypeExpr::App { args: inner, .. } => {
                    for a in inner {
                        stack.push((a, d + 1));
                    }
                }
            }
        }
        for (i, depth) in best.iter().enumerate() {
            if let Some(d) = depth {
                budget.l7(1)?;
                edges.push((from + i, to + j, i64::from(*d)));
            }
        }
    }
    Ok(())
}

/// Visit every `App` node of a type expression scoped to a declaration with `n_from` parameters (vertices
/// `from..`), emitting each node's edges to its base definition. Charges L7 per node visited.
fn collect_type_apps(
    te: &TypeExpr,
    from: usize,
    n_from: usize,
    def_off: &[usize],
    edges: &mut Vec<(usize, usize, i64)>,
    budget: &mut Budget,
) -> Result<(), VerifyError> {
    let mut stack: Vec<&TypeExpr> = vec![te];
    while let Some(t) = stack.pop() {
        budget.l7(1)?;
        if let TypeExpr::App { base, args } = t {
            let to = *def_off
                .get(*base as usize)
                .ok_or(VerifyError::TypeArityMismatch {
                    what: "type application base out of range",
                })?;
            app_site_edges(args, from, n_from, to, edges, budget)?;
            stack.extend(args.iter());
        }
    }
    Ok(())
}

/// The **growth check**: rejects a module whose parameter-level dependency graph `G_p` has a
/// reachable strictly-positive-weight cycle (an unbounded instantiation closure), over every application
/// site — definition slots, signatures, open tables, call type arguments (and the applications nested in
/// them). Detection: Bellman–Ford on negated weights from a virtual source (distances start at 0); a
/// relaxation in the `n`-th round proves a negative (i.e. positive-weight) cycle. Sound and conservative.
/// Vertex count is charged to L7 before the distance table is allocated; every edge and every relaxation is
/// charged. Runs **before** the closure, so the closure terminates.
pub(crate) fn growth_check(
    module: &BytecodeModule,
    budget: &mut Budget,
) -> Result<(), VerifyError> {
    let mut n: u64 = 0;
    for d in &module.type_defs {
        n += d.n_params() as u64;
    }
    for f in &module.functions {
        n += f.generic_params.len() as u64;
    }
    if n == 0 {
        return Ok(()); // no generic declaration: no vertices, no possible edge
    }
    budget.l7(n)?;
    let mut def_off = Vec::with_capacity(module.type_defs.len());
    let mut fn_off = Vec::with_capacity(module.functions.len());
    let mut acc = 0usize;
    for d in &module.type_defs {
        def_off.push(acc);
        acc += d.n_params();
    }
    for f in &module.functions {
        fn_off.push(acc);
        acc += f.generic_params.len();
    }
    let n = acc;
    let mut edges: Vec<(usize, usize, i64)> = Vec::new();
    for (i, d) in module.type_defs.iter().enumerate() {
        let np = d.n_params();
        if np == 0 {
            continue; // no caller parameter can occur: no edge
        }
        for s in slots(d) {
            collect_type_apps(s, def_off[i], np, &def_off, &mut edges, budget)?;
        }
    }
    for (fi, f) in module.functions.iter().enumerate() {
        let np = f.generic_params.len();
        if np == 0 {
            continue;
        }
        let from = fn_off[fi];
        for t in f
            .params_ty
            .iter()
            .chain(std::iter::once(&f.ret_ty))
            .chain(&f.type_exprs)
        {
            collect_type_apps(t, from, np, &def_off, &mut edges, budget)?;
        }
        for instr in &f.code {
            if let Instr::Call { func, targs, .. } = instr {
                if targs.is_empty() {
                    continue;
                }
                let to = *fn_off
                    .get(func.0 as usize)
                    .ok_or(VerifyError::TypeArityMismatch {
                        what: "call target out of range in growth analysis",
                    })?;
                app_site_edges(targs, from, np, to, &mut edges, budget)?;
                for t in targs {
                    collect_type_apps(t, from, np, &def_off, &mut edges, budget)?;
                }
            }
        }
    }
    let mut dist = vec![0i64; n];
    for round in 0..n {
        let mut changed = false;
        for &(from, to, w) in &edges {
            budget.l7(1)?;
            let cand = dist[from].saturating_sub(w);
            if cand < dist[to] {
                if round + 1 == n {
                    return Err(VerifyError::ExpandingInstantiation {
                        what: "reachable positive-weight type-parameter cycle",
                    });
                }
                dist[to] = cand;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Ok(())
}

// ---- Frozen canonical universe ----------------------------------------------------------------

/// A closed canonical type: a primitive, or a frozen instance id.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Canon {
    Prim(PrimTy),
    Inst(u32),
}

impl Canon {
    fn to_arg(self) -> InstanceArg {
        match self {
            Canon::Prim(p) => InstanceArg::Prim(p),
            Canon::Inst(id) => InstanceArg::InstanceRef(id),
        }
    }
    fn from_arg(a: &InstanceArg) -> Self {
        match a {
            InstanceArg::Prim(p) => Canon::Prim(*p),
            InstanceArg::InstanceRef(j) => Canon::Inst(*j),
        }
    }
}

/// The frozen canonical instance universe: the serialized table (ids preserved) followed by the instances
/// the closure generated. `ids` is the canonical structural index; `depth[id]` is the `App` nesting depth.
pub(crate) struct Frozen {
    pub(crate) entries: Vec<InstanceEntry>,
    pub(crate) ids: HashMap<InstanceEntry, u32>,
    pub(crate) depth: Vec<u32>,
    pub(crate) n_serialized: usize,
    /// Entries that apply a generic definition (non-empty arguments) — the L3 count.
    pub(crate) n_generic: usize,
}

/// L10 wire bytes of an instance entry (decode rule): base + count, then 1 per primitive / 5 per reference.
fn entry_wire(e: &InstanceEntry) -> u64 {
    6 + e
        .args
        .iter()
        .map(|a| match a {
            InstanceArg::Prim(_) => 1,
            InstanceArg::InstanceRef(_) => 5,
        })
        .sum::<u64>()
}

impl Frozen {
    fn arg_depth(&self, e: &InstanceEntry) -> Result<u32, VerifyError> {
        let mut d = 0u32;
        for a in &e.args {
            if let InstanceArg::InstanceRef(j) = a {
                let dj = *self
                    .depth
                    .get(*j as usize)
                    .ok_or(VerifyError::InstanceMalformed {
                        what: "instance reference is not acyclic / topologically ordered",
                    })?;
                d = d.max(dj);
            }
        }
        Ok(d)
    }

    /// Insert a new canonical entry after checking L4 (depth), L3 (count of applications of generic
    /// definitions), L5 (generated nodes only — the serialized table is not `TypeExpr` nodes) and L10
    /// (bytes), all before the insertion. Every entry reaching here has its arity checked against its base,
    /// so non-empty arguments identify an application of a generic definition; the trivial `App(d, [])` of
    /// a non-generic definition does not consume L3 (it still pays L10).
    fn insert(
        &mut self,
        entry: InstanceEntry,
        serialized: bool,
        budget: &mut Budget,
    ) -> Result<u32, VerifyError> {
        let limits = budget.limits();
        let depth = self.arg_depth(&entry)?.saturating_add(1);
        if depth > limits.max_instantiation_depth {
            return Err(VerifyError::InstantiationTooDeep);
        }
        let applies_generic = !entry.args.is_empty();
        if applies_generic
            && self.n_generic as u64 + 1 > u64::from(limits.max_distinct_instantiations)
        {
            return Err(VerifyError::InstantiationBudget);
        }
        if !serialized {
            let prims = entry
                .args
                .iter()
                .filter(|a| matches!(a, InstanceArg::Prim(_)))
                .count() as u64;
            budget.l5(1 + prims)?;
        }
        budget.l10(entry_wire(&entry))?;
        // Instance ids are u32; trivial entries are not bounded by L3, so the conversion is checked.
        let id = u32::try_from(self.entries.len()).map_err(|_| VerifyError::InstantiationBudget)?;
        self.ids.insert(entry.clone(), id);
        self.entries.push(entry);
        self.depth.push(depth);
        if applies_generic {
            self.n_generic += 1;
        }
        Ok(id)
    }

    /// Seed from the serialized table, re-validating it independently (base range, arity, references
    /// strictly earlier, no duplicate), preserving ids.
    fn seed(module: &BytecodeModule, budget: &mut Budget) -> Result<Self, VerifyError> {
        let mut fz = Frozen {
            entries: Vec::with_capacity(module.instances.len()),
            ids: HashMap::with_capacity(module.instances.len()),
            depth: Vec::with_capacity(module.instances.len()),
            n_serialized: module.instances.len(),
            n_generic: 0,
        };
        for (i, e) in module.instances.iter().enumerate() {
            let def =
                module
                    .type_defs
                    .get(e.base as usize)
                    .ok_or(VerifyError::InstanceMalformed {
                        what: "instance base out of range",
                    })?;
            if e.args.len() != def.n_params() {
                return Err(VerifyError::InstanceMalformed {
                    what: "instance argument count does not match the base's parameter count",
                });
            }
            for a in &e.args {
                if let InstanceArg::InstanceRef(j) = a {
                    if *j as usize >= i {
                        return Err(VerifyError::InstanceMalformed {
                            what: "instance reference is not acyclic / topologically ordered",
                        });
                    }
                }
            }
            if fz.ids.contains_key(e) {
                return Err(VerifyError::InstanceMalformed {
                    what: "duplicate canonical instance in the serialized table",
                });
            }
            fz.insert(e.clone(), true, budget)?;
        }
        Ok(fz)
    }

    /// Canonicalize (intern) a generated closed entry: a hit returns the existing id at no L5 cost.
    fn intern(&mut self, entry: InstanceEntry, budget: &mut Budget) -> Result<u32, VerifyError> {
        if let Some(&id) = self.ids.get(&entry) {
            return Ok(id);
        }
        self.insert(entry, false, budget)
    }
}

/// Substitute a closed environment into a (validated) type expression, interning every composite produced.
/// Charges L7 per node visited. Recursion follows the expression only (depth ≤ L4, validated).
fn subst_canon(
    fz: &mut Frozen,
    te: &TypeExpr,
    tenv: &[Canon],
    budget: &mut Budget,
) -> Result<Canon, VerifyError> {
    budget.l7(1)?;
    match te {
        TypeExpr::Prim(p) => Ok(Canon::Prim(*p)),
        TypeExpr::Param(k) => {
            tenv.get(*k as usize)
                .copied()
                .ok_or(VerifyError::TypeArityMismatch {
                    what: "type parameter index out of scope during substitution",
                })
        }
        TypeExpr::App { base, args } => {
            let mut cargs = Vec::with_capacity(args.len());
            for a in args {
                cargs.push(subst_canon(fz, a, tenv, budget)?.to_arg());
            }
            let id = fz.intern(
                InstanceEntry {
                    base: *base,
                    args: cargs,
                },
                budget,
            )?;
            Ok(Canon::Inst(id))
        }
    }
}

/// Whether a type expression is closed (mentions no `Param`), without side effects. Charges L7 per node.
fn is_closed(te: &TypeExpr, budget: &mut Budget) -> Result<bool, VerifyError> {
    let mut stack: Vec<&TypeExpr> = vec![te];
    while let Some(t) = stack.pop() {
        budget.l7(1)?;
        match t {
            TypeExpr::Prim(_) => {}
            TypeExpr::Param(_) => return Ok(false),
            TypeExpr::App { args, .. } => stack.extend(args.iter()),
        }
    }
    Ok(true)
}

enum Work {
    Inst(u32),
    Func(u32, Vec<Canon>),
}

/// The bounded worklist state. `seen_inst[id]` is set when an instance is **scheduled** (each is scheduled
/// and processed at most once); serialized instances are interned but start unscheduled (skip on
/// processed, never on interned). Non-generic function roots are deduplicated by index; generic function
/// instantiations by their canonical concrete key, each charging L6 when first scheduled (only generic functions consume L6).
struct Closure {
    work: Vec<Work>,
    seen_inst: Vec<bool>,
    seen_fn: Vec<bool>,
    seen_gen: HashSet<(u32, Vec<Canon>)>,
}

impl Closure {
    fn push_inst(&mut self, id: u32) {
        let i = id as usize;
        if i >= self.seen_inst.len() {
            self.seen_inst.resize(i + 1, false);
        }
        if !self.seen_inst[i] {
            self.seen_inst[i] = true;
            self.work.push(Work::Inst(id));
        }
    }

    fn push_canon(&mut self, c: Canon) {
        if let Canon::Inst(id) = c {
            self.push_inst(id);
        }
    }

    fn push_func(
        &mut self,
        module: &BytecodeModule,
        f: u32,
        targs: Vec<Canon>,
        budget: &mut Budget,
    ) -> Result<(), VerifyError> {
        let func = module
            .functions
            .get(f as usize)
            .ok_or(VerifyError::InstanceMalformed {
                what: "function-instantiation index out of range",
            })?;
        if func.generic_params.is_empty() {
            if let Some(seen) = self.seen_fn.get_mut(f as usize) {
                if !*seen {
                    *seen = true;
                    self.work.push(Work::Func(f, targs));
                }
            }
            return Ok(());
        }
        budget.l7(1 + targs.len() as u64)?; // canonical key hashing/comparison
        let key = (f, targs);
        if self.seen_gen.contains(&key) {
            return Ok(());
        }
        if self.seen_gen.len() as u64 + 1 > u64::from(budget.limits().max_function_instantiations) {
            return Err(VerifyError::FunctionInstantiationBudget);
        }
        self.work.push(Work::Func(key.0, key.1.clone()));
        self.seen_gen.insert(key);
        Ok(())
    }
}

/// Build the frozen canonical universe: seed the serialized table, then run the bounded worklist
/// from the roots — R1 serialized instances, R2 closed slot applications, R3 closed signature applications,
/// R4 `TypeRef::Instance` constructions, R5 closed generic calls, and every non-generic function as an entry
/// point — visiting every substituted slot/signature/argument (`composites(subst(·))`). Terminates because
/// the growth check ran first; bounded by L3/L4/L5/L6/L7/L10.
pub(crate) fn build_closure(
    module: &BytecodeModule,
    pre: &Prepass,
    budget: &mut Budget,
) -> Result<Frozen, VerifyError> {
    let defs = &module.type_defs;
    let mut fz = Frozen::seed(module, budget)?;
    let mut cl = Closure {
        work: Vec::new(),
        seen_inst: vec![false; fz.entries.len()],
        seen_fn: vec![false; module.functions.len()],
        seen_gen: HashSet::new(),
    };
    for id in 0..fz.n_serialized as u32 {
        cl.push_inst(id); // R1
    }
    for d in defs {
        for s in slots(d) {
            if matches!(s, TypeExpr::App { .. }) && is_closed(s, budget)? {
                let c = subst_canon(&mut fz, s, &[], budget)?; // R2
                cl.push_canon(c);
            }
        }
    }
    for f in &module.functions {
        for t in f.params_ty.iter().chain(std::iter::once(&f.ret_ty)) {
            if matches!(t, TypeExpr::App { .. }) && is_closed(t, budget)? {
                let c = subst_canon(&mut fz, t, &[], budget)?; // R3
                cl.push_canon(c);
            }
        }
    }
    for &i in &pre.inst_roots {
        cl.push_inst(i); // R4
    }
    for (fi, f) in module.functions.iter().enumerate() {
        for &pc in &pre.gcalls[fi] {
            if let Some(Instr::Call {
                func: g, targs: tg, ..
            }) = f.code.get(pc)
            {
                let mut closed = true;
                for t in tg {
                    if !is_closed(t, budget)? {
                        closed = false;
                        break;
                    }
                }
                if closed {
                    let mut cargs = Vec::with_capacity(tg.len());
                    for t in tg {
                        cargs.push(subst_canon(&mut fz, t, &[], budget)?);
                    }
                    cl.push_func(module, g.0, cargs, budget)?; // R5
                }
            }
        }
        if f.generic_params.is_empty() {
            cl.push_func(module, fi as u32, Vec::new(), budget)?; // entry points
        }
    }

    while let Some(item) = cl.work.pop() {
        budget.l7(1)?;
        match item {
            Work::Inst(id) => {
                let entry =
                    fz.entries
                        .get(id as usize)
                        .cloned()
                        .ok_or(VerifyError::InstanceMalformed {
                            what: "scheduled instance id out of range",
                        })?;
                let tenv: Vec<Canon> = entry.args.iter().map(Canon::from_arg).collect();
                for a in &tenv {
                    cl.push_canon(*a); // nested concrete arguments join the closure
                }
                let def = def_at(defs, entry.base)?;
                for s in slots(def) {
                    let c = subst_canon(&mut fz, s, &tenv, budget)?;
                    cl.push_canon(c);
                }
            }
            Work::Func(fi, targs) => {
                let f =
                    module
                        .functions
                        .get(fi as usize)
                        .ok_or(VerifyError::InstanceMalformed {
                            what: "function-instantiation index out of range",
                        })?;
                for a in &targs {
                    cl.push_canon(*a);
                }
                for t in f.params_ty.iter().chain(std::iter::once(&f.ret_ty)) {
                    let c = subst_canon(&mut fz, t, &targs, budget)?;
                    cl.push_canon(c);
                }
                for &e in &pre.opens[fi as usize] {
                    let te =
                        f.type_exprs
                            .get(e as usize)
                            .ok_or(VerifyError::InstanceMalformed {
                                what: "open-TypeExpr index out of range",
                            })?;
                    let c = subst_canon(&mut fz, te, &targs, budget)?;
                    cl.push_canon(c);
                }
                for &pc in &pre.gcalls[fi as usize] {
                    if let Some(Instr::Call {
                        func: g, targs: tg, ..
                    }) = f.code.get(pc)
                    {
                        let mut cargs = Vec::with_capacity(tg.len());
                        for t in tg {
                            cargs.push(subst_canon(&mut fz, t, &targs, budget)?);
                        }
                        cl.push_func(module, g.0, cargs, budget)?;
                    }
                }
            }
        }
    }
    Ok(fz)
}

/// The capabilities of every frozen instance, in id order (each instance's references point to smaller ids:
/// serialized ones by validation, generated ones because arguments are interned before their parent), with
/// the closed bound-entailment check: every argument's capabilities contain its base
/// parameter's bounds.
pub(crate) fn instance_caps(
    fz: &Frozen,
    defs: &[TypeDef],
    caps: &mut CapsEval,
    budget: &mut Budget,
) -> Result<Vec<CapabilityBits>, VerifyError> {
    let mut out: Vec<CapabilityBits> = Vec::with_capacity(fz.entries.len());
    for e in &fz.entries {
        budget.l9(1 + e.args.len() as u64)?;
        let bounds = def_at(defs, e.base)?.params();
        if bounds.len() != e.args.len() {
            return Err(VerifyError::InstanceMalformed {
                what: "frozen instance arity != base parameter count",
            });
        }
        let mut ks = Vec::with_capacity(e.args.len());
        for (a, bound) in e.args.iter().zip(bounds) {
            let c = match a {
                InstanceArg::Prim(p) => prim_caps(*p),
                InstanceArg::InstanceRef(j) => {
                    *out.get(*j as usize).ok_or(VerifyError::InstanceMalformed {
                        what: "instance reference is not acyclic / topologically ordered",
                    })?
                }
            };
            if !c.contains(*bound) {
                return Err(VerifyError::BoundNotSatisfied {
                    what: "instance argument does not satisfy the base parameter's bounds",
                });
            }
            ks.push(c.0);
        }
        out.push(caps.app(defs, e.base, ks, budget)?);
    }
    Ok(out)
}

// ---- Resolved universe ----------------------------------------------------------------------------

/// The frozen universe with each instance's resolved component types (concrete), capabilities and base
/// definition. Indexed by `TypeInstanceId`.
pub(crate) struct Universe {
    pub(crate) frozen: Frozen,
    pub(crate) base: Vec<u32>,
    /// Record instances: each field's resolved type (empty for enums).
    pub(crate) fields: Vec<Vec<ValTy>>,
    /// Enum instances: per-variant resolved payload types (empty for records).
    pub(crate) variants: Vec<Vec<Vec<ValTy>>>,
    pub(crate) caps: Vec<CapabilityBits>,
}

pub(crate) fn val_ty_of_prim(p: PrimTy) -> ValTy {
    match p {
        PrimTy::Unit => ValTy::Unit,
        PrimTy::Bool => ValTy::Bool,
        PrimTy::Int => ValTy::Int,
        PrimTy::Float => ValTy::Float,
        PrimTy::Str => ValTy::Str,
    }
}

fn prim_of(v: ValTy) -> Option<PrimTy> {
    match v {
        ValTy::Unit => Some(PrimTy::Unit),
        ValTy::Bool => Some(PrimTy::Bool),
        ValTy::Int => Some(PrimTy::Int),
        ValTy::Float => Some(PrimTy::Float),
        ValTy::Str => Some(PrimTy::Str),
        ValTy::Composite(_) => None,
    }
}

fn canon_val(c: Canon) -> ValTy {
    match c {
        Canon::Prim(p) => val_ty_of_prim(p),
        Canon::Inst(id) => ValTy::Composite(id),
    }
}

/// Resolve a type expression under a closed environment by **lookup only** in the frozen table (the closure
/// already interned everything reachable; a miss is a controlled closure-incompleteness error, never a new
/// id). Charges L7 per node.
fn resolve_lookup(
    fz: &Frozen,
    te: &TypeExpr,
    tenv: &[Canon],
    budget: &mut Budget,
) -> Result<Canon, VerifyError> {
    budget.l7(1)?;
    match te {
        TypeExpr::Prim(p) => Ok(Canon::Prim(*p)),
        TypeExpr::Param(k) => {
            tenv.get(*k as usize)
                .copied()
                .ok_or(VerifyError::TypeArityMismatch {
                    what: "type parameter index out of scope during resolution",
                })
        }
        TypeExpr::App { base, args } => {
            let mut cargs = Vec::with_capacity(args.len());
            for a in args {
                cargs.push(resolve_lookup(fz, a, tenv, budget)?.to_arg());
            }
            let key = InstanceEntry {
                base: *base,
                args: cargs,
            };
            fz.ids
                .get(&key)
                .map(|&id| Canon::Inst(id))
                .ok_or(VerifyError::InstanceMalformed {
                    what: "type not present in the frozen instance universe",
                })
        }
    }
}

pub(crate) fn build_universe(
    frozen: Frozen,
    caps: Vec<CapabilityBits>,
    defs: &[TypeDef],
    budget: &mut Budget,
) -> Result<Universe, VerifyError> {
    let n = frozen.entries.len();
    let mut base = Vec::with_capacity(n);
    let mut fields = Vec::with_capacity(n);
    let mut variants = Vec::with_capacity(n);
    for e in &frozen.entries {
        let tenv: Vec<Canon> = e.args.iter().map(Canon::from_arg).collect();
        base.push(e.base);
        match def_at(defs, e.base)? {
            TypeDef::Record { fields: fs, .. } => {
                let mut rf = Vec::with_capacity(fs.len());
                for (_, te) in fs {
                    rf.push(canon_val(resolve_lookup(&frozen, te, &tenv, budget)?));
                }
                fields.push(rf);
                variants.push(Vec::new());
            }
            TypeDef::Enum { variants: vs, .. } => {
                fields.push(Vec::new());
                let mut ev = Vec::with_capacity(vs.len());
                for v in vs {
                    let mut pv = Vec::with_capacity(v.payloads.len());
                    for te in &v.payloads {
                        pv.push(canon_val(resolve_lookup(&frozen, te, &tenv, budget)?));
                    }
                    ev.push(pv);
                }
                variants.push(ev);
            }
        }
    }
    Ok(Universe {
        frozen,
        base,
        fields,
        variants,
        caps,
    })
}

impl Universe {
    /// Resolve a **closed** type expression to its concrete type (lookup only).
    pub(crate) fn resolve_closed(
        &self,
        te: &TypeExpr,
        budget: &mut Budget,
    ) -> Result<ValTy, VerifyError> {
        Ok(canon_val(resolve_lookup(&self.frozen, te, &[], budget)?))
    }
}

// ---- Function-scoped symbolic types (shared-body verification) -----------------------------------

/// The verifier's static type of a register, valid only inside the function being verified. A concrete
/// type is `C`; `Param(k)` is the function's k-th abstract type parameter; `Sym(i)` is a node of the
/// function-scoped canonical arena (a generic application with at least one symbolic argument, or a closed
/// application absent from the frozen universe). Never part of the public `ValTy`, never stored beyond the
/// function's verification, never interned into the frozen universe.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum VTy {
    C(ValTy),
    Param(u16),
    Sym(u32),
}

impl VTy {
    pub(crate) fn name(self) -> &'static str {
        match self {
            VTy::C(v) => v.name(),
            VTy::Param(_) => "type parameter",
            VTy::Sym(_) => "generic type application",
        }
    }
}

/// One arena node: `base<args…>` with canonical arguments.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct SymNode {
    base: u32,
    args: Vec<VTy>,
}

/// The function-scoped canonical symbolic arena (structural interning: one id per structure).
#[derive(Default)]
struct Arena {
    nodes: Vec<SymNode>,
    ids: HashMap<SymNode, u32>,
    depth: Vec<u32>,
    caps: Vec<Option<CapabilityBits>>,
    /// Whether the node mentions a type parameter (directly or through an argument node): an **abstract**
    /// type, as opposed to a closed application that is merely absent from the frozen universe.
    open: Vec<bool>,
    /// Projection memo: `(node, variant | u32::MAX for a record field, slot)` → component type.
    proj: HashMap<(u32, u32, u32), VTy>,
}

/// The per-function scope of symbolic types: whether the function is generic, its parameters' declared
/// bounds (Γ), and its arena. A non-generic function's arena must stay empty (every closed type it can name
/// is in the frozen universe by the closure guarantee); creating a node there is a controlled error.
pub(crate) struct Scope<'m> {
    pub(crate) generic: bool,
    gamma: &'m [CapabilityBits],
    arena: Arena,
}

impl<'m> Scope<'m> {
    pub(crate) fn new(gamma: &'m [CapabilityBits]) -> Self {
        Scope {
            generic: !gamma.is_empty(),
            gamma,
            arena: Arena::default(),
        }
    }
}

/// The module-wide state shared by all function verifications: the definitions, the resolved universe, the
/// capability evaluator, and the aggregate budget.
pub(crate) struct Gen<'m, 'l> {
    pub(crate) defs: &'m [TypeDef],
    pub(crate) uni: Universe,
    pub(crate) caps: CapsEval,
    pub(crate) budget: Budget<'l>,
}

impl<'m, 'l> Gen<'m, 'l> {
    /// Canonicalize a (validated) type expression under the environment `env` (`Param(k)` ↦ `env[k]`) within
    /// a function scope. Charges L7 per node. Recursion follows the expression (depth ≤ L4).
    pub(crate) fn canon(
        &mut self,
        sc: &mut Scope,
        te: &TypeExpr,
        env: &[VTy],
    ) -> Result<VTy, VerifyError> {
        self.budget.l7(1)?;
        match te {
            TypeExpr::Prim(p) => Ok(VTy::C(val_ty_of_prim(*p))),
            TypeExpr::Param(k) => {
                env.get(*k as usize)
                    .copied()
                    .ok_or(VerifyError::TypeArityMismatch {
                        what: "type parameter index out of scope during canonicalization",
                    })
            }
            TypeExpr::App { base, args } => {
                let mut cargs = Vec::with_capacity(args.len());
                for a in args {
                    cargs.push(self.canon(sc, a, env)?);
                }
                self.mk_app(sc, *base, cargs)
            }
        }
    }

    /// The canonical representation of `base<args…>`: the frozen instance when every argument is concrete
    /// and the instance exists; otherwise an arena node (created on first use: L4 depth, L5 and L10 charged
    /// before insertion). Deterministic given the frozen universe, so each structure has one representation.
    fn mk_app(&mut self, sc: &mut Scope, base: u32, args: Vec<VTy>) -> Result<VTy, VerifyError> {
        if args.iter().all(|a| matches!(a, VTy::C(_))) {
            let mut ia = Vec::with_capacity(args.len());
            for a in &args {
                if let VTy::C(v) = a {
                    ia.push(match (prim_of(*v), v) {
                        (Some(p), _) => InstanceArg::Prim(p),
                        (None, ValTy::Composite(id)) => InstanceArg::InstanceRef(*id),
                        (None, _) => {
                            return Err(VerifyError::InstanceMalformed {
                                what: "non-canonical instance argument",
                            })
                        }
                    });
                }
            }
            let key = InstanceEntry { base, args: ia };
            if let Some(&id) = self.uni.frozen.ids.get(&key) {
                return Ok(VTy::C(ValTy::Composite(id)));
            }
        }
        if !sc.generic {
            return Err(VerifyError::InstanceMalformed {
                what: "closed type absent from the frozen instance universe",
            });
        }
        let node = SymNode { base, args };
        if let Some(&s) = sc.arena.ids.get(&node) {
            return Ok(VTy::Sym(s));
        }
        let limits = self.budget.limits();
        let mut d = 0u32;
        let mut leaves = 0u64;
        let mut bytes = 7u64;
        let mut open = false;
        for a in &node.args {
            match a {
                VTy::C(ValTy::Composite(id)) => {
                    d = d.max(
                        self.uni
                            .frozen
                            .depth
                            .get(*id as usize)
                            .copied()
                            .unwrap_or(0),
                    );
                    bytes += 5;
                }
                VTy::C(_) => {
                    leaves += 1;
                    bytes += 1;
                }
                VTy::Param(_) => {
                    leaves += 1;
                    bytes += 3;
                    open = true;
                }
                VTy::Sym(s) => {
                    d = d.max(sc.arena.depth.get(*s as usize).copied().unwrap_or(0));
                    open |= sc.arena.open.get(*s as usize).copied().unwrap_or(true);
                    bytes += 5;
                }
            }
        }
        let depth = d.saturating_add(1);
        if depth > limits.max_instantiation_depth {
            return Err(VerifyError::InstantiationTooDeep);
        }
        self.budget.l5(1 + leaves)?;
        self.budget.l10(bytes)?;
        let s = sc.arena.nodes.len() as u32;
        sc.arena.ids.insert(node.clone(), s);
        sc.arena.nodes.push(node);
        sc.arena.depth.push(depth);
        sc.arena.caps.push(None);
        sc.arena.open.push(open);
        Ok(VTy::Sym(s))
    }

    /// Whether a type is **abstract** in this scope: a type parameter, or an arena node that mentions one.
    /// A closed type is never abstract, whether it is a frozen instance or (in a function the closure never
    /// reached) an arena node — so a rule keyed on abstractness gives the same verdict either way.
    pub(crate) fn is_abstract(&self, sc: &Scope, t: VTy) -> bool {
        match t {
            VTy::Param(_) => true,
            VTy::Sym(s) => sc.arena.open.get(s as usize).copied().unwrap_or(true),
            VTy::C(_) => false,
        }
    }

    /// The capabilities a type provides in this scope: the primitive dictionary, a frozen instance's
    /// derived capabilities, a parameter's declared bounds (Γ), or — for an arena node — the compositional
    /// derivation over its arguments' capabilities (memoized per node; the scope's Γ is fixed).
    pub(crate) fn caps_of(
        &mut self,
        sc: &mut Scope,
        t: VTy,
    ) -> Result<CapabilityBits, VerifyError> {
        match t {
            VTy::C(ValTy::Composite(id)) => {
                self.uni
                    .caps
                    .get(id as usize)
                    .copied()
                    .ok_or(VerifyError::InstanceMalformed {
                        what: "instance id out of range",
                    })
            }
            VTy::C(v) => Ok(prim_of(v).map(prim_caps).unwrap_or_default()),
            VTy::Param(k) => {
                sc.gamma
                    .get(k as usize)
                    .copied()
                    .ok_or(VerifyError::TypeArityMismatch {
                        what: "type parameter index out of its enclosing scope",
                    })
            }
            VTy::Sym(s) => {
                if let Some(Some(c)) = sc.arena.caps.get(s as usize) {
                    return Ok(*c);
                }
                self.budget.l9(1)?;
                let node = sc.arena.nodes.get(s as usize).cloned().ok_or(
                    VerifyError::InstanceMalformed {
                        what: "symbolic type id out of range",
                    },
                )?;
                let mut ks = Vec::with_capacity(node.args.len());
                for a in &node.args {
                    ks.push(self.caps_of(sc, *a)?.0);
                }
                let c = self.caps.app(self.defs, node.base, ks, &mut self.budget)?;
                sc.arena.caps[s as usize] = Some(c);
                Ok(c)
            }
        }
    }

    /// The definition behind a composite type (concrete instance or arena node), or `None` for a primitive or
    /// a bare type parameter.
    pub(crate) fn comp_def(&self, sc: &Scope, t: VTy) -> Option<&'m TypeDef> {
        let base = match t {
            VTy::C(ValTy::Composite(id)) => *self.uni.base.get(id as usize)?,
            VTy::Sym(s) => sc.arena.nodes.get(s as usize)?.base,
            _ => return None,
        };
        self.defs.get(base as usize)
    }

    /// Component type `(variant, slot)` of a composite (`variant == u32::MAX` selects record field `slot`), or
    /// `None` when out of range / not that kind. Concrete instances read the resolved universe; arena nodes
    /// substitute the base slot with the node's arguments (memoized).
    pub(crate) fn component(
        &mut self,
        sc: &mut Scope,
        t: VTy,
        variant: u32,
        slot: u32,
    ) -> Result<Option<VTy>, VerifyError> {
        match t {
            VTy::C(ValTy::Composite(id)) => {
                let i = id as usize;
                let r = if variant == u32::MAX {
                    self.uni.fields.get(i).and_then(|f| f.get(slot as usize))
                } else {
                    self.uni
                        .variants
                        .get(i)
                        .and_then(|v| v.get(variant as usize))
                        .and_then(|p| p.get(slot as usize))
                };
                Ok(r.map(|v| VTy::C(*v)))
            }
            VTy::Sym(s) => {
                if let Some(&r) = sc.arena.proj.get(&(s, variant, slot)) {
                    return Ok(Some(r));
                }
                let node = match sc.arena.nodes.get(s as usize) {
                    Some(n) => n.clone(),
                    None => return Ok(None),
                };
                let te = match (self.defs.get(node.base as usize), variant) {
                    (Some(TypeDef::Record { fields, .. }), u32::MAX) => {
                        fields.get(slot as usize).map(|(_, t)| t)
                    }
                    (Some(TypeDef::Enum { variants, .. }), v) if v != u32::MAX => variants
                        .get(v as usize)
                        .and_then(|vv| vv.payloads.get(slot as usize)),
                    _ => None,
                };
                let Some(te) = te else { return Ok(None) };
                let r = self.canon(sc, te, &node.args)?;
                sc.arena.proj.insert((s, variant, slot), r);
                Ok(Some(r))
            }
            _ => Ok(None),
        }
    }
}

#[cfg(test)]
mod tests;
