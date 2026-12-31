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
//!   `Prim`/`Param`/`App`/`Func` node of every serialized `TypeExpr`), plus `1 + p` per closed-table entry
//!   (`p` = primitive arguments; a reference names an entry already charged), for serialized and generated
//!   entries alike, plus each function-scoped symbolic node — 1 for the application node + 1 per primitive
//!   (or parameter) argument. Interning hits, lookups, traversals and re-substitutions that yield an
//!   existing node charge no L5.
//! - **L7** (substitution/canonicalization/traversal work) — a **single** counter shared by the growth
//!   analysis, the closure construction, the component resolution of the frozen universe, and the
//!   canonicalization done while verifying function bodies: 1 per type-expression node visited, 1 per closure
//!   work item, 1 per growth vertex, edge, and edge relaxation, and `1 + n` per interning attempt of a
//!   generated closed entry with `n` arguments (charged before hashing, hit or miss).
//! - **L9** (capability derivation) — 1 per node visited, per derivation-frame pass, per symbolic node and per
//!   frozen instance derived.
//! - **L10** (generic metadata bytes) — the exact decode wire sizes (`TypeExpr` Prim 1 / Param 3 / App 7 /
//!   Func 3, each child by its own rule; closed instance `7 + Σ args`, closed function type
//!   `3 + Σ params + ret`, with 1 per primitive argument and 5 per reference), for serialized and generated
//!   structures.

use std::collections::{HashMap, HashSet};

use crate::verify::{ValTy, VerifyError, VerifyLimits};
use crate::{
    BytecodeModule, CapabilityBits, ClosedArg, ClosedEntry, CollCtor, CollEntry, FuncTypeEntry,
    FunctionChunk, FunctionKind, InstanceEntry, Instr, PrimTy, TypeDef, TypeExpr, TypeRef,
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
    /// Whole-body scans performed by [`body_uses_load_self`] (a statistic, not a limit).
    pub(crate) body_scans: u64,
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
            body_scans: 0,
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
///
/// An opaque value type has exactly the capabilities the registry declares for it (`opaque`, by value-type id); an id
/// the registry does not declare has none (fail closed: every requirement on it is refused). The ids a module names
/// are imported, hence registry ids, before any capability is derived.
pub(crate) fn prim_caps(p: PrimTy, opaque: &[CapabilityBits]) -> CapabilityBits {
    use CapabilityBits as C;
    match p {
        PrimTy::Opaque(id) => opaque.get(usize::from(id)).copied().unwrap_or_default(),
        PrimTy::Int | PrimTy::Str => {
            CapabilityBits(C::EQUATABLE.0 | C::HASHABLE.0 | C::COMPARABLE.0 | C::PRINTABLE.0)
        }
        PrimTy::Bool => CapabilityBits(C::EQUATABLE.0 | C::HASHABLE.0 | C::PRINTABLE.0),
        PrimTy::Float => CapabilityBits(C::EQUATABLE.0 | C::COMPARABLE.0 | C::PRINTABLE.0),
        PrimTy::Unit => C::EQUATABLE,
        // `Error` is printable only; a handle provides no capability (no equality, ordering, hashing or printing).
        PrimTy::Error => C::PRINTABLE,
        PrimTy::Handle(_) => CapabilityBits(0),
    }
}

/// The capabilities every **function type** provides: `Equatable` (by value identity) and `Printable` (an
/// opaque rendering of the static type). Never `Hashable`, never `Comparable`.
pub(crate) const FUNC_CAPS: CapabilityBits =
    CapabilityBits(CapabilityBits::EQUATABLE.0 | CapabilityBits::PRINTABLE.0);

/// The capabilities a composite can derive at most: `Equatable`, `Hashable` and `Printable` (each iff
/// every component provides it). `Comparable` is never derivable for a composite.
const COMPOSITE_CAPS: CapabilityBits = CapabilityBits(
    CapabilityBits::EQUATABLE.0 | CapabilityBits::HASHABLE.0 | CapabilityBits::PRINTABLE.0,
);

/// The capabilities a collection type can have: never `Hashable` or `Comparable` (format v8).
const COLL_CAPS: CapabilityBits =
    CapabilityBits(CapabilityBits::EQUATABLE.0 | CapabilityBits::PRINTABLE.0);

/// The capabilities of a collection or weak type from its arguments' capabilities: a list, map or set is
/// `{Equatable, Printable}` intersected with every argument's capabilities; a weak reference is `{Equatable,
/// Printable}` whatever it names.
pub(crate) fn coll_caps(ctor: CollCtor, args: &[CapabilityBits]) -> CapabilityBits {
    match ctor {
        CollCtor::Weak => COLL_CAPS,
        CollCtor::List | CollCtor::Map | CollCtor::Set => {
            CapabilityBits(args.iter().fold(COLL_CAPS.0, |a, c| a & c.0))
        }
    }
}

/// The capability admissibility of a collection type's arguments: a map key and a set element must be
/// `Hashable`.
pub(crate) fn coll_admissible(ctor: CollCtor, args: &[CapabilityBits]) -> Result<(), VerifyError> {
    let key = match ctor {
        CollCtor::Map | CollCtor::Set => args.first(),
        CollCtor::List | CollCtor::Weak => None,
    };
    match key {
        Some(c) if !c.contains(CapabilityBits::HASHABLE) => Err(VerifyError::BoundNotSatisfied {
            what: "a map key or set element type is not Hashable",
        }),
        _ => Ok(()),
    }
}

/// The structural admissibility of a weak type: `Weak<T>` names a list, map or set type (syntactically;
/// never a type parameter, a weak type or any other type).
fn weak_target_ok(t: &TypeExpr) -> bool {
    matches!(t, TypeExpr::Coll { ctor, .. } if ctor.is_collection())
}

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
    /// The declared capabilities of the registry's opaque value types, by id (fixed for the verification).
    pub(crate) opaque: Vec<CapabilityBits>,
}

impl CapsEval {
    /// An evaluator for a registry whose opaque value types declare `opaque` (by id).
    pub(crate) fn with_opaque(opaque: Vec<CapabilityBits>) -> Self {
        CapsEval {
            memo: HashMap::new(),
            opaque,
        }
    }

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
            TypeExpr::Prim(p) => Ok(SlotCaps::Known(prim_caps(*p, &self.opaque))),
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
            // A function leaf provides its fixed capabilities whatever its parameter and return types.
            TypeExpr::Func { .. } => Ok(SlotCaps::Known(FUNC_CAPS)),
            TypeExpr::Coll { ctor, args } => {
                let mut ks = Vec::with_capacity(args.len());
                for a in args {
                    match self.eval_slot(defs, a, argcaps, budget)? {
                        SlotCaps::Known(c) => ks.push(c),
                        missing @ SlotCaps::Missing(..) => return Ok(missing),
                    }
                }
                Ok(SlotCaps::Known(coll_caps(*ctor, &ks)))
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
            TypeExpr::Prim(p) => Ok(prim_caps(*p, &self.opaque)),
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
            TypeExpr::Func { params, ret } => {
                // A function type provides `FUNC_CAPS` regardless of its components; its components are
                // still visited when the universal entailment rule is being checked, so an application
                // nested in a parameter or return type satisfies its base's bounds.
                if entail {
                    for t in params.iter().chain(std::iter::once(&**ret)) {
                        self.type_expr(defs, t, gamma, entail, budget)?;
                    }
                }
                Ok(FUNC_CAPS)
            }
            TypeExpr::Coll { ctor, args } => {
                let mut ks = Vec::with_capacity(args.len());
                for a in args {
                    ks.push(self.type_expr(defs, a, gamma, entail, budget)?);
                }
                if entail {
                    coll_admissible(*ctor, &ks)?;
                }
                Ok(coll_caps(*ctor, &ks))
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
    /// Per function: the pcs of every `MakeFunc` and `MakeClosure` (generic or not): the sites that make a function
    /// value, whose target's signature identity execution needs.
    pub(crate) fvals: Vec<Vec<usize>>,
    /// Per function: whether its body contains `LoadSelf` (then each of its executable instances needs its signature
    /// identity). Determined once per function here, so the closure never rescans a body per instance.
    pub(crate) load_self: Vec<bool>,
    /// The distinct serialized instance ids named by `TypeRef::Instance` constructions (closure root R4).
    pub(crate) inst_roots: Vec<u32>,
}

/// L10 wire bytes of one serialized `TypeExpr` node (decode rule).
fn te_wire(t: &TypeExpr) -> u64 {
    match t {
        TypeExpr::Prim(_) => 1,
        TypeExpr::Param(_) => 3,
        TypeExpr::App { .. } => 7,
        TypeExpr::Func { .. } => 3,
        TypeExpr::Coll { .. } => 1,
    }
}

/// Validate one serialized type expression **iteratively** (no native recursion): every `Param(k)` is in its
/// enclosing scope (`k < scope`), every `App` base is in range and applied with exactly its parameter count,
/// every `Func` has at most `max_function_type_params` parameters (checked before its children are pushed),
/// and `App`/`Func` nesting stays within L4 (a node at depth `d` is rejected when `d ≥ max_instantiation_depth`,
/// the decode convention). Each node charges L5 + L10 before its children are examined. A function type may
/// mention the enclosing declaration's type parameters (an **open** function type); it is substituted like an
/// application. Returns whether the expression mentions a type parameter, found by this same charged walk.
fn validate_te(
    te: &TypeExpr,
    scope: usize,
    defs: &[TypeDef],
    budget: &mut Budget,
) -> Result<bool, VerifyError> {
    let mut open = false;
    let max_depth = budget.limits().max_instantiation_depth;
    let max_fparams = budget.limits().max_function_type_params as usize;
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
                open = true;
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
            TypeExpr::Func { params, ret } => {
                if depth >= max_depth {
                    return Err(VerifyError::InstantiationTooDeep);
                }
                if params.len() > max_fparams {
                    return Err(VerifyError::TooManyFunctionTypeParams);
                }
                for a in params.iter().chain(std::iter::once(&**ret)) {
                    stack.push((a, depth + 1));
                }
            }
            // A collection type (format v8): its argument count is fixed by the constructor (a directly built
            // module is checked too); a weak type names a list, map or set type.
            TypeExpr::Coll { ctor, args } => {
                if depth >= max_depth {
                    return Err(VerifyError::InstantiationTooDeep);
                }
                if args.len() != ctor.arity() {
                    return Err(VerifyError::TypeArityMismatch {
                        what: "collection type argument count != constructor arity",
                    });
                }
                if *ctor == CollCtor::Weak && !args.first().is_some_and(weak_target_ok) {
                    return Err(VerifyError::BoundNotSatisfied {
                        what: "a weak type does not name a list, map or set type",
                    });
                }
                for a in args {
                    stack.push((a, depth + 1));
                }
            }
        }
    }
    Ok(open)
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
        .closed
        .iter()
        .filter(|e| matches!(e, ClosedEntry::Instance(i) if !i.args.is_empty()))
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
        // The valid function kind/capture-count combinations (re-checked here for a directly constructed
        // module): a plain function has no captures; a closure body has at most L14 of them. Checked before
        // any capture slot is examined.
        if f.captures.len() > limits.max_captures_per_closure as usize {
            return Err(VerifyError::TooManyCaptures { func: fi as u32 });
        }
        if f.kind == FunctionKind::Plain && !f.captures.is_empty() {
            return Err(VerifyError::MalformedFunctionKind { func: fi as u32 });
        }
        if f.generic_params.len() > l1 {
            return Err(VerifyError::TooManyTypeParams { what: "function" });
        }
        // A non-generic function has no type environment to resolve open types against, so its type table may hold
        // only closed types (used by `CellNew`). Every entry, used or not, is validated and charged here, at this stage,
        // by the walk that also reports whether it mentions a type parameter (each entry is validated first, then its
        // parameters are refused, as at decode); the table is not walked again below.
        if f.generic_params.is_empty() {
            for t in &f.type_exprs {
                if validate_te(t, usize::MAX, defs, budget)? {
                    return Err(VerifyError::OpenTableInNonGeneric { func: fi as u32 });
                }
            }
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
    let n_serialized = module.closed.len();
    let mut inst_seen = vec![false; n_serialized];
    let mut inst_roots = Vec::new();
    let mut opens = Vec::with_capacity(module.functions.len());
    let mut gcalls = Vec::with_capacity(module.functions.len());
    let mut fvals = Vec::with_capacity(module.functions.len());
    let mut load_self = Vec::with_capacity(module.functions.len());
    for (fi, f) in module.functions.iter().enumerate() {
        let fi32 = fi as u32;
        let scope = f.generic_params.len();
        // A generic function's table is validated here; a non-generic function's was validated above.
        let table: &[TypeExpr] = if scope == 0 { &[] } else { &f.type_exprs };
        for t in f
            .params_ty
            .iter()
            .chain(std::iter::once(&f.ret_ty))
            .chain(table)
            .chain(f.captures.iter().map(|c| &c.ty))
        {
            validate_te(t, scope, defs, budget)?;
        }
        let mut open_seen = vec![false; f.type_exprs.len()];
        let mut f_opens = Vec::new();
        let mut f_gcalls = Vec::new();
        let mut f_fvals = Vec::new();
        for (pc, instr) in f.code.iter().enumerate() {
            let pcu = pc as u32;
            match instr {
                Instr::MakeFunc { func, targs, .. } => {
                    let callee = module.functions.get(func.0 as usize).ok_or(
                        VerifyError::FuncIndexOutOfRange {
                            func: fi32,
                            pc: pcu,
                        },
                    )?;
                    // A plain function value names a plain function only; a closure body never becomes one.
                    if callee.kind != FunctionKind::Plain {
                        return Err(VerifyError::MakeFuncOnClosureBody {
                            func: fi32,
                            pc: pcu,
                        });
                    }
                    if targs.len() != callee.generic_params.len() {
                        return Err(VerifyError::TypeArityMismatch {
                            what: "make-func type-argument count != callee type-parameter count",
                        });
                    }
                    for t in targs {
                        validate_te(t, scope, defs, budget)?;
                    }
                    f_fvals.push(pc);
                }
                Instr::MakeClosure {
                    func, targs, caps, ..
                }
                | Instr::CleanupPushClosure { func, targs, caps } => {
                    let callee = module.functions.get(func.0 as usize).ok_or(
                        VerifyError::FuncIndexOutOfRange {
                            func: fi32,
                            pc: pcu,
                        },
                    )?;
                    if callee.kind != FunctionKind::ClosureBody {
                        return Err(VerifyError::MakeClosureOnPlain {
                            func: fi32,
                            pc: pcu,
                        });
                    }
                    if targs.len() != callee.generic_params.len() {
                        return Err(VerifyError::TypeArityMismatch {
                            what: "make-closure type-argument count != callee type-parameter count",
                        });
                    }
                    if caps.len() != callee.captures.len() {
                        return Err(VerifyError::ClosureContract {
                            func: fi32,
                            pc: pcu,
                            what: "capture operand count != closure body capture-slot count",
                        });
                    }
                    // A cleanup closure takes no arguments (its return type is checked by the cleanup-shape analysis).
                    if matches!(instr, Instr::CleanupPushClosure { .. })
                        && !callee.params_ty.is_empty()
                    {
                        return Err(VerifyError::CleanupEntryType {
                            func: fi32,
                            pc: pcu,
                            what: "a cleanup closure body must take no parameters",
                        });
                    }
                    for t in targs {
                        validate_te(t, scope, defs, budget)?;
                    }
                    f_fvals.push(pc);
                }
                // Valid only inside a closure body, naming one of its capture slots.
                Instr::GetCapture { idx, .. }
                    if f.kind != FunctionKind::ClosureBody
                        || (*idx as usize) >= f.captures.len() =>
                {
                    return Err(VerifyError::GetCaptureInvalid {
                        func: fi32,
                        pc: pcu,
                    });
                }
                // Format v9: an upvalue access is valid only inside a closure body, naming one of its **cell** slots.
                Instr::GetUpval { idx, .. } | Instr::SetUpval { idx, .. } => {
                    if f.kind != FunctionKind::ClosureBody || (*idx as usize) >= f.captures.len() {
                        return Err(VerifyError::GetCaptureInvalid {
                            func: fi32,
                            pc: pcu,
                        });
                    }
                    if f.captures[*idx as usize].kind != crate::CaptureKind::Cell {
                        return Err(VerifyError::CellMisuse {
                            func: fi32,
                            pc: pcu,
                        });
                    }
                }
                Instr::Call { func, targs, .. } => {
                    let callee = module.functions.get(func.0 as usize).ok_or(
                        VerifyError::FuncIndexOutOfRange {
                            func: fi32,
                            pc: pcu,
                        },
                    )?;
                    // A closure body runs only through a closure instance: never as a direct-call target.
                    if callee.kind != FunctionKind::Plain {
                        return Err(VerifyError::DirectCallToClosureBody {
                            func: fi32,
                            pc: pcu,
                        });
                    }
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
                // A cell's element type: a closed-table entry, or an entry of this function's table — in a non-generic
                // function too (its table is closed). Referenced entries are substituted and interned for every
                // executable instance of the function.
                Instr::CellNew { ty, .. } | Instr::UpvalOpen { ty, .. } => match *ty {
                    TypeRef::Instance(i) => {
                        if (i as usize) >= n_serialized {
                            return Err(VerifyError::CompositeContract {
                                func: fi32,
                                pc: pcu,
                                what: "cell element type index out of range",
                            });
                        }
                    }
                    TypeRef::Open(e) => {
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
                Instr::NewRecord { ty, .. } | Instr::NewEnum { ty, .. } => match *ty {
                    TypeRef::Instance(i) => {
                        let seen = inst_seen.get_mut(i as usize).ok_or(
                            VerifyError::CompositeContract {
                                func: fi32,
                                pc: pcu,
                                what: "construction instance index out of range",
                            },
                        )?;
                        // A construction names an instance, never a function type.
                        if !matches!(
                            module.closed.get(i as usize),
                            Some(ClosedEntry::Instance(_))
                        ) {
                            return Err(VerifyError::CompositeContract {
                                func: fi32,
                                pc: pcu,
                                what: "construction type is not an instance",
                            });
                        }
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
                // Format v8: a collection construction names a closed list/map/set entry, an upgrade a closed instance
                // (its `Option` is checked with the operand types), or an entry of this function's table (as for a
                // cell, also in a non-generic function, whose table is closed).
                // A typed native call's declared return: any closed instance or collection entry, or a table entry.
                Instr::CallNativeT { ret, .. } => match *ret {
                    TypeRef::Instance(i) => {
                        if !matches!(
                            module.closed.get(i as usize),
                            Some(ClosedEntry::Instance(_) | ClosedEntry::Coll(_))
                        ) {
                            return Err(VerifyError::CompositeContract {
                                func: fi32,
                                pc: pcu,
                                what: "typed native return names a type of the wrong kind or out of range",
                            });
                        }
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
                Instr::CollNew { ty, .. } | Instr::Upgrade { ty, .. } => match *ty {
                    TypeRef::Instance(i) => {
                        let ok = match (instr, module.closed.get(i as usize)) {
                            (Instr::CollNew { .. }, Some(ClosedEntry::Coll(c))) => {
                                c.ctor.is_collection()
                            }
                            (Instr::Upgrade { .. }, Some(ClosedEntry::Instance(_))) => true,
                            _ => false,
                        };
                        if !ok {
                            return Err(VerifyError::CompositeContract {
                                func: fi32,
                                pc: pcu,
                                what: "collection construction or upgrade type of the wrong kind or out of range",
                            });
                        }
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
        fvals.push(f_fvals);
        load_self.push(body_uses_load_self(f, budget));
    }
    Ok(Prepass {
        opens,
        gcalls,
        fvals,
        load_self,
        inst_roots,
    })
}

/// Whether `f`'s body contains `LoadSelf`: one linear scan of the body (bounded by the total-instruction limit
/// checked before verification), counted in [`Budget::body_scans`]. Called once per function, by the pre-pass.
pub(crate) fn body_uses_load_self(f: &FunctionChunk, budget: &mut Budget) -> bool {
    budget.body_scans = budget.body_scans.saturating_add(1);
    f.code.iter().any(|i| matches!(i, Instr::LoadSelf { .. }))
}

// ---- Definition graph -----------------------------------------------------------------------------

/// Every composite base a definition references through its slots, **including bases nested inside
/// application arguments** (`Box<Node>` references both `Box` and `Node`). Slot depth is bounded by the
/// pre-pass; collected with an explicit stack.
fn def_refs(def: &TypeDef) -> Vec<usize> {
    let mut out = Vec::new();
    let mut stack: Vec<&TypeExpr> = slots(def).collect();
    while let Some(t) = stack.pop() {
        match t {
            TypeExpr::App { base, args } => {
                out.push(*base as usize);
                stack.extend(args.iter());
            }
            // A base named inside a function type's parameters or return is a reference too: the
            // definition graph stays acyclic through function types (conservative; no recursion through
            // a function type is accepted).
            TypeExpr::Func { params, ret } => {
                stack.extend(params.iter());
                stack.push(ret);
            }
            // A base named inside a collection's arguments is a reference too (`List<Node>` in `Node`): recursion
            // through a collection is rejected in A5.
            TypeExpr::Coll { args, .. } => stack.extend(args.iter()),
            TypeExpr::Prim(_) | TypeExpr::Param(_) => {}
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
                TypeExpr::Func { params, ret } => {
                    for a in params.iter().chain(std::iter::once(&**ret)) {
                        stack.push((a, d + 1));
                    }
                }
                // A collection nests its arguments one level deeper, like an application.
                TypeExpr::Coll { args: inner, .. } => {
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
        match t {
            TypeExpr::App { base, args } => {
                let to = *def_off
                    .get(*base as usize)
                    .ok_or(VerifyError::TypeArityMismatch {
                        what: "type application base out of range",
                    })?;
                app_site_edges(args, from, n_from, to, edges, budget)?;
                stack.extend(args.iter());
            }
            TypeExpr::Func { params, ret } => {
                stack.extend(params.iter());
                stack.push(ret);
            }
            TypeExpr::Coll { args, .. } => stack.extend(args.iter()),
            TypeExpr::Prim(_) | TypeExpr::Param(_) => {}
        }
    }
    Ok(())
}

/// The **growth check**: rejects a module whose parameter-level dependency graph `G_p` has a
/// reachable strictly-positive-weight cycle (an unbounded instantiation closure), over every application
/// site — definition slots, signatures, open tables, capture-slot types, and the type arguments of every `Call`,
/// `MakeFunc` and `MakeClosure` (and the applications nested in them). Detection: Bellman–Ford on negated weights from a virtual source (distances start at 0); a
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
            .chain(f.captures.iter().map(|c| &c.ty))
        {
            collect_type_apps(t, from, np, &def_off, &mut edges, budget)?;
        }
        // Every site that names a function under type arguments: a call, a function value and a closure (whose body
        // is generic over the enclosing parameters it uses).
        for instr in &f.code {
            if let Instr::Call { func, targs, .. }
            | Instr::MakeFunc { func, targs, .. }
            | Instr::MakeClosure { func, targs, .. }
            | Instr::CleanupPushClosure { func, targs, .. } = instr
            {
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

/// A closed canonical type: a primitive, a frozen instance id, or a frozen function-type id.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Canon {
    Prim(PrimTy),
    Inst(u32),
    Func(u32),
    /// A collection or weak type (format v8).
    Coll(u32),
}

impl Canon {
    fn to_arg(self) -> ClosedArg {
        match self {
            Canon::Prim(p) => ClosedArg::Prim(p),
            Canon::Inst(id) | Canon::Func(id) | Canon::Coll(id) => ClosedArg::Ref(id),
        }
    }
}

/// The frozen canonical universe: the serialized closed table (ids preserved) followed by the entries the
/// closure generated. `ids` is the canonical structural index; `depth[id]` is the `App`/`Func` nesting depth.
pub(crate) struct Frozen {
    pub(crate) entries: Vec<ClosedEntry>,
    pub(crate) ids: HashMap<ClosedEntry, u32>,
    pub(crate) depth: Vec<u32>,
    pub(crate) n_serialized: usize,
    /// Entries that apply a generic definition (instances with non-empty arguments) — the L3 count.
    pub(crate) n_generic: usize,
    /// `Sig(g, σ)` of every executable instance of a **generic** function whose identity execution can require (a
    /// `MakeFunc`/`MakeClosure` target, or a body using `LoadSelf`), keyed by the function and its canonical
    /// closed type arguments. Execution looks identities up here; it never creates one.
    pub(crate) inst_sigs: InstSigs,
}

/// `Sig(g, σ)` per generic executable instance: function index → canonical closed type arguments → frozen id.
pub(crate) type InstSigs = HashMap<u32, HashMap<Vec<ClosedArg>, u32>>;

/// Record `Sig(g, σ)` for a generic executable instance (a non-generic one uses its single `Sig(g, ∅)`). Charges L7
/// `1 + n` for hashing the key before it is inserted. Each entry belongs to an instance counted by L6, so the table
/// is bounded by L6 entries of at most L1 arguments each.
fn record_sig(
    sigs: &mut InstSigs,
    g: u32,
    targs: &[Canon],
    sig: u32,
    budget: &mut Budget,
) -> Result<(), VerifyError> {
    if targs.is_empty() {
        return Ok(());
    }
    budget.l7(1 + targs.len() as u64)?;
    let key: Vec<ClosedArg> = targs.iter().map(|c| c.to_arg()).collect();
    sigs.entry(g).or_default().insert(key, sig);
    Ok(())
}

/// L10 exact wire bytes of a closed entry (decode rule): instance `7 + Σ args`, function type
/// `3 + Σ params + ret`, with 1 per primitive argument and 5 per reference.
pub(crate) fn entry_wire(e: &ClosedEntry) -> u64 {
    let header = match e {
        ClosedEntry::Instance(_) => 7,
        ClosedEntry::Func(_) => 3,
        ClosedEntry::Coll(_) => 2,
    };
    header
        + e.args()
            .map(|a| match a {
                ClosedArg::Prim(_) => 1,
                ClosedArg::Ref(_) => 5,
            })
            .sum::<u64>()
}

/// L5 nodes of a closed entry: `1 + p`, with `p` the primitive arguments (a reference names an entry that was
/// already charged).
pub(crate) fn entry_nodes(e: &ClosedEntry) -> u64 {
    1 + e.args().filter(|a| matches!(a, ClosedArg::Prim(_))).count() as u64
}

/// L5 nodes charged for a **serialized** (or directly constructed) closed entry: a function type's
/// [`entry_nodes`]; an instance charges none (the v4 rule — it is bounded by L3 and L10). The decoder charges the
/// same amount.
pub(crate) fn serialized_entry_nodes(e: &ClosedEntry) -> u64 {
    match e {
        ClosedEntry::Instance(_) => 0,
        ClosedEntry::Func(_) | ClosedEntry::Coll(_) => entry_nodes(e),
    }
}

impl Frozen {
    /// The canonical form of a closed argument (the kind of a referenced entry is read from the table).
    pub(crate) fn canon_of(&self, a: &ClosedArg) -> Result<Canon, VerifyError> {
        match a {
            ClosedArg::Prim(p) => Ok(Canon::Prim(*p)),
            ClosedArg::Ref(j) => match self.entries.get(*j as usize) {
                Some(ClosedEntry::Instance(_)) => Ok(Canon::Inst(*j)),
                Some(ClosedEntry::Func(_)) => Ok(Canon::Func(*j)),
                Some(ClosedEntry::Coll(_)) => Ok(Canon::Coll(*j)),
                None => Err(VerifyError::InstanceMalformed {
                    what: "closed-type reference is not acyclic / topologically ordered",
                }),
            },
        }
    }

    fn arg_depth(&self, e: &ClosedEntry) -> Result<u32, VerifyError> {
        let mut d = 0u32;
        for a in e.args() {
            if let ClosedArg::Ref(j) = a {
                let dj = *self
                    .depth
                    .get(*j as usize)
                    .ok_or(VerifyError::InstanceMalformed {
                        what: "closed-type reference is not acyclic / topologically ordered",
                    })?;
                d = d.max(dj);
            }
        }
        Ok(d)
    }

    /// Insert a new canonical entry after checking L4 (depth), L3 (count of applications of generic
    /// definitions), L5 and L10 (exact wire bytes), all before the insertion. Every instance reaching here has its
    /// arity checked against its base, so non-empty arguments identify an application of a generic definition; the
    /// trivial `App(d, [])` of a non-generic definition and every function type do not consume L3.
    ///
    /// L5 (`1 + p`): every function type and every **generated** instance. A **serialized** (or directly
    /// constructed) instance charges no L5 node — the v4 rule — and stays bounded by L3 and L10.
    fn insert(
        &mut self,
        entry: ClosedEntry,
        serialized: bool,
        budget: &mut Budget,
    ) -> Result<u32, VerifyError> {
        let limits = budget.limits();
        // L15 at the single insertion point: a serialized, directly constructed or generated function type
        // (e.g. the signature identity of a function with many parameters) never exceeds the limit.
        if let ClosedEntry::Func(f) = &entry {
            if f.params.len() > limits.max_function_type_params as usize {
                return Err(VerifyError::TooManyFunctionTypeParams);
            }
        }
        let depth = self.arg_depth(&entry)?.saturating_add(1);
        if depth > limits.max_instantiation_depth {
            return Err(VerifyError::InstantiationTooDeep);
        }
        let applies_generic = matches!(&entry, ClosedEntry::Instance(i) if !i.args.is_empty());
        if applies_generic
            && self.n_generic as u64 + 1 > u64::from(limits.max_distinct_instantiations)
        {
            return Err(VerifyError::InstantiationBudget);
        }
        budget.l5(if serialized {
            serialized_entry_nodes(&entry)
        } else {
            entry_nodes(&entry)
        })?;
        budget.l10(entry_wire(&entry))?;
        // Closed ids are u32; trivial and function-type entries are not bounded by L3, so the conversion is
        // checked.
        let id = u32::try_from(self.entries.len()).map_err(|_| VerifyError::InstantiationBudget)?;
        self.ids.insert(entry.clone(), id);
        self.entries.push(entry);
        self.depth.push(depth);
        if applies_generic {
            self.n_generic += 1;
        }
        Ok(id)
    }

    /// Seed from the serialized table, re-validating it independently (instance base range and arity,
    /// function-type parameter count within L15, references strictly earlier, no duplicate), preserving ids.
    /// Every entry is charged exactly as the decoder charges it, before it is accepted.
    fn seed(module: &BytecodeModule, budget: &mut Budget) -> Result<Self, VerifyError> {
        // Every entry charges at least `MIN_CLOSED_ENTRY_META` L10 bytes, so a table longer than the remaining L10
        // budget allows is rejected before any per-entry storage is reserved (the decoder's pre-bound, applied to a
        // directly constructed module).
        let remaining = budget
            .limits()
            .max_generic_metadata_bytes
            .saturating_sub(budget.l10);
        if module.closed.len() as u64 > remaining / crate::encode::MIN_CLOSED_ENTRY_META {
            return Err(VerifyError::MetadataBudget);
        }
        let mut fz = Frozen {
            entries: Vec::with_capacity(module.closed.len()),
            ids: HashMap::with_capacity(module.closed.len()),
            depth: Vec::with_capacity(module.closed.len()),
            n_serialized: module.closed.len(),
            n_generic: 0,
            inst_sigs: HashMap::new(),
        };
        let max_fparams = budget.limits().max_function_type_params as usize;
        for (i, e) in module.closed.iter().enumerate() {
            match e {
                ClosedEntry::Instance(inst) => {
                    let def = module.type_defs.get(inst.base as usize).ok_or(
                        VerifyError::InstanceMalformed {
                            what: "instance base out of range",
                        },
                    )?;
                    if inst.args.len() != def.n_params() {
                        return Err(VerifyError::InstanceMalformed {
                            what:
                                "instance argument count does not match the base's parameter count",
                        });
                    }
                }
                ClosedEntry::Func(f) => {
                    if f.params.len() > max_fparams {
                        return Err(VerifyError::TooManyFunctionTypeParams);
                    }
                }
                // A collection (format v8): fixed arity; a weak type names an earlier list, map or set entry.
                ClosedEntry::Coll(c) => {
                    if c.args.len() != c.ctor.arity() {
                        return Err(VerifyError::InstanceMalformed {
                            what: "collection type argument count != constructor arity",
                        });
                    }
                    if c.ctor == CollCtor::Weak {
                        let ok = match c.args.first() {
                            Some(ClosedArg::Ref(j)) if (*j as usize) < i => matches!(
                                module.closed.get(*j as usize),
                                Some(ClosedEntry::Coll(t)) if t.ctor.is_collection()
                            ),
                            _ => false,
                        };
                        if !ok {
                            return Err(VerifyError::BoundNotSatisfied {
                                what: "a weak type does not name a list, map or set type",
                            });
                        }
                    }
                }
            }
            let is_inst = matches!(e, ClosedEntry::Instance(_));
            for a in e.args() {
                if let ClosedArg::Ref(j) = a {
                    if *j as usize >= i {
                        return Err(VerifyError::InstanceMalformed {
                            what: if is_inst {
                                "instance reference is not acyclic / topologically ordered"
                            } else {
                                "function-type reference is not acyclic / topologically ordered"
                            },
                        });
                    }
                }
            }
            if fz.ids.contains_key(e) {
                return Err(VerifyError::InstanceMalformed {
                    what: if is_inst {
                        "duplicate canonical instance in the serialized table"
                    } else {
                        "duplicate canonical function type in the serialized table"
                    },
                });
            }
            fz.insert(e.clone(), true, budget)?;
        }
        Ok(fz)
    }

    /// Canonicalize (intern) a generated closed entry. The interning attempt first charges L7 `1 + n` (hashing
    /// and comparison over its `n` arguments) before hashing; a hit returns the existing id and charges
    /// nothing more; a miss charges the exact L5 and L10 amounts before insertion.
    pub(crate) fn intern(
        &mut self,
        entry: ClosedEntry,
        budget: &mut Budget,
    ) -> Result<u32, VerifyError> {
        budget.l7(1 + entry.args().count() as u64)?;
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
                ClosedEntry::Instance(InstanceEntry {
                    base: *base,
                    args: cargs,
                }),
                budget,
            )?;
            Ok(Canon::Inst(id))
        }
        TypeExpr::Func { params, ret } => {
            let mut cparams = Vec::with_capacity(params.len());
            for a in params {
                cparams.push(subst_canon(fz, a, tenv, budget)?.to_arg());
            }
            let cret = subst_canon(fz, ret, tenv, budget)?.to_arg();
            let id = fz.intern(
                ClosedEntry::Func(FuncTypeEntry {
                    params: cparams,
                    ret: cret,
                }),
                budget,
            )?;
            Ok(Canon::Func(id))
        }
        TypeExpr::Coll { ctor, args } => {
            let mut cargs = Vec::with_capacity(args.len());
            for a in args {
                cargs.push(subst_canon(fz, a, tenv, budget)?.to_arg());
            }
            let id = fz.intern(
                ClosedEntry::Coll(CollEntry {
                    ctor: *ctor,
                    args: cargs,
                }),
                budget,
            )?;
            Ok(Canon::Coll(id))
        }
    }
}

/// Intern the **signature identity** `Sig(f, τ)` of an executable instance: the closed function type of `f`'s
/// parameter and return types substituted under `τ`.
fn intern_sig(
    fz: &mut Frozen,
    f: &crate::FunctionChunk,
    tenv: &[Canon],
    budget: &mut Budget,
) -> Result<u32, VerifyError> {
    let mut cparams = Vec::with_capacity(f.params_ty.len());
    for t in &f.params_ty {
        cparams.push(subst_canon(fz, t, tenv, budget)?.to_arg());
    }
    let cret = subst_canon(fz, &f.ret_ty, tenv, budget)?.to_arg();
    fz.intern(
        ClosedEntry::Func(FuncTypeEntry {
            params: cparams,
            ret: cret,
        }),
        budget,
    )
}

/// Whether a type expression is closed (mentions no `Param`), without side effects. Charges L7 per node.
fn is_closed(te: &TypeExpr, budget: &mut Budget) -> Result<bool, VerifyError> {
    let mut stack: Vec<&TypeExpr> = vec![te];
    while let Some(t) = stack.pop() {
        budget.l7(1)?;
        match t {
            TypeExpr::Prim(_) => {}
            TypeExpr::Param(_) => return Ok(false),
            TypeExpr::App { args, .. } | TypeExpr::Coll { args, .. } => stack.extend(args.iter()),
            TypeExpr::Func { params, ret } => {
                stack.extend(params.iter());
                stack.push(ret);
            }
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
        // Every closed entry joins the closure: an instance's slots are substituted when it is processed; a
        // function type's components are already interned (they were canonicalized before it), so processing
        // it only schedules them.
        match c {
            Canon::Inst(id) | Canon::Func(id) | Canon::Coll(id) => self.push_inst(id),
            Canon::Prim(_) => {}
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
/// from the roots — R1 serialized entries, R2 closed slot types, R3 closed signature types, R4
/// `TypeRef::Instance` constructions, R5 closed generic calls; every non-generic function as an executable
/// instance; and every `MakeFunc`/`MakeClosure` site with closed type arguments, whose target becomes an executable
/// instance with its signature identity — visiting every substituted slot/signature/argument.
///
/// **Signature identities.** `Sig(g, σ)` is interned exactly where execution can require it: at every
/// `MakeFunc` of `(g, σ)` (the only way a plain function value, hence an indirect-call target, comes to
/// exist) and for every executable instance whose body contains `LoadSelf`. Interning it for an instance
/// that no value can ever denote would add an identity no operation reads — and, for a signature whose
/// parameter or return type sits at the depth limit, a function type one level deeper than any type the
/// module names. Terminates because the growth check ran first; bounded by L3/L4/L5/L6/L7/L10.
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
            if matches!(s, TypeExpr::App { .. } | TypeExpr::Func { .. }) && is_closed(s, budget)? {
                let c = subst_canon(&mut fz, s, &[], budget)?; // R2
                cl.push_canon(c);
            }
        }
    }
    for f in &module.functions {
        for t in f.params_ty.iter().chain(std::iter::once(&f.ret_ty)) {
            if matches!(t, TypeExpr::App { .. } | TypeExpr::Func { .. }) && is_closed(t, budget)? {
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
        // Function-value roots: the closed `MakeFunc`/`MakeClosure` sites of **generic** functions (which may never be
        // instantiated, so the worklist alone would not reach them). A non-generic function is an executable instance
        // itself: its sites are processed once, when the worklist processes it, so each site is interned exactly once.
        for &pc in pre.fvals[fi].iter().filter(|_| f.is_generic()) {
            if let Some(
                Instr::MakeFunc {
                    func: g, targs: tg, ..
                }
                | Instr::MakeClosure {
                    func: g, targs: tg, ..
                }
                | Instr::CleanupPushClosure {
                    func: g, targs: tg, ..
                },
            ) = f.code.get(pc)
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
                    let target = module.functions.get(g.0 as usize).ok_or(
                        VerifyError::InstanceMalformed {
                            what: "function-instantiation index out of range",
                        },
                    )?;
                    let sig = intern_sig(&mut fz, target, &cargs, budget)?; // Sig(g, σ)
                    record_sig(&mut fz.inst_sigs, g.0, &cargs, sig, budget)?;
                    cl.push_inst(sig);
                    cl.push_func(module, g.0, cargs, budget)?; // the site's target
                }
            }
        }
        if f.generic_params.is_empty() {
            cl.push_func(module, fi as u32, Vec::new(), budget)?; // every non-generic function (entry points too)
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
                let mut tenv: Vec<Canon> = Vec::with_capacity(entry.args().count());
                for a in entry.args() {
                    tenv.push(fz.canon_of(a)?);
                }
                for a in &tenv {
                    cl.push_canon(*a); // nested concrete arguments join the closure
                }
                if let ClosedEntry::Instance(inst) = &entry {
                    let def = def_at(defs, inst.base)?;
                    for s in slots(def) {
                        let c = subst_canon(&mut fz, s, &tenv, budget)?;
                        cl.push_canon(c);
                    }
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
                // The parameter, return and capture-slot types of this executable instance (component types, never its
                // signature identity).
                for t in f
                    .params_ty
                    .iter()
                    .chain(std::iter::once(&f.ret_ty))
                    .chain(f.captures.iter().map(|c| &c.ty))
                {
                    let c = subst_canon(&mut fz, t, &targs, budget)?;
                    cl.push_canon(c);
                }
                // `LoadSelf` in this executable instance yields its plain function value, typed `Sig(f, τ)`. Whether
                // the body uses it was recorded once per function by the pre-pass (no per-instance rescan).
                if pre.load_self[fi as usize] {
                    let sig = intern_sig(&mut fz, f, &targs, budget)?; // the `LoadSelf` identity
                    record_sig(&mut fz.inst_sigs, fi, &targs, sig, budget)?;
                    cl.push_inst(sig);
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
                for &pc in &pre.fvals[fi as usize] {
                    if let Some(
                        Instr::MakeFunc {
                            func: g, targs: tg, ..
                        }
                        | Instr::MakeClosure {
                            func: g, targs: tg, ..
                        }
                        | Instr::CleanupPushClosure {
                            func: g, targs: tg, ..
                        },
                    ) = f.code.get(pc)
                    {
                        let mut cargs = Vec::with_capacity(tg.len());
                        for t in tg {
                            cargs.push(subst_canon(&mut fz, t, &targs, budget)?);
                        }
                        let target = module.functions.get(g.0 as usize).ok_or(
                            VerifyError::InstanceMalformed {
                                what: "function-instantiation index out of range",
                            },
                        )?;
                        let sig = intern_sig(&mut fz, target, &cargs, budget)?; // Sig(g, σ)
                        record_sig(&mut fz.inst_sigs, g.0, &cargs, sig, budget)?;
                        cl.push_inst(sig);
                        cl.push_func(module, g.0, cargs, budget)?; // the site's target, through the worklist
                    }
                }
            }
        }
    }
    Ok(fz)
}

/// The capabilities of every frozen closed entry, in id order (each entry's references point to smaller ids:
/// serialized ones by validation, generated ones because arguments are interned before their parent), with
/// the closed bound-entailment check for instances: every argument's capabilities contain its base
/// parameter's bounds. A function type provides [`FUNC_CAPS`].
pub(crate) fn instance_caps(
    fz: &Frozen,
    defs: &[TypeDef],
    caps: &mut CapsEval,
    budget: &mut Budget,
) -> Result<Vec<CapabilityBits>, VerifyError> {
    let mut out: Vec<CapabilityBits> = Vec::with_capacity(fz.entries.len());
    for e in &fz.entries {
        let inst = match e {
            ClosedEntry::Instance(inst) => inst,
            ClosedEntry::Func(_) => {
                budget.l9(1)?;
                out.push(FUNC_CAPS);
                continue;
            }
            // A collection: derived from its arguments, with the key admissibility checked here,
            // once per closed collection type.
            ClosedEntry::Coll(c) => {
                budget.l9(1 + c.args.len() as u64)?;
                let mut ks = Vec::with_capacity(c.args.len());
                for a in &c.args {
                    ks.push(match a {
                        ClosedArg::Prim(p) => prim_caps(*p, &caps.opaque),
                        ClosedArg::Ref(j) => {
                            *out.get(*j as usize).ok_or(VerifyError::InstanceMalformed {
                                what:
                                    "closed-type reference is not acyclic / topologically ordered",
                            })?
                        }
                    });
                }
                coll_admissible(c.ctor, &ks)?;
                out.push(coll_caps(c.ctor, &ks));
                continue;
            }
        };
        budget.l9(1 + inst.args.len() as u64)?;
        let bounds = def_at(defs, inst.base)?.params();
        if bounds.len() != inst.args.len() {
            return Err(VerifyError::InstanceMalformed {
                what: "frozen instance arity != base parameter count",
            });
        }
        let mut ks = Vec::with_capacity(inst.args.len());
        for (a, bound) in inst.args.iter().zip(bounds) {
            let c = match a {
                ClosedArg::Prim(p) => prim_caps(*p, &caps.opaque),
                ClosedArg::Ref(j) => {
                    *out.get(*j as usize).ok_or(VerifyError::InstanceMalformed {
                        what: "closed-type reference is not acyclic / topologically ordered",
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
        out.push(caps.app(defs, inst.base, ks, budget)?);
    }
    Ok(out)
}

// ---- Resolved universe ----------------------------------------------------------------------------

/// The frozen universe with each instance's resolved component types (concrete), capabilities and base
/// definition. Indexed by `TypeInstanceId`.
pub(crate) struct Universe {
    pub(crate) frozen: Frozen,
    /// Collection entries (format v8): the constructor and the resolved argument types (`None` otherwise).
    pub(crate) colls: Vec<Option<(CollCtor, Vec<ValTy>)>>,
    /// Instances: the base definition (`u32::MAX` for a function-type entry).
    pub(crate) base: Vec<u32>,
    /// Function-type entries: the resolved parameter and return types (`None` for an instance).
    pub(crate) funcs: Vec<Option<(Vec<ValTy>, ValTy)>>,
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
        PrimTy::Error => ValTy::Error,
        PrimTy::Handle(id) => ValTy::Handle(id),
        PrimTy::Opaque(id) => ValTy::Opaque(id),
    }
}

fn prim_of(v: ValTy) -> Option<PrimTy> {
    match v {
        ValTy::Unit => Some(PrimTy::Unit),
        ValTy::Bool => Some(PrimTy::Bool),
        ValTy::Int => Some(PrimTy::Int),
        ValTy::Float => Some(PrimTy::Float),
        ValTy::Str => Some(PrimTy::Str),
        ValTy::Error => Some(PrimTy::Error),
        ValTy::Handle(id) => Some(PrimTy::Handle(id)),
        ValTy::Opaque(id) => Some(PrimTy::Opaque(id)),
        ValTy::Composite(_)
        | ValTy::Func(_)
        | ValTy::Coll(_)
        | ValTy::CollKind(_)
        | ValTy::Cell => None,
    }
}

fn canon_val(c: Canon) -> ValTy {
    match c {
        Canon::Prim(p) => val_ty_of_prim(p),
        Canon::Inst(id) => ValTy::Composite(id),
        Canon::Func(id) => ValTy::Func(id),
        Canon::Coll(id) => ValTy::Coll(id),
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
            let key = ClosedEntry::Instance(InstanceEntry {
                base: *base,
                args: cargs,
            });
            fz.ids
                .get(&key)
                .map(|&id| Canon::Inst(id))
                .ok_or(VerifyError::InstanceMalformed {
                    what: "type not present in the frozen instance universe",
                })
        }
        TypeExpr::Func { params, ret } => {
            let mut cparams = Vec::with_capacity(params.len());
            for a in params {
                cparams.push(resolve_lookup(fz, a, tenv, budget)?.to_arg());
            }
            let cret = resolve_lookup(fz, ret, tenv, budget)?.to_arg();
            let key = ClosedEntry::Func(FuncTypeEntry {
                params: cparams,
                ret: cret,
            });
            fz.ids
                .get(&key)
                .map(|&id| Canon::Func(id))
                .ok_or(VerifyError::InstanceMalformed {
                    what: "function type not present in the frozen universe",
                })
        }
        TypeExpr::Coll { ctor, args } => {
            let mut cargs = Vec::with_capacity(args.len());
            for a in args {
                cargs.push(resolve_lookup(fz, a, tenv, budget)?.to_arg());
            }
            let key = ClosedEntry::Coll(CollEntry {
                ctor: *ctor,
                args: cargs,
            });
            fz.ids
                .get(&key)
                .map(|&id| Canon::Coll(id))
                .ok_or(VerifyError::InstanceMalformed {
                    what: "collection type not present in the frozen universe",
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
    let mut funcs = Vec::with_capacity(n);
    let mut fields = Vec::with_capacity(n);
    let mut variants = Vec::with_capacity(n);
    let mut colls = Vec::with_capacity(n);
    for e in &frozen.entries {
        if let ClosedEntry::Coll(c) = e {
            let mut ts = Vec::with_capacity(c.args.len());
            for a in &c.args {
                budget.l7(1)?;
                ts.push(canon_val(frozen.canon_of(a)?));
            }
            base.push(u32::MAX);
            funcs.push(None);
            fields.push(Vec::new());
            variants.push(Vec::new());
            colls.push(Some((c.ctor, ts)));
            continue;
        }
        colls.push(None);
        let inst = match e {
            ClosedEntry::Func(f) => {
                // A function type's components are earlier entries: resolve each by its kind.
                let mut ps = Vec::with_capacity(f.params.len());
                for a in &f.params {
                    budget.l7(1)?;
                    ps.push(canon_val(frozen.canon_of(a)?));
                }
                budget.l7(1)?;
                let r = canon_val(frozen.canon_of(&f.ret)?);
                base.push(u32::MAX);
                funcs.push(Some((ps, r)));
                fields.push(Vec::new());
                variants.push(Vec::new());
                continue;
            }
            ClosedEntry::Instance(inst) => inst,
            ClosedEntry::Coll(_) => unreachable!("handled above"),
        };
        let mut tenv: Vec<Canon> = Vec::with_capacity(inst.args.len());
        for a in &inst.args {
            tenv.push(frozen.canon_of(a)?);
        }
        base.push(inst.base);
        funcs.push(None);
        match def_at(defs, inst.base)? {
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
        colls,
        base,
        funcs,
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
/// function-scoped canonical arena (a generic application or a function type with at least one symbolic
/// component, or a closed one absent from the frozen universe). Never part of the public `ValTy`, never stored beyond the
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

/// One arena node, with canonical components: `base<args…>`, or a function type `fn(params…) -> ret`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum SymNode {
    App {
        base: u32,
        args: Vec<VTy>,
    },
    Func {
        params: Vec<VTy>,
        ret: VTy,
    },
    /// A collection or weak type with at least one symbolic argument (format v8).
    Coll {
        ctor: CollCtor,
        args: Vec<VTy>,
    },
}

impl SymNode {
    /// The node's components, in order (an application's arguments; a function type's parameters, then its return).
    fn components(&self) -> impl Iterator<Item = &VTy> {
        let (a, r): (&[VTy], Option<&VTy>) = match self {
            SymNode::App { args, .. } | SymNode::Coll { args, .. } => (args, None),
            SymNode::Func { params, ret } => (params, Some(ret)),
        };
        a.iter().chain(r)
    }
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
            TypeExpr::Func { params, ret } => {
                let mut cparams = Vec::with_capacity(params.len());
                for a in params {
                    cparams.push(self.canon(sc, a, env)?);
                }
                let cret = self.canon(sc, ret, env)?;
                self.mk_func(sc, cparams, cret)
            }
            TypeExpr::Coll { ctor, args } => {
                let mut cargs = Vec::with_capacity(args.len());
                for a in args {
                    cargs.push(self.canon(sc, a, env)?);
                }
                self.mk_coll(sc, *ctor, cargs)
            }
        }
    }

    /// The closed argument of a concrete component, or `None` for an abstract or arena one.
    fn concrete_arg(v: VTy) -> Result<Option<ClosedArg>, VerifyError> {
        match v {
            VTy::C(v) => Ok(Some(match (prim_of(v), v) {
                (Some(p), _) => ClosedArg::Prim(p),
                (None, ValTy::Composite(id) | ValTy::Func(id) | ValTy::Coll(id)) => {
                    ClosedArg::Ref(id)
                }
                (None, _) => {
                    return Err(VerifyError::InstanceMalformed {
                        what: "non-canonical closed argument",
                    })
                }
            })),
            VTy::Param(_) | VTy::Sym(_) => Ok(None),
        }
    }

    /// The canonical representation of `fn(params…) -> ret`: the frozen function type when every component is
    /// concrete and the type exists; otherwise an arena node (see [`Gen::mk_app`]: the same rule, so each structure
    /// has one representation in a scope).
    fn mk_func(&mut self, sc: &mut Scope, params: Vec<VTy>, ret: VTy) -> Result<VTy, VerifyError> {
        let mut closed = Vec::with_capacity(params.len());
        for p in &params {
            match Self::concrete_arg(*p)? {
                Some(a) => closed.push(a),
                None => break,
            }
        }
        if closed.len() == params.len() {
            if let Some(r) = Self::concrete_arg(ret)? {
                let key = ClosedEntry::Func(FuncTypeEntry {
                    params: closed,
                    ret: r,
                });
                if let Some(&id) = self.uni.frozen.ids.get(&key) {
                    return Ok(VTy::C(ValTy::Func(id)));
                }
            }
        }
        if !sc.generic {
            return Err(VerifyError::InstanceMalformed {
                what: "function type absent from the frozen universe",
            });
        }
        if params.len() > self.budget.limits().max_function_type_params as usize {
            return Err(VerifyError::TooManyFunctionTypeParams);
        }
        self.mk_sym(sc, SymNode::Func { params, ret }, 3)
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
                        (Some(p), _) => ClosedArg::Prim(p),
                        (None, ValTy::Composite(id) | ValTy::Func(id) | ValTy::Coll(id)) => {
                            ClosedArg::Ref(*id)
                        }
                        (None, _) => {
                            return Err(VerifyError::InstanceMalformed {
                                what: "non-canonical instance argument",
                            })
                        }
                    });
                }
            }
            let key = ClosedEntry::Instance(InstanceEntry { base, args: ia });
            if let Some(&id) = self.uni.frozen.ids.get(&key) {
                return Ok(VTy::C(ValTy::Composite(id)));
            }
        }
        if !sc.generic {
            return Err(VerifyError::InstanceMalformed {
                what: "closed type absent from the frozen instance universe",
            });
        }
        self.mk_sym(sc, SymNode::App { base, args }, 7)
    }

    /// The canonical representation of a collection type `ctor<args…>` (format v8): the frozen entry when every
    /// argument is concrete and it exists; otherwise an arena node (generic scopes only).
    fn mk_coll(
        &mut self,
        sc: &mut Scope,
        ctor: CollCtor,
        args: Vec<VTy>,
    ) -> Result<VTy, VerifyError> {
        let mut closed = Vec::with_capacity(args.len());
        for a in &args {
            match Self::concrete_arg(*a)? {
                Some(c) => closed.push(c),
                None => break,
            }
        }
        if closed.len() == args.len() {
            let key = ClosedEntry::Coll(CollEntry { ctor, args: closed });
            if let Some(&id) = self.uni.frozen.ids.get(&key) {
                return Ok(VTy::C(ValTy::Coll(id)));
            }
        }
        if !sc.generic {
            return Err(VerifyError::InstanceMalformed {
                what: "collection type absent from the frozen universe",
            });
        }
        self.mk_sym(sc, SymNode::Coll { ctor, args }, 1)
    }

    /// The canonical application `base<args…>` in this scope (frozen when it exists, else an arena node).
    pub(crate) fn mk_app_ty(
        &mut self,
        sc: &mut Scope,
        base: u32,
        args: Vec<VTy>,
    ) -> Result<VTy, VerifyError> {
        self.budget.l7(1 + args.len() as u64)?;
        self.mk_app(sc, base, args)
    }

    /// The constructor and argument types of a collection or weak type (concrete or arena node), or `None` for
    /// any other type.
    pub(crate) fn coll_parts(&self, sc: &Scope, t: VTy) -> Option<(CollCtor, Vec<VTy>)> {
        match t {
            VTy::C(ValTy::Coll(id)) => {
                let (c, ts) = self.uni.colls.get(id as usize)?.as_ref()?;
                Some((*c, ts.iter().map(|v| VTy::C(*v)).collect()))
            }
            VTy::Sym(s) => match sc.arena.nodes.get(s as usize)? {
                SymNode::Coll { ctor, args } => Some((*ctor, args.clone())),
                SymNode::App { .. } | SymNode::Func { .. } => None,
            },
            _ => None,
        }
    }

    /// The canonical collection type `ctor<args…>` in this scope (frozen when it exists, else an arena node).
    pub(crate) fn mk_coll_ty(
        &mut self,
        sc: &mut Scope,
        ctor: CollCtor,
        args: Vec<VTy>,
    ) -> Result<VTy, VerifyError> {
        self.budget.l7(1 + args.len() as u64)?;
        self.mk_coll(sc, ctor, args)
    }

    /// Intern an arena node (header `header` wire bytes): an existing structure returns its id; a new one checks L4
    /// (depth) and charges L5 (`1` + primitive or parameter components) and L10 (header + 1 per primitive, 3 per
    /// parameter, 5 per reference) before insertion.
    fn mk_sym(&mut self, sc: &mut Scope, node: SymNode, header: u64) -> Result<VTy, VerifyError> {
        if let Some(&s) = sc.arena.ids.get(&node) {
            return Ok(VTy::Sym(s));
        }
        let limits = self.budget.limits();
        let mut d = 0u32;
        let mut leaves = 0u64;
        let mut bytes = header;
        let mut open = false;
        for a in node.components() {
            match a {
                VTy::C(ValTy::Composite(id) | ValTy::Func(id)) => {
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
            // A closed composite or collection type: its derived capabilities, computed once per frozen entry.
            VTy::C(ValTy::Composite(id) | ValTy::Coll(id)) => self
                .uni
                .caps
                .get(id as usize)
                .copied()
                .ok_or(VerifyError::InstanceMalformed {
                    what: "instance id out of range",
                }),
            VTy::C(ValTy::Func(_)) => Ok(FUNC_CAPS),
            VTy::C(v) => Ok(prim_of(v)
                .map(|p| prim_caps(p, &self.caps.opaque))
                .unwrap_or_default()),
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
                // A function type provides its fixed capabilities whatever its components (§7.6).
                let (base, args) = match node {
                    SymNode::App { base, args } => (base, args),
                    SymNode::Func { .. } => {
                        sc.arena.caps[s as usize] = Some(FUNC_CAPS);
                        return Ok(FUNC_CAPS);
                    }
                    SymNode::Coll { ctor, args } => {
                        let mut ks = Vec::with_capacity(args.len());
                        for a in &args {
                            ks.push(self.caps_of(sc, *a)?);
                        }
                        let c = coll_caps(ctor, &ks);
                        sc.arena.caps[s as usize] = Some(c);
                        return Ok(c);
                    }
                };
                let mut ks = Vec::with_capacity(args.len());
                for a in &args {
                    ks.push(self.caps_of(sc, *a)?.0);
                }
                let c = self.caps.app(self.defs, base, ks, &mut self.budget)?;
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
            VTy::Sym(s) => match sc.arena.nodes.get(s as usize)? {
                SymNode::App { base, .. } => *base,
                SymNode::Func { .. } | SymNode::Coll { .. } => return None,
            },
            _ => return None,
        };
        self.defs.get(base as usize)
    }

    /// The canonical function type `fn(params…) -> ret` in this scope (frozen when it exists, else an arena node).
    pub(crate) fn mk_fn_ty(
        &mut self,
        sc: &mut Scope,
        params: Vec<VTy>,
        ret: VTy,
    ) -> Result<VTy, VerifyError> {
        self.budget.l7(1 + params.len() as u64)?;
        self.mk_func(sc, params, ret)
    }

    /// The parameter and return types of a function type (concrete or arena node), or `None` for any other type.
    pub(crate) fn func_parts(&self, sc: &Scope, t: VTy) -> Option<(Vec<VTy>, VTy)> {
        match t {
            VTy::C(ValTy::Func(id)) => {
                let (ps, r) = self.uni.funcs.get(id as usize)?.as_ref()?;
                Some((ps.iter().map(|v| VTy::C(*v)).collect(), VTy::C(*r)))
            }
            VTy::Sym(s) => match sc.arena.nodes.get(s as usize)? {
                SymNode::Func { params, ret } => Some((params.clone(), *ret)),
                SymNode::App { .. } | SymNode::Coll { .. } => None,
            },
            _ => None,
        }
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
                let (base, args) = match sc.arena.nodes.get(s as usize) {
                    Some(SymNode::App { base, args }) => (*base, args.clone()),
                    Some(SymNode::Func { .. } | SymNode::Coll { .. }) | None => return Ok(None),
                };
                let te = match (self.defs.get(base as usize), variant) {
                    (Some(TypeDef::Record { fields, .. }), u32::MAX) => {
                        fields.get(slot as usize).map(|(_, t)| t)
                    }
                    (Some(TypeDef::Enum { variants, .. }), v) if v != u32::MAX => variants
                        .get(v as usize)
                        .and_then(|vv| vv.payloads.get(slot as usize)),
                    _ => None,
                };
                let Some(te) = te else { return Ok(None) };
                let r = self.canon(sc, te, &args)?;
                sc.arena.proj.insert((s, variant, slot), r);
                Ok(Some(r))
            }
            _ => Ok(None),
        }
    }
}

#[cfg(test)]
mod tests;
