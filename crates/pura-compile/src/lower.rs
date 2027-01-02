//! Lowering of the resolved AST to the bytecode model, with register allocation (M0.3 step 4).
//!
//! This lowers expressions and **straight-line** statements (`let`/`var`/`const`, assignment,
//! expression statements, `return`) into [`pura_bytecode`] instructions, allocating **frame-relative
//! registers in the compiler** (register allocation is the compiler's job, not the semantic
//! model's). Constants are evaluated beforehand (step 3) and interned into the module's constant
//! pool here.
//!
//! **Control flow (`if`/`while`, and `&&`/`||` short-circuit) and function calls are step 5** and
//! are not lowered here: a function that uses them is reported as not-yet-lowered
//! ([`LowerResult::lowered_all`] becomes false) and is omitted from the module, without failing.
//!
//! Register allocation strategy **[EI]**: a naive frame-relative allocator. Registers
//! `[0, num_locals)` hold parameters and live local bindings; temporaries are allocated above them
//! and reset after each statement. Register *reuse* beyond this (e.g. liveness-based coloring) is a
//! future optimization **[OF]**. A `Move` copies a value and is **not** an ownership transfer.

use pura_diagnostics::presented;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;

use pura_ast::{
    member_display_name, BinOp, Block, ElseBranch, Expr, FuncDecl, Ident, MatchArm, MatchBody,
    Pattern, Program, Stmt, UnOp,
};
use pura_bytecode::{
    BytecodeModule, CapabilityBits, CaptureKind, CaptureSlot, ClosedArg, ClosedEntry, CmpOp,
    CodeOffset, CollCtor, Const, ConstPool, FloatBits, FuncIdx, FuncTypeEntry, FunctionChunk,
    FunctionKind, InstanceEntry, Instr, IntBitsOp, IterMode, KeyOp, NativeIdx, PrimTy, Reg,
    TypeExpr, TypeRef,
};
use pura_diagnostics::{Category, Diagnostic, Diagnostics, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_sema::identity::{Capability, CapabilitySet};
use pura_sema::{
    Callable, ClosedTypeRef, ClosureInfo, CollKind, CollOp, FieldTy, FuncTypeData, FuncValueRef,
    GenericBase, GenericFuncDef, OpenAppData, SemanticModel, SymbolId, Ty,
};
use pura_span::Span;

use crate::source_map::{FunctionSpans, SourceMap};
use crate::{cmp_op, codes, num_op, ConstValues};

/// The primitive leaf a primitive semantic type denotes.
/// The bytecode constructor of a prelude collection kind.
fn coll_ctor(k: CollKind) -> CollCtor {
    match k {
        CollKind::List => CollCtor::List,
        CollKind::Map => CollCtor::Map,
        CollKind::Set => CollCtor::Set,
        CollKind::Weak => CollCtor::Weak,
    }
}

/// The type expression of an application of `base` to `args`: a collection application is `Coll`, any other `App`.
fn app_expr(base: GenericBase, args: Vec<TypeExpr>, base_idx: u32) -> TypeExpr {
    match base {
        GenericBase::Coll(k) => TypeExpr::Coll {
            ctor: coll_ctor(k),
            args,
        },
        _ => TypeExpr::App {
            base: base_idx,
            args,
        },
    }
}

fn prim_of(ty: Ty) -> Option<PrimTy> {
    match ty {
        Ty::Unit => Some(PrimTy::Unit),
        Ty::Bool => Some(PrimTy::Bool),
        Ty::Int => Some(PrimTy::Int),
        Ty::Float => Some(PrimTy::Float),
        Ty::Str => Some(PrimTy::Str),
        Ty::ErrorValue => Some(PrimTy::Error),
        Ty::Handle(id) => Some(PrimTy::Handle(id)),
        Ty::Opaque(id) => Some(PrimTy::Opaque(id)),
        Ty::Record(_)
        | Ty::Enum(_)
        | Ty::Instance(_)
        | Ty::Param(_)
        | Ty::OpenApp(_)
        | Ty::Func(_)
        | Ty::OpenFunc(_)
        | Ty::Error => None,
    }
}

/// Whether a semantic type is closed (mentions no type parameter, open application or open function type).
fn is_closed(ty: Ty) -> bool {
    !ty.is_symbolic() && ty != Ty::Error
}

/// The body-scoped open tables of the generic function being lowered (its open applications and open function
/// types), which give `Ty::OpenApp(i)` and `Ty::OpenFunc(i)` their structure. Empty outside a generic function.
#[derive(Clone, Copy)]
struct Open<'a> {
    apps: &'a [OpenAppData],
    funcs: &'a [FuncTypeData],
}

impl Open<'_> {
    /// No open tables (a non-generic scope).
    const NONE: Open<'static> = Open {
        apps: &[],
        funcs: &[],
    };
}

/// The capability bounds of a semantic `CapabilitySet`, mapped capability by capability.
fn caps_of(set: CapabilitySet) -> CapabilityBits {
    [
        (Capability::Equatable, CapabilityBits::EQUATABLE),
        (Capability::Hashable, CapabilityBits::HASHABLE),
        (Capability::Comparable, CapabilityBits::COMPARABLE),
        (Capability::Printable, CapabilityBits::PRINTABLE),
    ]
    .iter()
    .filter(|(c, _)| set.contains(*c))
    .fold(CapabilityBits::empty(), |acc, (_, b)| acc.union(*b))
}

#[cfg(any(test, feature = "test-seams"))]
thread_local! {
    /// Test seam: whether the proven collection key operations lower to `CollKey` (default) or keep the generic
    /// `CallNativeT` (to compare both forms in one binary). Absent from distribution builds (always enabled there).
    static COLL_KEY_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Test seam (see `COLL_KEY_ENABLED`): test builds only; not part of any language or API contract.
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub fn set_coll_key_for_tests(on: bool) {
    COLL_KEY_ENABLED.with(|c| c.set(on));
}

/// Whether the proven collection key operations lower to `CollKey` (always outside test builds).
fn coll_key_enabled() -> bool {
    #[cfg(any(test, feature = "test-seams"))]
    {
        COLL_KEY_ENABLED.with(std::cell::Cell::get)
    }
    #[cfg(not(any(test, feature = "test-seams")))]
    {
        true
    }
}

#[cfg(any(test, feature = "test-seams"))]
thread_local! {
    /// Test seam (format 11): whether the proven map matches lower to `MapMatch` (default) or keep the generic
    /// `CallNativeT` + tag test (to compare both forms in one binary). Absent from distribution builds.
    static MAP_MATCH_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Test seam (see `MAP_MATCH_ENABLED`): test builds only; not part of any language or API contract.
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub fn set_map_match_for_tests(on: bool) {
    MAP_MATCH_ENABLED.with(|c| c.set(on));
}

#[cfg(any(test, feature = "test-seams"))]
thread_local! {
    /// Test seam (format 12): whether a `Map<Int, inline scalar>` index write lowers to `MapSetInt` (default) or
    /// keeps the generic `IndexSet` (to compare both forms in one binary). Absent from distribution builds.
    static MAP_SET_INT_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Test seam (see `MAP_SET_INT_ENABLED`): test builds only; not part of any language or API contract.
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub fn set_map_set_int_for_tests(on: bool) {
    MAP_SET_INT_ENABLED.with(|c| c.set(on));
}

/// Whether a `Map<Int, inline scalar>` index write lowers to `MapSetInt` (always outside test builds).
fn map_set_int_enabled() -> bool {
    #[cfg(any(test, feature = "test-seams"))]
    {
        MAP_SET_INT_ENABLED.with(std::cell::Cell::get)
    }
    #[cfg(not(any(test, feature = "test-seams")))]
    {
        true
    }
}

/// Whether the proven map matches lower to `MapMatch` (always outside test builds).
fn map_match_enabled() -> bool {
    #[cfg(any(test, feature = "test-seams"))]
    {
        MAP_MATCH_ENABLED.with(std::cell::Cell::get)
    }
    #[cfg(not(any(test, feature = "test-seams")))]
    {
        true
    }
}

/// The statically selected shape of a map match (format 11; see [`Lowerer::map_match_shape`]).
struct MapMatchShape<'e> {
    op: pura_bytecode::MapMatchOp,
    recv: &'e Expr,
    key: &'e Expr,
    some_arm: &'e MatchArm,
    none_arm: &'e MatchArm,
    binding: Option<&'e Ident>,
    val: PrimTy,
}

/// A lowered function: its chunk and the source span of each instruction.
/// A lowered function: its chunk, its spans and its scalar-result evidence (both in lockstep with `code`).
type LoweredFunction = (FunctionChunk, Vec<Span>, Vec<bool>);

/// The deterministic mapping from the semantic model's identities to bytecode identities. It only reads the
/// resolved model (no inference):
/// - **type definitions:** non-generic records `[0, R)`, non-generic enums `[R, R+E)`, generic records
///   `[R+E, R+E+GR)`, then generic enums — each table in declaration order;
/// - **closed type table:** one `App(d, [])` per non-generic definition `d` (id `d`), then every closed type
///   of the model (concrete generic instances and function types) in creation order, which is topological
///   (`closed_order[k]` ↔ id `R+E+k`);
/// - **functions:** non-generic functions in `FuncId` order, then generic functions in `GenericFuncId` order
///   (`GenericFuncId(g)` ↔ function index `F+g`), each lowered **once** as a shared body, then the closure
///   bodies in the order their literals are met.
struct TypeMap<'a> {
    model: &'a SemanticModel,
    records: u32,
    enums: u32,
    grecords: u32,
    /// Type-definition offset (after the generic records) of each generic enum, or `None` for a prelude enum the
    /// program does not use: such a definition is not emitted (A3 demand materialization), and since prelude enums
    /// follow every user definition, user indices are unaffected.
    genum_offsets: Vec<Option<u32>>,
    funcs: u32,
    /// Structural index of the model's concrete instances, for resolving a substituted payload type.
    instances: HashMap<(GenericBase, Vec<Ty>), u32>,
    /// Structural index of the model's closed function types, for resolving a substituted slot type.
    func_shapes: HashMap<(Vec<Ty>, Ty), u32>,
    /// Closed-table id of each concrete instance (`inst_ids[i]` for `Ty::Instance(i)`).
    inst_ids: Vec<u32>,
    /// Closed-table id of each function type (`func_ids[f]` for `Ty::Func(f)`).
    func_ids: Vec<u32>,
    /// Type-expression nodes still available to the module (the type-expression node budget, L5, in the
    /// decoder's unit: one per primitive, parameter, application or function-type node).
    remaining_nodes: Cell<u64>,
    /// Set once an expansion did not fit the node budget; the module is then rejected with one diagnostic.
    node_budget_exceeded: Cell<bool>,
    /// Instructions the whole module may still emit: the verifier's aggregate total-instruction limit, applied
    /// while the code is produced so that no function's code vector grows past what verification would accept.
    /// Every emission is charged here **before** the instruction is stored.
    remaining_instrs: Cell<u64>,
    /// The span of the first instruction that did not fit (set once); lowering then stops and the module is
    /// rejected with one diagnostic located there.
    instr_budget_exceeded: Cell<Option<Span>>,
    /// Substitution/traversal work (L7) still available to this layer (semantic analysis consumed the rest):
    /// every expanded-size estimation charges its distinct nodes and child references here, before each is
    /// examined.
    remaining_work: Cell<u64>,
    /// L7 consumed by the estimations of this lowering.
    work_used: Cell<u64>,
    /// Set once the L7 budget was exhausted; the module is then rejected with one diagnostic.
    work_exceeded: Cell<bool>,
    /// The function index of the first closure body: closure bodies follow every top-level function.
    closure_base: Cell<u32>,
    /// The lowered closure bodies, by index after `closure_base` (an index is reserved when the literal is met,
    /// before its body — and the bodies nested in it — are lowered; `None` until then, or if lowering failed).
    closure_chunks: RefCell<Vec<Option<LoweredFunction>>>,
    /// The index (after `closure_base`) of each closure literal or `defer` body already lowered, by its node: a loop
    /// nest lowered a second time reuses the bodies its first lowering produced instead of lowering them again.
    closure_slots: RefCell<HashMap<pura_ast::NodeId, usize>>,
}

/// The budget charges of lowering a piece of code: instructions, type-expression nodes and L7 work.
#[derive(Clone, Copy, Default)]
struct Charges {
    instrs: u64,
    nodes: u64,
    work: u64,
}

impl Charges {
    fn of(tm: &TypeMap<'_>) -> Self {
        Charges {
            instrs: tm.remaining_instrs.get(),
            nodes: tm.remaining_nodes.get(),
            work: tm.remaining_work.get(),
        }
    }

    /// What was charged between `self` (taken before) and `after`.
    fn spent_until(self, after: Charges) -> Charges {
        Charges {
            instrs: self.instrs.saturating_sub(after.instrs),
            nodes: self.nodes.saturating_sub(after.nodes),
            work: self.work.saturating_sub(after.work),
        }
    }

    fn plus(self, o: Charges) -> Charges {
        Charges {
            instrs: self.instrs.saturating_add(o.instrs),
            nodes: self.nodes.saturating_add(o.nodes),
            work: self.work.saturating_add(o.work),
        }
    }
}

impl<'a> TypeMap<'a> {
    fn new(
        model: &'a SemanticModel,
        max_type_expr_nodes: u64,
        l7_remaining: u64,
        max_instructions: u64,
    ) -> Self {
        let instances = model
            .instances()
            .iter()
            .enumerate()
            .map(|(i, d)| ((d.base, d.args.clone()), i as u32))
            .collect();
        let func_shapes = model
            .func_types()
            .iter()
            .enumerate()
            .map(|(i, d)| ((d.params.clone(), d.ret), i as u32))
            .collect();
        let nongeneric = (model.record_defs().len() + model.enum_defs().len()) as u32;
        let mut inst_ids = vec![u32::MAX; model.instances().len()];
        let mut func_ids = vec![u32::MAX; model.func_types().len()];
        for (k, c) in model.closed_order().iter().enumerate() {
            let id = nongeneric.saturating_add(k as u32);
            match *c {
                ClosedTypeRef::Instance(i) => {
                    if let Some(slot) = inst_ids.get_mut(i as usize) {
                        *slot = id;
                    }
                }
                ClosedTypeRef::Func(f) => {
                    if let Some(slot) = func_ids.get_mut(f as usize) {
                        *slot = id;
                    }
                }
            }
        }
        TypeMap {
            model,
            records: model.record_defs().len() as u32,
            enums: model.enum_defs().len() as u32,
            grecords: model.generic_records().len() as u32,
            genum_offsets: {
                let mut next = 0u32;
                (0..model.generic_enums().len() as u32)
                    .map(|g| {
                        model.generic_enum_emitted(g).then(|| {
                            next += 1;
                            next - 1
                        })
                    })
                    .collect()
            },
            funcs: model.functions().len() as u32,
            instances,
            func_shapes,
            inst_ids,
            func_ids,
            remaining_nodes: Cell::new(max_type_expr_nodes),
            node_budget_exceeded: Cell::new(false),
            remaining_instrs: Cell::new(max_instructions),
            instr_budget_exceeded: Cell::new(None),
            remaining_work: Cell::new(l7_remaining),
            work_used: Cell::new(0),
            work_exceeded: Cell::new(false),
            closure_base: Cell::new(0),
            closure_chunks: RefCell::new(Vec::new()),
            closure_slots: RefCell::new(HashMap::new()),
        }
    }

    /// Whether some type expression did not fit the node budget.
    fn node_budget_exceeded(&self) -> bool {
        self.node_budget_exceeded.get()
    }

    /// Charges one instruction against the module's instruction budget before it is stored; `false` (and the
    /// exceeded marker, at `span`) when it does not fit. Once exceeded, every later charge fails too.
    fn charge_instr(&self, span: Span) -> bool {
        if self.instr_budget_exceeded.get().is_some() {
            return false;
        }
        match self.remaining_instrs.get().checked_sub(1) {
            Some(r) => {
                self.remaining_instrs.set(r);
                true
            }
            None => {
                self.instr_budget_exceeded.set(Some(span));
                false
            }
        }
    }

    /// Whether the module's code did not fit the instruction budget (lowering stops at the first excess).
    fn instr_budget_exceeded(&self) -> bool {
        self.instr_budget_exceeded.get().is_some()
    }

    /// Whether the estimation work did not fit the substitution-work budget (L7).
    fn work_exceeded(&self) -> bool {
        self.work_exceeded.get()
    }

    /// Charges `nodes` against the node budget before the expansion is built; `false` (and the exceeded
    /// flag) when it does not fit.
    fn charge_nodes(&self, nodes: u64) -> bool {
        match self.remaining_nodes.get().checked_sub(nodes) {
            Some(r) => {
                self.remaining_nodes.set(r);
                true
            }
            None => {
                self.node_budget_exceeded.set(true);
                false
            }
        }
    }

    /// Charges one unit of estimation work (L7) before the node or child reference it accounts for is
    /// examined; `false` (and the exceeded flag) once the budget is exhausted.
    fn charge_work(&self) -> bool {
        match self.remaining_work.get().checked_sub(1) {
            Some(r) if !self.work_exceeded.get() => {
                self.remaining_work.set(r);
                self.work_used.set(self.work_used.get().saturating_add(1));
                true
            }
            _ => {
                self.work_exceeded.set(true);
                false
            }
        }
    }

    /// The child references of a type node in the model's shared DAG: an instance's arguments, a function
    /// type's parameters and return, an open application's arguments. Leaves have none.
    fn children(&self, ty: Ty, open_apps: Open<'_>) -> Vec<Ty> {
        match ty {
            Ty::Instance(i) => self
                .model
                .instances()
                .get(i as usize)
                .map_or_else(Vec::new, |d| d.args.clone()),
            Ty::Func(f) => self
                .model
                .func_types()
                .get(f as usize)
                .map_or_else(Vec::new, |d| {
                    let mut v = d.params.clone();
                    v.push(d.ret);
                    v
                }),
            Ty::OpenApp(j) => open_apps
                .apps
                .get(j as usize)
                .map_or_else(Vec::new, |d| d.args.clone()),
            Ty::OpenFunc(j) => open_apps.funcs.get(j as usize).map_or_else(Vec::new, |d| {
                let mut v = d.params.clone();
                v.push(d.ret);
                v
            }),
            _ => Vec::new(),
        }
    }

    /// Node count of `ty`'s expanded (tree) type expression, computed **without building it** by a memoized
    /// traversal of the shared DAG: `size(node) = 1 + Σ size(child)`. The work is `V + E` — one unit per
    /// distinct node visited and one per child reference examined (a repeated reference is a memo hit, still
    /// examined and counted) — charged to L7 before each examination. Arithmetic saturates at `u64::MAX`, which
    /// exceeds any budget, so an exhausted or overflowing estimation can only fail closed.
    fn expanded_size(&self, ty: Ty, open_apps: Open<'_>) -> u64 {
        let mut memo: HashMap<Ty, u64> = HashMap::new();
        if !self.charge_work() {
            return u64::MAX; // the root node
        }
        self.est(ty, open_apps, &mut memo)
    }

    /// The memoized estimation of one node whose visit was already charged. Recursion follows the DAG, whose
    /// depth semantic analysis bounded (L4).
    fn est(&self, ty: Ty, open_apps: Open<'_>, memo: &mut HashMap<Ty, u64>) -> u64 {
        let mut size = 1u64;
        for c in self.children(ty, open_apps) {
            if !self.charge_work() {
                return u64::MAX; // the child reference
            }
            let s = match memo.get(&c) {
                Some(&s) => s,
                None => {
                    if !self.charge_work() {
                        return u64::MAX; // a newly visited node
                    }
                    let s = self.est(c, open_apps, memo);
                    memo.insert(c, s);
                    s
                }
            };
            size = size.saturating_add(s);
        }
        size
    }

    /// Node count of a generic declaration's open field/signature type, without building it. A tree node
    /// charges its visit and each child reference (L7); a closed leaf is estimated over the shared DAG.
    fn field_size(&self, ft: &FieldTy) -> u64 {
        match ft {
            FieldTy::Param(_) => {
                if !self.charge_work() {
                    return u64::MAX;
                }
                1
            }
            FieldTy::Closed(t) => self.expanded_size(*t, Open::NONE),
            FieldTy::App(_, xs) => {
                if !self.charge_work() {
                    return u64::MAX;
                }
                let mut size = 1u64;
                for x in xs {
                    if !self.charge_work() {
                        return u64::MAX;
                    }
                    size = size.saturating_add(self.field_size(x));
                }
                size
            }
            FieldTy::Func(ps, r) => {
                if !self.charge_work() {
                    return u64::MAX;
                }
                let mut size = 1u64;
                for x in ps.iter().chain(std::iter::once(&**r)) {
                    if !self.charge_work() {
                        return u64::MAX;
                    }
                    size = size.saturating_add(self.field_size(x));
                }
                size
            }
        }
    }

    /// Number of non-generic type definitions (each has the canonical instance `App(d, [])` with id `d`).
    fn nongeneric_defs(&self) -> u32 {
        self.records + self.enums
    }

    /// The type-definition index of a generic base (a collection has no definition: its applications are built by
    /// [`coll_ctor`] as `TypeExpr::Coll`; the index past the table makes any misuse fail verification).
    fn base_idx(&self, b: GenericBase) -> u32 {
        match b {
            GenericBase::Coll(_) => u32::MAX,
            GenericBase::Record(g) => self.records + self.enums + g,
            // A definition that is not emitted is never the base of an emitted type (every such type marks its base
            // as emitted); an index past the table makes any violation fail verification instead of aliasing.
            GenericBase::Enum(g) => match self.genum_offsets.get(g as usize).copied().flatten() {
                Some(o) => self.records + self.enums + self.grecords + o,
                None => u32::MAX,
            },
        }
    }

    /// The canonical closed-table id of a closed composite type.
    fn composite_id(&self, ty: Ty) -> Option<u32> {
        match ty {
            Ty::Record(k) => Some(k),
            Ty::Enum(e) => Some(self.records + e),
            Ty::Instance(i) => self
                .inst_ids
                .get(i as usize)
                .copied()
                .filter(|&id| id != u32::MAX),
            _ => None,
        }
    }

    /// The bytecode type expression of a semantic type, in the scope of a function whose open-application
    /// table is `open_apps` (empty outside a generic function). `Param(k)` stays the function's k-th
    /// parameter; an open application expands to `App(base, args)`; a closed instance expands to its full
    /// closed application; a function type to `Func(params, ret)`. `None` for the poison type (never present
    /// in a valid model).
    ///
    /// Its expanded node count is charged against the module's node budget **before** it is built; `None` when
    /// it does not fit (see [`TypeMap::node_budget_exceeded`]).
    fn ty_expr(&self, ty: Ty, open_apps: Open<'_>) -> Option<TypeExpr> {
        let size = self.expanded_size(ty, open_apps);
        // An estimation stopped by the work budget is that budget's failure, not a node-budget one.
        if self.work_exceeded() || !self.charge_nodes(size) {
            return None;
        }
        self.build_ty_expr(ty, open_apps)
    }

    /// Builds the expansion charged by [`TypeMap::ty_expr`].
    fn build_ty_expr(&self, ty: Ty, open_apps: Open<'_>) -> Option<TypeExpr> {
        if let Some(p) = prim_of(ty) {
            return Some(TypeExpr::Prim(p));
        }
        match ty {
            Ty::Record(_) | Ty::Enum(_) => Some(TypeExpr::App {
                base: self.composite_id(ty)?,
                args: Vec::new(),
            }),
            Ty::Instance(i) => {
                let d = self.model.instances().get(i as usize)?;
                let mut args = Vec::with_capacity(d.args.len());
                for a in &d.args {
                    args.push(self.build_ty_expr(*a, open_apps)?);
                }
                Some(app_expr(d.base, args, self.base_idx(d.base)))
            }
            Ty::Func(f) => {
                let d = self.model.func_types().get(f as usize)?;
                let mut params = Vec::with_capacity(d.params.len());
                for a in &d.params {
                    params.push(self.build_ty_expr(*a, open_apps)?);
                }
                let ret = self.build_ty_expr(d.ret, open_apps)?;
                Some(TypeExpr::Func {
                    params,
                    ret: Box::new(ret),
                })
            }
            Ty::Param(k) => u16::try_from(k).ok().map(TypeExpr::Param),
            Ty::OpenApp(j) => {
                let d = open_apps.apps.get(j as usize)?;
                let mut args = Vec::with_capacity(d.args.len());
                for a in &d.args {
                    args.push(self.build_ty_expr(*a, open_apps)?);
                }
                Some(app_expr(d.base, args, self.base_idx(d.base)))
            }
            Ty::OpenFunc(j) => {
                let d = open_apps.funcs.get(j as usize)?;
                let mut params = Vec::with_capacity(d.params.len());
                for a in &d.params {
                    params.push(self.build_ty_expr(*a, open_apps)?);
                }
                let ret = self.build_ty_expr(d.ret, open_apps)?;
                Some(TypeExpr::Func {
                    params,
                    ret: Box::new(ret),
                })
            }
            _ => None,
        }
    }

    /// The bytecode type expression of a generic declaration's open field/signature type, charged against the
    /// node budget before it is built (as [`TypeMap::ty_expr`]).
    fn field_expr(&self, ft: &FieldTy) -> Option<TypeExpr> {
        let size = self.field_size(ft);
        if self.work_exceeded() || !self.charge_nodes(size) {
            return None;
        }
        self.build_field_expr(ft)
    }

    /// Builds the expansion charged by [`TypeMap::field_expr`].
    fn build_field_expr(&self, ft: &FieldTy) -> Option<TypeExpr> {
        match ft {
            FieldTy::Param(k) => u16::try_from(*k).ok().map(TypeExpr::Param),
            FieldTy::Closed(t) => self.build_ty_expr(*t, Open::NONE),
            FieldTy::App(b, xs) => {
                let mut args = Vec::with_capacity(xs.len());
                for x in xs {
                    args.push(self.build_field_expr(x)?);
                }
                Some(app_expr(*b, args, self.base_idx(*b)))
            }
            FieldTy::Func(ps, r) => {
                let mut params = Vec::with_capacity(ps.len());
                for x in ps {
                    params.push(self.build_field_expr(x)?);
                }
                Some(TypeExpr::Func {
                    params,
                    ret: Box::new(self.build_field_expr(r)?),
                })
            }
        }
    }

    /// The canonical closed argument of a closed type: a primitive, or a reference to its closed-table entry
    /// (an instance or a function type).
    fn inst_arg(&self, ty: Ty) -> Option<ClosedArg> {
        match prim_of(ty) {
            Some(p) => Some(ClosedArg::Prim(p)),
            None => match ty {
                Ty::Func(f) => self
                    .func_ids
                    .get(f as usize)
                    .copied()
                    .filter(|&id| id != u32::MAX)
                    .map(ClosedArg::Ref),
                _ => self.composite_id(ty).map(ClosedArg::Ref),
            },
        }
    }

    /// The model's concrete instance `base<args…>`, if interned.
    fn find_instance(&self, base: GenericBase, args: &[Ty]) -> Option<Ty> {
        self.instances
            .get(&(base, args.to_vec()))
            .map(|&i| Ty::Instance(i))
    }

    /// The model's closed function type `fn(params…) -> ret`, if interned.
    fn find_func_type(&self, params: Vec<Ty>, ret: Ty) -> Option<Ty> {
        self.func_shapes.get(&(params, ret)).map(|&f| Ty::Func(f))
    }
}

/// The result of lowering a program: the bytecode module, the in-memory **source map** (optional
/// diagnostic metadata — not part of the bytecode, not serialized), and any lowering diagnostics. A
/// valid M0 program lowers completely; a lowering failure is reported explicitly (never a silently
/// incomplete module), via `semantic:E0026`. The source map always has exactly one `FunctionSpans`
/// per lowered function, aligned with `module.functions`.
pub struct LowerResult {
    pub module: BytecodeModule,
    pub source_map: SourceMap,
    pub diagnostics: Diagnostics,
}

/// Lowers every function of a (valid, const-evaluated) program to the bytecode model, building an
/// in-memory source map keyed by the logical `source` name (what the front end called the file —
/// never a machine-absolute path).
#[must_use]
pub fn lower_module(
    program: &Program,
    model: &SemanticModel,
    consts: &ConstValues,
    source: &str,
) -> LowerResult {
    lower_module_with_budget(program, model, consts, source, DEFAULT_DIAGNOSTIC_BUDGET)
}

/// Lowers a module under an explicit compilation-wide diagnostic budget.
///
/// The pipeline threads the **remaining** shared budget into the lowering collector so its diagnostics
/// draw on the single compilation-wide budget together with the other stages. `lower_module` is the
/// default-budget form.
#[must_use]
pub fn lower_module_with_budget(
    program: &Program,
    model: &SemanticModel,
    consts: &ConstValues,
    source: &str,
    budget: usize,
) -> LowerResult {
    lower_module_with_limits(
        program,
        model,
        consts,
        source,
        budget,
        u64::from(pura_sema::generics::GenericsLimits::DEFAULT.max_type_expr_nodes),
    )
}

/// Type-expression nodes (L5) of a serialized closed-table entry, in the decoder's unit (a reference names an entry
/// already counted).
fn closed_entry_nodes(e: &ClosedEntry) -> u64 {
    match e {
        // A serialized instance charges no L5 node (the v4 rule; it is bounded by L3 and L10).
        ClosedEntry::Instance(_) => 0,
        // A function type charges `1 + p` (`p` = primitive parameters and return); a collection type (format v8) the
        // same with its arguments.
        ClosedEntry::Func(_) | ClosedEntry::Coll(_) => {
            1 + e.args().filter(|a| matches!(a, ClosedArg::Prim(_))).count() as u64
        }
    }
}

/// The resource budgets of one lowering: type-expression nodes (L5), substitution work left to lowering (L7)
/// and the module's total instructions.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LowerBudgets {
    pub(crate) max_type_expr_nodes: u64,
    pub(crate) l7: u64,
    pub(crate) max_instructions: u64,
}

/// The module's instruction budget at compile time: the verifier's default aggregate limit on the total
/// instructions of a module (`VerifyLimits::max_total_instructions`). A module whose code exceeds it is rejected by
/// verification anyway; charging it while the code is emitted rejects such a program before its code is
/// materialized, without changing which programs are accepted.
pub(crate) fn default_max_instructions() -> u64 {
    pura_bytecode::VerifyLimits::default().max_total_instructions
}

/// The substitution-work (L7) budget left to lowering: the analysis layer's limit minus what semantic
/// analysis consumed (one budget for the semantic layer, sema and lowering together).
fn l7_remaining(model: &SemanticModel) -> u64 {
    pura_sema::generics::GenericsLimits::DEFAULT
        .max_substitution_work
        .saturating_sub(model.substitution_work_used())
}

/// Lowers a module with an explicit type-expression node budget: the total number of type-expression nodes
/// the module serializes (L5, in the decoder's unit). Every type expression is charged before it is built,
/// so a program whose shared types would expand past the budget is rejected with one controlled diagnostic
/// instead of being materialized.
pub(crate) fn lower_module_with_limits(
    program: &Program,
    model: &SemanticModel,
    consts: &ConstValues,
    source: &str,
    budget: usize,
    max_type_expr_nodes: u64,
) -> LowerResult {
    lower_module_with_budgets(
        program,
        model,
        consts,
        source,
        budget,
        LowerBudgets {
            max_type_expr_nodes,
            l7: l7_remaining(model),
            max_instructions: default_max_instructions(),
        },
    )
    .0
}

/// Lowers a module with explicit type-expression node (L5) and substitution-work (L7) budgets, returning the
/// L7 units the expansion estimations consumed (for exact accounting evidence).
pub(crate) fn lower_module_with_budgets(
    program: &Program,
    model: &SemanticModel,
    consts: &ConstValues,
    source: &str,
    budget: usize,
    limits: LowerBudgets,
) -> (LowerResult, u64) {
    lower_units_with_budgets(
        &[crate::CompileUnit::entry(program)],
        model,
        consts,
        source,
        budget,
        limits,
    )
}

/// Lowers a whole program of one or more modules (A4) into one bytecode module (format v6): the modules in canonical
/// order (dependencies first, the entry module last), as semantic analysis received them.
#[must_use]
pub fn lower_program_with_budget(
    units: &[crate::CompileUnit<'_>],
    model: &SemanticModel,
    consts: &ConstValues,
    source: &str,
    budget: usize,
) -> LowerResult {
    lower_units_with_budgets(
        units,
        model,
        consts,
        source,
        budget,
        LowerBudgets {
            max_type_expr_nodes: u64::from(
                pura_sema::generics::GenericsLimits::DEFAULT.max_type_expr_nodes,
            ),
            l7: l7_remaining(model),
            max_instructions: default_max_instructions(),
        },
    )
    .0
}

pub(crate) fn lower_units_with_budgets(
    units: &[crate::CompileUnit<'_>],
    model: &SemanticModel,
    consts: &ConstValues,
    source: &str,
    budget: usize,
    limits: LowerBudgets,
) -> (LowerResult, u64) {
    let LowerBudgets {
        max_type_expr_nodes,
        l7,
        max_instructions,
    } = limits;
    let mut module = BytecodeModule::new();
    let mut source_map = SourceMap::new(source);
    let mut diagnostics = Diagnostics::with_budget(budget);
    let tm = TypeMap::new(model, max_type_expr_nodes, l7, max_instructions);
    let internal = |msg: String| {
        Diagnostic::error(
            Category::Semantic,
            codes::LOWERING_FAILED,
            msg,
            Span::new(0, 0),
        )
    };
    // Type-definition section (see `TypeMap` for the order): non-generic records, non-generic enums, then
    // the generic records and generic enums with their parameter bounds and open slot types.
    // A record's field privacy is carried per field (format v13); a field whose type is not representable is not
    // emitted (lowering then fails with a diagnostic), and its flag goes with it.
    for rd in model.record_defs() {
        let mut fields = Vec::with_capacity(rd.fields().len());
        let mut private = Vec::with_capacity(rd.fields().len());
        for (k, (fname, fty)) in rd.fields().iter().enumerate() {
            match tm.ty_expr(*fty, Open::NONE) {
                Some(te) => {
                    fields.push((fname.clone(), te));
                    private.push(rd.field_is_private(k));
                }
                None if tm.node_budget_exceeded() => {}
                None => diagnostics.push(internal(format!(
                    "internal: record `{}` field `{}` has no representable type",
                    presented(&rd.name),
                    presented(fname)
                ))),
            }
        }
        module.type_defs.push(pura_bytecode::TypeDef::Record {
            name: rd.name.clone(),
            params: Vec::new(),
            fields,
            visibility: pura_bytecode::FieldVisibility::from_private_flags(private),
        });
    }
    for ed in model.enum_defs() {
        let mut variants = Vec::with_capacity(ed.variants().len());
        for v in ed.variants() {
            let mut payloads = Vec::with_capacity(v.payloads.len());
            for pty in &v.payloads {
                match tm.ty_expr(*pty, Open::NONE) {
                    Some(te) => payloads.push(te),
                    None if tm.node_budget_exceeded() => {}
                    None => diagnostics.push(internal(format!(
                        "internal: enum `{}` variant `{}` has a payload with no representable type",
                        presented(&ed.name),
                        presented(&v.name)
                    ))),
                }
            }
            variants.push(pura_bytecode::EnumVariant {
                name: v.name.clone(),
                payloads,
            });
        }
        module.type_defs.push(pura_bytecode::TypeDef::Enum {
            name: ed.name.clone(),
            params: Vec::new(),
            variants,
            intrinsic: None,
        });
    }
    for gr in model.generic_records() {
        let mut fields = Vec::with_capacity(gr.fields().len());
        let mut private = Vec::with_capacity(gr.fields().len());
        for (k, (fname, ft)) in gr.fields().iter().enumerate() {
            match tm.field_expr(ft) {
                Some(te) => {
                    fields.push((fname.clone(), te));
                    private.push(gr.field_is_private(k));
                }
                None if tm.node_budget_exceeded() => {}
                None => diagnostics.push(internal(format!(
                    "internal: generic record `{}` field `{}` has no representable type",
                    presented(&gr.name),
                    presented(fname)
                ))),
            }
        }
        module.type_defs.push(pura_bytecode::TypeDef::Record {
            name: gr.name.clone(),
            params: gr.params.iter().map(|c| caps_of(*c)).collect(),
            fields,
            visibility: pura_bytecode::FieldVisibility::from_private_flags(private),
        });
    }
    for (g, ge) in model.generic_enums().iter().enumerate() {
        if !model.generic_enum_emitted(g as u32) {
            continue; // an unused prelude enum (A3 demand materialization)
        }
        let mut variants = Vec::with_capacity(ge.variants().len());
        for (vname, pts) in ge.variants() {
            let mut payloads = Vec::with_capacity(pts.len());
            for ft in pts {
                match tm.field_expr(ft) {
                    Some(te) => payloads.push(te),
                    None if tm.node_budget_exceeded() => {}
                    None => diagnostics.push(internal(format!(
                        "internal: generic enum `{}` variant `{}` has a payload with no representable type",
                        presented(&ge.name),
                        presented(vname)
                    ))),
                }
            }
            variants.push(pura_bytecode::EnumVariant {
                name: vname.clone(),
                payloads,
            });
        }
        // An intrinsic prelude enum is marked (v6), so natives returning `Option`/`Result` resolve against it.
        let intrinsic = match model.prelude_enum_name(g as u32) {
            Some("Option") => Some(pura_bytecode::Intrinsic::Option),
            Some("Result") => Some(pura_bytecode::Intrinsic::Result),
            _ => None,
        };
        module.type_defs.push(pura_bytecode::TypeDef::Enum {
            name: ge.name.clone(),
            params: ge.params.iter().map(|c| caps_of(*c)).collect(),
            variants,
            intrinsic,
        });
    }

    // Closed type table (format v5): the canonical `App(d, [])` of each non-generic definition (id `d`), then the
    // model's closed types — concrete generic instances and function types — in creation order (`closed_order[k]`
    // ↔ id `R+E+k`). The model creates a closed type only after its components, so every reference points to an
    // earlier id (topological order, checked here). Entries the verifier's closure adds are not emitted.
    for d in 0..tm.nongeneric_defs() {
        let e = ClosedEntry::Instance(InstanceEntry {
            base: d,
            args: Vec::new(),
        });
        if tm.charge_nodes(closed_entry_nodes(&e)) {
            module.closed.push(e);
        }
    }
    for (k, c) in model.closed_order().iter().enumerate() {
        let id = tm.nongeneric_defs() + k as u32;
        // Every component must already have an earlier closed id (or be a primitive).
        let arg = |t: Ty| -> Option<ClosedArg> {
            match tm.inst_arg(t)? {
                ClosedArg::Ref(r) if r >= id => None,
                a => Some(a),
            }
        };
        let entry = match *c {
            ClosedTypeRef::Instance(i) => model.instances().get(i as usize).and_then(|inst| {
                let args = inst
                    .args
                    .iter()
                    .map(|a| arg(*a))
                    .collect::<Option<Vec<_>>>()?;
                Some(match inst.base {
                    GenericBase::Coll(k) => ClosedEntry::Coll(pura_bytecode::CollEntry {
                        ctor: coll_ctor(k),
                        args,
                    }),
                    b => ClosedEntry::Instance(InstanceEntry {
                        base: tm.base_idx(b),
                        args,
                    }),
                })
            }),
            ClosedTypeRef::Func(f) => model.func_types().get(f as usize).and_then(|ft| {
                let params = ft
                    .params
                    .iter()
                    .map(|a| arg(*a))
                    .collect::<Option<Vec<_>>>()?;
                let ret = arg(ft.ret)?;
                Some(ClosedEntry::Func(FuncTypeEntry { params, ret }))
            }),
        };
        match entry {
            // Each closed entry consumes the decoder's L5 charge for it — `1 + p` for a function type, none for an
            // instance — charged before it is emitted.
            Some(e) => {
                if tm.charge_nodes(closed_entry_nodes(&e)) {
                    module.closed.push(e);
                }
            }
            None => diagnostics.push(internal(format!(
                "internal: closed type #{k} is not closed and topologically ordered"
            ))),
        }
    }

    // Functions: non-generic functions in `FuncId` order (source order), then each generic function once, as
    // a single shared body, in `GenericFuncId` order (declaration order).
    // Across modules, in canonical order: semantic analysis assigned function and generic-function identities in
    // exactly this order. Each generic declaration is paired with its program-wide name.
    // Both follow `Program::functions` (a type's members at the type's position), the order semantic analysis numbers
    // functions in; a member's program-wide name is `Type::member`.
    let generic_decls: Vec<(&FuncDecl, String)> = units
        .iter()
        .flat_map(|u| {
            u.program
                .functions()
                .filter(|(f, _)| !f.generic_params.is_empty())
                .map(move |(f, owner)| {
                    let name = match owner {
                        Some(o) => u.decl_name(&member_display_name(&o.name.name, &f.name.name)),
                        None => u.decl_name(&f.name.name),
                    };
                    (f, name)
                })
        })
        .collect();
    let nongeneric_decls = units.iter().flat_map(|u| {
        u.program
            .functions()
            .filter(|(f, _)| f.generic_params.is_empty())
            .map(|(f, _)| f)
    });
    let mut jobs: Vec<(&FuncDecl, Option<&GenericFuncDef>)> =
        nongeneric_decls.map(|f| (f, None)).collect();
    if generic_decls.len() != model.generic_funcs().len() {
        diagnostics.push(internal(
            "internal: generic function declarations do not match the resolved model".to_string(),
        ));
    } else {
        for ((f, expected), def) in generic_decls.into_iter().zip(model.generic_funcs()) {
            if def.name != expected {
                diagnostics.push(internal(format!(
                    "internal: generic function `{}` does not match the resolved model",
                    presented(&f.name.name)
                )));
                continue;
            }
            jobs.push((f, Some(def)));
        }
    }
    // Closure bodies are numbered after every top-level function.
    tm.closure_base
        .set(u32::try_from(jobs.len()).unwrap_or(u32::MAX));
    // The lowered functions, in index order, with their spans; the inlining pass runs over them before they are stored.
    let mut pending: Vec<LoweredFunction> = Vec::new();
    for (f, generic) in jobs {
        // The instruction budget is aggregate over the whole module: once it is exhausted, no further function
        // is lowered (its code could not be accepted either).
        if tm.instr_budget_exceeded() {
            break;
        }
        let (lowered, lw_had_errors) = {
            let mut lw = Lowerer::new(model, &tm, consts, &mut module.consts, generic);
            let c = lw.lower_function(f);
            let had_errors = lw.diags.has_errors();
            for d in lw.diags.items() {
                diagnostics.push(d.clone());
            }
            (c, had_errors)
        };
        if let Some(l) = lowered {
            pending.push(l);
        } else if !lw_had_errors
            && !tm.node_budget_exceeded()
            && !tm.work_exceeded()
            && !tm.instr_budget_exceeded()
        {
            // Explicit diagnosis: never leave a valid program with a silently incomplete module.
            diagnostics.push(Diagnostic::error(
                Category::Semantic,
                codes::LOWERING_FAILED,
                format!(
                    "internal: could not lower function `{}`",
                    presented(&f.name.name)
                ),
                f.name.span,
            ));
        }
    }
    // The closure bodies, in function-index order. A missing body (its lowering failed) leaves the module
    // incomplete: that is diagnosed, never silently accepted.
    for (k, c) in tm.closure_chunks.take().into_iter().enumerate() {
        match c {
            Some(l) => pending.push(l),
            None if !diagnostics.has_errors()
                && !tm.node_budget_exceeded()
                && !tm.work_exceeded()
                && !tm.instr_budget_exceeded() =>
            {
                diagnostics.push(internal(format!("internal: could not lower closure #{k}")));
            }
            None => {}
        }
    }
    // The pre-inlining origin of every rewritten function's instructions (diagnostics; see `SourceMap::origin`).
    let mut origins: Vec<Vec<(u32, u32)>> = Vec::new();
    // Evaluated inlining (see `inline.rs`): only over a complete, error-free module, within the instruction budget left.
    if !diagnostics.has_errors()
        && !tm.node_budget_exceeded()
        && !tm.work_exceeded()
        && !tm.instr_budget_exceeded()
    {
        crate::inline::inline_leaves(
            &mut pending,
            &mut module.consts,
            tm.remaining_instrs.get(),
            &mut origins,
        );
    }
    origins.resize(pending.len(), Vec::new());
    for ((chunk, spans, _), origin) in pending.into_iter().zip(origins) {
        module.functions.push(chunk);
        source_map.push_function(FunctionSpans::with_origins(spans, origin));
    }
    // Format v13: the module records the identity of every native and handle type it uses, as the catalog it was
    // analysed against defines them (after inlining: these are the calls the module actually makes).
    let registry = pura_bytecode::NativeRegistry::of_catalog(model.native_catalog());
    match pura_bytecode::Imports::required(&module, &registry) {
        Ok(imports) => module.imports = imports,
        Err(e) => diagnostics.push(internal(format!("internal: {e}"))),
    }
    if tm.node_budget_exceeded() {
        // One controlled diagnostic for the whole module: the generics limit family (L5).
        diagnostics.push(Diagnostic::error(
            Category::Semantic,
            pura_sema::codes::GENERICS_SEMA_PENDING,
            format!(
                "type expressions exceed the type-expression node budget ({max_type_expr_nodes} nodes): \
                 nested generic types expand to more nodes than the module can hold"
            ),
            Span::new(0, 0),
        ));
    }
    if let Some(at) = tm.instr_budget_exceeded.get() {
        // One controlled diagnostic for the whole module, located at the first instruction that did not fit: the
        // module's code would exceed the instruction limit that verification enforces, so it is rejected while it
        // is produced instead of being materialized first (the bytecode representation-limit family of `E0026`).
        diagnostics.push(Diagnostic::error(
            Category::Semantic,
            codes::LOWERING_FAILED,
            format!(
                "program too large: its bytecode would exceed the limit of {max_instructions} instructions"
            ),
            at,
        ));
    }
    if tm.work_exceeded() {
        // One controlled diagnostic: the type-expansion estimation exceeded the substitution-work budget (L7).
        diagnostics.push(Diagnostic::error(
            Category::Semantic,
            pura_sema::codes::GENERICS_SEMA_PENDING,
            "type-expansion estimation exceeds the substitution-work budget".to_string(),
            Span::new(0, 0),
        ));
    }
    let used = tm.work_used.get();
    (
        LowerResult {
            module,
            source_map,
            diagnostics,
        },
        used,
    )
}

/// The resolved target of a call: a non-generic function index, a generic function index with its
/// caller-scoped type arguments, or a native index.
enum CallTarget {
    Func(u32),
    Generic(u32, Vec<TypeExpr>),
    Native(u32),
}

struct Lowerer<'a> {
    model: &'a SemanticModel,
    tm: &'a TypeMap<'a>,
    /// The generic function being lowered (its bounds, open signature and open-application table), or
    /// `None` for a non-generic function.
    generic: Option<&'a GenericFuncDef>,
    /// This function's open-`TypeExpr` table (`TypeRef::Open` operands), built in first-use order.
    type_exprs: Vec<TypeExpr>,
    /// Open application id (in this function's table) → its index in `type_exprs`.
    open_slots: HashMap<u32, u32>,
    /// Cell element type → its index in `type_exprs`.
    cell_slots: HashMap<Ty, u32>,
    consts: &'a ConstValues,
    pool: &'a mut ConstPool,
    /// Register holding each parameter / `let` / `var` binding (consts are not registers).
    reg_of: HashMap<SymbolId, Reg>,
    /// Format v9 (open upvalues): the captured `var`s of an enclosing function that this closure body reads and writes
    /// through its capture slot (`GetUpval`/`SetUpval`), by slot index. They have no register in this body.
    upval_idx: HashMap<SymbolId, u16>,
    /// Format v9: whether the statement being lowered can read a captured `var` of this function **in place** (its
    /// register as the operand). Only when no call can run during the statement's evaluation (a closure called then
    /// could change the variable between the read and the use of the operand); otherwise a read is a copy into a
    /// temporary taken at the point of the read, as the cell read was.
    cells_direct: bool,
    /// Registers `[0, num_locals)` are reserved for parameters and live locals.
    num_locals: u32,
    /// Next temporary register (`>= num_locals`).
    temp_top: u32,
    /// High-water mark of registers used (the function's register-window size).
    max_reg: u32,
    code: Vec<Instr>,
    /// Source span attributed to each instruction, in lockstep with `code` (step 8). Kept parallel
    /// to `code` so every `code[i]` has a `spans[i]`; it feeds the source map, never the bytecode.
    spans: Vec<Span>,
    /// Per instruction, in lockstep with `code`: whether the instruction's destination is statically of a scalar type
    /// (`Int`, `Float`, `Bool`, `Unit`) by the analysis. Recorded only where lowering knows the result type; `false`
    /// means "unknown". Consumed only by the inlining pass (rule I6), never stored in the bytecode.
    scalar_dst: Vec<bool>,
    diags: Diagnostics,
    /// The code offset a forward jump was last patched to, when that offset was the end of the code at the time: the
    /// code emitted so far then falls through there even if its last instruction is a `Return`.
    end_label: Option<usize>,
    /// The last position taken as a jump target by [`Lowerer::here`] (a loop header, for a backward jump).
    label_at: std::cell::Cell<Option<usize>>,
    /// Scalar constants of the enclosing loops, each loaded once before its loop into a register reserved for it.
    hoisted: Vec<(Const, Reg)>,
    /// Whether loops may load their constants before them (false while a loop nest is lowered again without).
    hoist: bool,
    /// Whether a loop being lowered encloses this point (the outermost loop of a nest decides for the whole nest).
    in_loop_nest: bool,
    /// Whether a loop of the nest being lowered loaded a constant before it.
    nest_loaded_constants: bool,
    /// What the closure bodies this lowerer lowered were charged (they are kept when a loop nest is lowered again).
    closure_charges: Charges,
    /// The cleanup entries registered in the scopes being lowered (outermost scope first), each entry's fallibility —
    /// the static mirror of the verifier's cleanup shape.
    cleanup: Vec<Vec<bool>>,
    /// The declared return type of the function or closure being lowered, once a cleanup entry recorded it (needed to
    /// build the `Err` of an exit that a fallible cleanup turned into an error).
    fn_ret: Option<Ty>,
    /// The enclosing `while`/`for` loops of the body being lowered, innermost last (`break`/`continue` targets).
    loops: Vec<LoopCtx>,
}

/// A loop being lowered: where `continue` goes, the `break` jumps to patch to its end, how many cleanup entries were
/// registered outside it (a `break`/`continue` runs the ones above), and a `for` loop's iteration-state register.
struct LoopCtx {
    continue_target: CodeOffset,
    breaks: Vec<usize>,
    cleanup_floor: usize,
    state: Option<Reg>,
}

/// The body of a closure-body function: a closure literal's block, or a `defer` body.
#[derive(Clone, Copy)]
enum ClosureBody<'b> {
    Block(&'b Block),
    Defer(&'b pura_ast::DeferBody),
}

/// The intrinsic `Result` variant tags (the verifier checks the exact shape `Ok(T)`, `Err(E)`).
const RESULT_OK: u16 = 0;
const RESULT_ERR: u16 = 1;

impl<'a> Lowerer<'a> {
    fn new(
        model: &'a SemanticModel,
        tm: &'a TypeMap<'a>,
        consts: &'a ConstValues,
        pool: &'a mut ConstPool,
        generic: Option<&'a GenericFuncDef>,
    ) -> Self {
        Lowerer {
            model,
            tm,
            generic,
            type_exprs: Vec::new(),
            open_slots: HashMap::new(),
            cell_slots: HashMap::new(),
            consts,
            pool,
            reg_of: HashMap::new(),
            upval_idx: HashMap::new(),
            cells_direct: false,
            num_locals: 0,
            temp_top: 0,
            max_reg: 0,
            code: Vec::new(),
            spans: Vec::new(),
            scalar_dst: Vec::new(),
            diags: Diagnostics::new(),
            end_label: None,
            label_at: std::cell::Cell::new(None),
            hoisted: Vec::new(),
            hoist: true,
            in_loop_nest: false,
            nest_loaded_constants: false,
            closure_charges: Charges::default(),
            cleanup: Vec::new(),
            fn_ret: None,
            loops: Vec::new(),
        }
    }

    /// Whether the code emitted so far can fall through to the next instruction: its last instruction is not a
    /// `Return`, or a forward jump targets the current end.
    fn falls_through(&self) -> bool {
        !matches!(self.code.last(), Some(Instr::Return { .. }))
            || self.end_label == Some(self.code.len())
    }

    fn bump_max(&mut self) {
        self.max_reg = self.max_reg.max(self.temp_top);
    }

    /// Current instruction index (a jump target).
    fn here(&self) -> CodeOffset {
        self.label_at.set(Some(self.code.len()));
        CodeOffset(self.code.len() as u32)
    }

    /// Writes the temporary `src` into the register `dst` (a local, or a call's argument slot). When the instruction just
    /// emitted wrote `src`, and no
    /// jump can reach the current position, that instruction writes `dst` directly instead of the copy: each such
    /// instruction reads all its operands before it writes its result and writes nothing when it fails, so `dst` may
    /// be one of its operands, and a failure leaves `dst` unchanged as the copy would have.
    fn move_into_local(&mut self, dst: Reg, src: Reg, span: Span) {
        let here = self.code.len();
        if may_redirect(
            src,
            dst,
            self.num_locals,
            here,
            self.end_label,
            self.label_at.get(),
        ) {
            if let Some(last) = self.code.last_mut() {
                if let Some(written) = redirectable_dst(last) {
                    if *written == src {
                        *written = dst;
                        return;
                    }
                }
            }
        }
        if src != dst {
            self.emit(Instr::Move { dst, src }, span);
        }
    }

    /// Emits an instruction with its source span, keeping `code` and `spans` in lockstep. Returns
    /// the instruction's index. Synthetic control-flow instructions take the span of the construct
    /// they implement (there is no one-to-one AST↔instruction correspondence).
    ///
    /// Every emission is charged against the module's aggregate instruction budget **before** it is stored. When
    /// it does not fit, nothing is stored and lowering stops: every `lower_*` entry then returns `None` (see
    /// [`Lowerer::over_budget`]), so the work after the first excess is bounded by the current construct.
    ///
    /// The budget bounds the number of instructions generated, not lowering's total memory or time: the memory of the
    /// code stored up to the limit also depends on vector capacity, on operands held on the heap and on the source
    /// map. The work that precedes an emission is not charged here, and part of it is not bounded by the instruction
    /// count: resolving a field, for example, searches the record's fields and copies their names, so its cost grows
    /// with the record's width.
    fn emit(&mut self, instr: Instr, span: Span) -> usize {
        let idx = self.code.len();
        if self.tm.charge_instr(span) {
            self.code.push(instr);
            self.spans.push(span);
            self.scalar_dst.push(false);
        }
        idx
    }

    /// Records that the instruction emitted at `idx` writes a value of static type `ty` to its destination: evidence
    /// for the inliner (rule I6) when `ty` is a scalar. A `Ty::Param`, an open application or any composite is left
    /// as unknown (`false`), so the inliner stays conservative for it.
    ///
    /// Provenance: the evidence is set only on the entry `idx` of an `IndexGet`, a `CallNativeT` or a
    /// `CallIndirect` (the instructions whose result type the instruction does not carry and the only ones the inliner
    /// consults it for; a `CallIndirect`'s result is written to its window base, and its static type is the callee's
    /// result type, which the verifier checks against the callee register's function type). `scalar_dst` is
    /// pushed, truncated and taken together with `code` (see [`Self::emit`] and the lowering restore), no instruction
    /// is inserted or removed in between, and a later redirection of a destination register (see
    /// [`Self::move_into_local`]) never applies to these instructions (`CallIndirect` has no destination operand); the inliner clears the evidence of every
    /// function it rewrites.
    fn note_dst_type(&mut self, idx: usize, ty: Ty) {
        if matches!(ty, Ty::Int | Ty::Float | Ty::Bool | Ty::Unit)
            && matches!(
                self.code.get(idx),
                Some(
                    Instr::IndexGet { .. } | Instr::CallNativeT { .. } | Instr::CallIndirect { .. }
                )
            )
        {
            if let Some(e) = self.scalar_dst.get_mut(idx) {
                *e = true;
            }
        }
    }

    /// Whether the module's instruction budget is exhausted (lowering must stop).
    fn over_budget(&self) -> bool {
        self.tm.instr_budget_exceeded()
    }

    /// Emits a placeholder `JumpIfFalse` and returns its index for later patching.
    fn emit_jump_if_false(&mut self, cond: Reg, span: Span) -> usize {
        self.emit(
            Instr::JumpIfFalse {
                cond,
                target: CodeOffset(0),
            },
            span,
        )
    }

    /// Emits a placeholder `Jump` and returns its index for later patching.
    fn emit_jump(&mut self, span: Span) -> usize {
        self.emit(
            Instr::Jump {
                target: CodeOffset(0),
            },
            span,
        )
    }

    /// Patches a previously emitted jump at `idx` to point at `target`.
    fn patch(&mut self, idx: usize, target: CodeOffset) {
        // A jump that was not stored because the instruction budget ran out is not patched (lowering is being
        // abandoned; the module is rejected).
        if idx >= self.code.len() {
            debug_assert!(self.over_budget(), "patching a jump that was never emitted");
            return;
        }
        match &mut self.code[idx] {
            Instr::Jump { target: t }
            | Instr::JumpIfFalse { target: t, .. }
            | Instr::IterNext { exit: t, .. }
            | Instr::MapMatch { none: t, .. } => *t = target,
            _ => unreachable!("patch target is not a jump"),
        }
        if target.0 as usize == self.code.len() {
            self.end_label = Some(self.code.len());
        }
    }

    /// A register that stays reserved until the enclosing block ends. Allocated above every live temporary: inside an
    /// expression (a `?`, a `match`, a pattern binding) temporaries such as a call's argument window may be live above
    /// `num_locals`, and the new local must not overlap them.
    fn alloc_local(&mut self) -> Reg {
        let r = Reg(self.num_locals.max(self.temp_top));
        self.num_locals = r.0 + 1;
        self.temp_top = self.num_locals;
        self.max_reg = self.max_reg.max(self.num_locals);
        r
    }

    /// Format v9: gives every captured `var` this function itself declares (in `stmts`/`exprs`, outside nested closure
    /// and `defer` bodies) a **dedicated** local register, right after the parameters (and before any other local or
    /// temporary), recorded in `reg_of`. The variable lives in that register for the whole activation; closures reach it
    /// through an open upvalue (`UpvalOpen`), closed when the frame exits or when the declaration runs again. The
    /// register is never reused for anything else and lies below every call's argument window, as the verifier
    /// requires of every register an `UpvalOpen` names.
    fn reserve_cell_registers(&mut self, stmts: &[Stmt], exprs: &[&Expr]) -> Option<()> {
        for id in declared_var_nodes(stmts, exprs) {
            let sym = self.model.decl_symbol(id)?;
            if self.model.is_cell(sym) && !self.reg_of.contains_key(&sym) {
                let r = self.alloc_local();
                self.reg_of.insert(sym, r);
            }
        }
        Some(())
    }

    /// The register of a captured `var` declared in this function (reserved by [`Self::reserve_cell_registers`]).
    fn cell_register(&self, sym: SymbolId) -> Option<Reg> {
        if self.upval_idx.contains_key(&sym) {
            return None;
        }
        self.reg_of.get(&sym).copied()
    }

    fn alloc_temp(&mut self) -> Reg {
        let r = Reg(self.temp_top);
        self.temp_top += 1;
        self.max_reg = self.max_reg.max(self.temp_top);
        r
    }

    fn reset_temps(&mut self) {
        self.temp_top = self.num_locals;
    }

    /// Releases every temporary allocated since `mark` (when given): their values are no longer needed. Never below
    /// the locals (a local reserved inside the expression, by a `match` or a `?`, stays reserved).
    fn release_temps_to(&mut self, mark: Option<u32>) {
        if let Some(mark) = mark {
            self.temp_top = mark.max(self.num_locals);
        }
    }

    fn lower_function(&mut self, f: &FuncDecl) -> Option<LoweredFunction> {
        for (i, p) in f.params.iter().enumerate() {
            let sym = self.model.decl_symbol(p.name.id)?;
            self.reg_of.insert(sym, Reg(i as u32));
        }
        self.num_locals = f.params.len() as u32;
        self.temp_top = self.num_locals;
        self.max_reg = self.num_locals;
        self.reserve_cell_registers(&f.body.stmts, &[])?;

        self.lower_block(&f.body)?;
        // A Unit function may fall off the end; ensure a trailing return. This is a synthetic
        // instruction with no direct source text, so it takes the function body's span.
        if self.falls_through() {
            self.emit(Instr::Return { src: None }, f.body.span);
        }
        // Signature (v4): the authoritative parameter/return types come from the semantic model, never
        // reconstructed from names — the resolved `FuncInfo` of a non-generic function, or the open signature
        // and parameter bounds of a generic one (whose body is emitted once, shared by every instantiation).
        let (generic_params, params_ty, ret_ty) = match self.generic {
            Some(def) => {
                let mut ps = Vec::with_capacity(def.param_types.len());
                for ft in &def.param_types {
                    ps.push(self.tm.field_expr(ft)?);
                }
                (
                    def.params.iter().map(|c| caps_of(*c)).collect(),
                    ps,
                    self.tm.field_expr(&def.ret)?,
                )
            }
            None => {
                let fid = self.model.func_decl(f.name.id)?;
                let sig = self.model.function(fid);
                let mut ps = Vec::with_capacity(sig.params.len());
                for &pty in &sig.params {
                    ps.push(self.tm.ty_expr(pty, Open::NONE)?);
                }
                (Vec::new(), ps, self.tm.ty_expr(sig.ret, Open::NONE)?)
            }
        };
        if params_ty.len() != f.params.len() {
            return None;
        }
        // The program-wide name: the bare name in the entry module, `<module>.<name>` elsewhere.
        let name = match self.generic {
            Some(def) => def.name.clone(),
            None => self
                .model
                .function(self.model.func_decl(f.name.id)?)
                .name
                .clone(),
        };
        let chunk = FunctionChunk {
            name,
            arity: u16::try_from(f.params.len()).ok()?,
            num_registers: self.max_reg,
            kind: FunctionKind::Plain,
            generic_params,
            params_ty,
            ret_ty,
            type_exprs: std::mem::take(&mut self.type_exprs),
            captures: Vec::new(),
            code: std::mem::take(&mut self.code),
        };
        Some((
            chunk,
            std::mem::take(&mut self.spans),
            std::mem::take(&mut self.scalar_dst),
        ))
    }

    /// The element-type operand of `CellNew` for a cell holding `ty`: its closed instance when it is a composite, or
    /// otherwise an entry of this function's (closed) type table, added on first use.
    fn cell_type_ref(&mut self, ty: Ty) -> Option<TypeRef> {
        if let Some(id) = self.tm.composite_id(ty) {
            return Some(TypeRef::Instance(id));
        }
        if let Some(&e) = self.cell_slots.get(&ty) {
            return Some(TypeRef::Open(e));
        }
        let te = self.tm.ty_expr(ty, self.open_apps())?;
        let e = u32::try_from(self.type_exprs.len()).ok()?;
        self.type_exprs.push(te);
        self.cell_slots.insert(ty, e);
        Some(TypeRef::Open(e))
    }

    /// This function's open tables (empty outside a generic function).
    fn open_apps(&self) -> Open<'a> {
        self.generic.map_or(Open::NONE, |d| Open {
            apps: &d.open_apps,
            funcs: &d.open_funcs,
        })
    }

    /// The generic base of a generic composite type (a concrete instance or an open application).
    fn generic_base(&self, ty: Ty) -> Option<GenericBase> {
        match ty {
            Ty::Instance(i) => Some(self.model.instances().get(i as usize)?.base),
            Ty::OpenApp(j) => Some(self.open_apps().apps.get(j as usize)?.base),
            _ => None,
        }
    }

    /// The number of fields and the position of the field named `name` of a record type (non-generic, or a
    /// generic record's instance/application). Looked up in the declaration's member index: nothing is copied.
    fn record_field(&self, ty: Ty, name: &str) -> Option<(usize, Option<usize>)> {
        match ty {
            Ty::Record(k) => {
                let def = self.model.record_defs().get(k as usize)?;
                Some((def.fields().len(), def.field_position(name)))
            }
            _ => match self.generic_base(ty)? {
                GenericBase::Record(g) => {
                    let def = self.model.generic_records().get(g as usize)?;
                    Some((def.fields().len(), def.field_position(name)))
                }
                GenericBase::Enum(_) | GenericBase::Coll(_) => None,
            },
        }
    }

    /// The slot of the field named `name` of a record type, as a field index.
    fn field_slot(&self, ty: Ty, name: &str) -> Option<u16> {
        u16::try_from(self.record_field(ty, name)?.1?).ok()
    }

    /// The tag of the variant named `name` of an enum type (non-generic, or a generic enum's
    /// instance/application). Looked up in the declaration's member index: nothing is copied.
    fn variant_tag(&self, ty: Ty, name: &str) -> Option<u16> {
        let position = match ty {
            Ty::Enum(e) => self
                .model
                .enum_defs()
                .get(e as usize)?
                .variant_position(name),
            _ => match self.generic_base(ty)? {
                GenericBase::Enum(g) => self
                    .model
                    .generic_enums()
                    .get(g as usize)?
                    .variant_position(name),
                GenericBase::Record(_) | GenericBase::Coll(_) => None,
            },
        }?;
        u16::try_from(position).ok()
    }

    /// The construction operand of a composite type: its canonical instance when closed, or this function's
    /// open-table entry for an open application (added on first use).
    fn construct_ref(&mut self, ty: Ty) -> Option<TypeRef> {
        if let Some(id) = self.tm.composite_id(ty) {
            return Some(TypeRef::Instance(id));
        }
        let Ty::OpenApp(j) = ty else { return None };
        if let Some(&e) = self.open_slots.get(&j) {
            return Some(TypeRef::Open(e));
        }
        let te = self.tm.ty_expr(ty, self.open_apps())?;
        let e = u32::try_from(self.type_exprs.len()).ok()?;
        self.type_exprs.push(te);
        self.open_slots.insert(j, e);
        Some(TypeRef::Open(e))
    }

    /// Substitute the **closed** arguments of a concrete generic instance into one of its declared open slot
    /// types, yielding the slot's concrete type as the semantic model represents it (a primitive, a non-generic
    /// composite, or a concrete instance looked up in the model's interned instances). `None` if an argument is
    /// not closed or the model holds no such instance — lowering then fails closed.
    fn subst_field(&self, ft: &FieldTy, args: &[Ty]) -> Option<Ty> {
        let r = match ft {
            FieldTy::Param(k) => args.get(*k as usize).copied()?,
            FieldTy::Closed(t) => *t,
            FieldTy::App(b, xs) => {
                let mut ys = Vec::with_capacity(xs.len());
                for x in xs {
                    ys.push(self.subst_field(x, args)?);
                }
                self.tm.find_instance(*b, &ys)?
            }
            FieldTy::Func(ps, r) => {
                let mut ys = Vec::with_capacity(ps.len());
                for x in ps {
                    ys.push(self.subst_field(x, args)?);
                }
                let ret = self.subst_field(r, args)?;
                self.tm.find_func_type(ys, ret)?
            }
        };
        is_closed(r).then_some(r)
    }

    /// The payload types of variant `tag` of a **concrete** enum type (a non-generic enum, or a concrete
    /// instance of a generic enum, whose payload types are substituted). An open application is not handled here: its
    /// payload types come from semantic analysis (see `variant_payload_tys`), and this function fails closed for it.
    fn payload_tys(&self, ty: Ty, tag: u16) -> Option<Vec<Ty>> {
        match ty {
            Ty::Enum(e) => Some(
                self.model
                    .enum_defs()
                    .get(e as usize)?
                    .variants()
                    .get(tag as usize)?
                    .payloads
                    .clone(),
            ),
            _ => {
                let Ty::Instance(i) = ty else { return None };
                let args = self.model.instances().get(i as usize)?.args.clone();
                let GenericBase::Enum(g) = self.generic_base(ty)? else {
                    return None;
                };
                let (_, slots) = self
                    .model
                    .generic_enums()
                    .get(g as usize)?
                    .variants()
                    .get(tag as usize)?;
                let mut out = Vec::with_capacity(slots.len());
                for s in slots {
                    out.push(self.subst_field(s, &args)?);
                }
                Some(out)
            }
        }
    }

    /// Lowers a block in its own register scope: locals declared inside are freed on exit, so
    /// their registers can be reused by sibling/later code (the high-water mark is unchanged).
    fn lower_block(&mut self, b: &Block) -> Option<()> {
        if self.over_budget() {
            return None;
        }
        let saved_locals = self.num_locals;
        self.cleanup.push(Vec::new());
        for st in &b.stmts {
            self.reset_temps();
            let start = self.num_locals;
            self.lower_stmt(st)?;
            // Registers reserved inside the statement's expressions — by `?`, by a `match`'s scrutinee and result, by
            // pattern payloads, by a `using` handle once its body has run — are dead when the statement ends: their
            // values were consumed or moved, closures copied what they captured, and cleanup entries hold their own
            // values. Only a `let`/`var` binding's register (allocated first, at `start`) lives on until the block
            // ends. Releasing the rest keeps register use from growing with the number of statements.
            let keep = start + u32::from(self.binding_allocates(st));
            self.num_locals = self.num_locals.min(keep);
            self.temp_top = self.num_locals;
        }
        // A block that ends normally runs the cleanups registered in it (a block left by `return` or `?` ran them on
        // that exit).
        self.reset_temps();
        self.emit_fall_exit(b.span)?;
        self.cleanup.pop();
        self.num_locals = saved_locals;
        self.temp_top = self.num_locals;
        Some(())
    }

    /// Whether the statement is a binding that allocates its register at the statement's start (every binding except a
    /// captured `var`, whose register is reserved for the whole function).
    fn binding_allocates(&self, st: &Stmt) -> bool {
        match st {
            Stmt::Binding { name, .. } => self
                .model
                .decl_symbol(name.id)
                .is_none_or(|sym| !self.model.is_cell(sym)),
            _ => false,
        }
    }

    /// The `Fall` exit of the innermost cleanup scope, when the code can reach the end of the scope: its entries run
    /// LIFO with no in-flight error; an entry that fails turns the outcome into an error, and the remaining entries of
    /// every enclosing scope then run with that error in flight before the function returns `Err` of it.
    fn emit_fall_exit(&mut self, span: Span) -> Option<()> {
        let n_inner = self.cleanup.last().map_or(0, Vec::len);
        if n_inner == 0 || !self.falls_through() {
            return Some(());
        }
        let all: Vec<bool> = self.cleanup.iter().flatten().copied().collect();
        let floor = all.len() - n_inner;
        self.emit_cleanup_exit(&all, floor, None, None, span)?;
        Some(())
    }

    /// Emits the cleanup runs of an exit that leaves the entries `all[floor..]` (outermost first; they run last-first)
    /// with the ordinary outcome, and — once an error is in flight — every entry `all[..]` below the failure point.
    ///
    /// - `start_err`: the exit starts as an error outcome whose primary is this `Error` register (a returned or
    ///   propagated `Err`): every entry runs with it in flight.
    /// - `ok_return`: when the ordinary outcome completes, return this register (a `return`); otherwise fall through
    ///   (a scope's end).
    ///
    /// A fallible entry's `Err(c)` makes `c` the primary of an error outcome, or is appended to the primary
    /// (`ErrAppend`). An error outcome ends by returning `Err(primary)` built with the function's return type. Each
    /// entry's code is emitted once on the ordinary path and at most once on the error path.
    fn emit_cleanup_exit(
        &mut self,
        all: &[bool],
        floor: usize,
        start_err: Option<Reg>,
        ok_return: Option<Reg>,
        span: Span,
    ) -> Option<()> {
        let n = all.len();
        let err = start_err.unwrap_or_else(|| self.alloc_temp());
        // The error path starts at entry `top` (the highest entry that can run with an error in flight), if any.
        let mut err_top: Option<usize> = start_err.map(|_| n);
        // The ordinary path: entries n-1 .. floor, each removed and run with no error in flight.
        let mut fails: Vec<(usize, Reg, usize)> = Vec::new(); // (entry, result register, jump to patch)
        if start_err.is_none() {
            for i in (floor..n).rev() {
                let r = self.alloc_temp();
                self.emit(Instr::CleanupRun { dst: r, ctx: None }, span);
                if all[i] {
                    let j = self.emit_tag_test(r, RESULT_OK, span)?;
                    fails.push((i, r, j));
                    err_top = Some(err_top.map_or(i, |t: usize| t.max(i)));
                }
            }
            match ok_return {
                Some(v) => {
                    self.emit(Instr::Return { src: Some(v) }, span);
                }
                None if err_top.is_none() => return Some(()),
                None => {}
            }
        }
        let Some(top) = err_top else {
            return Some(());
        };
        let over = if ok_return.is_none() && start_err.is_none() {
            Some(self.emit_jump(span))
        } else {
            None
        };
        // A failure of ordinary entry `i`: its error becomes the primary, then entries i-1 .. 0 run with it in flight.
        let mut to_entry: Vec<(usize, usize)> = Vec::new(); // (jump to patch, entry it enters)
        for (i, r, j) in fails {
            let here = self.here();
            self.patch(j, here);
            self.emit(
                Instr::GetPayload {
                    dst: err,
                    src: r,
                    variant: RESULT_ERR,
                    slot: 0,
                },
                span,
            );
            to_entry.push((self.emit_jump(span), i));
        }
        // The error path: entry k (k = top-1 .. 0) runs with the primary in flight; a failure is appended.
        for k in (0..top).rev() {
            let here = self.here();
            for (j, _) in to_entry.iter().filter(|(_, e)| *e == k + 1) {
                self.patch(*j, here);
            }
            let r = self.alloc_temp();
            self.emit(
                Instr::CleanupRun {
                    dst: r,
                    ctx: Some(err),
                },
                span,
            );
            if all[k] {
                let ok = self.emit_tag_test(r, RESULT_ERR, span)?;
                let c = self.alloc_temp();
                self.emit(
                    Instr::GetPayload {
                        dst: c,
                        src: r,
                        variant: RESULT_ERR,
                        slot: 0,
                    },
                    span,
                );
                self.emit(
                    Instr::ErrAppend {
                        dst: err,
                        primary: err,
                        secondary: c,
                    },
                    span,
                );
                let next = self.here();
                self.patch(ok, next);
            }
        }
        let here = self.here();
        for (j, _) in to_entry.iter().filter(|(_, e)| *e == 0) {
            self.patch(*j, here);
        }
        // The function returns `Err(primary)`.
        let ret = self.fn_ret?;
        let ty = self.construct_ref(ret)?;
        let out = self.alloc_temp();
        self.emit(
            Instr::NewEnum {
                dst: out,
                ty,
                variant: RESULT_ERR,
                arg_regs: vec![err],
            },
            span,
        );
        self.emit(Instr::Return { src: Some(out) }, span);
        if let Some(j) = over {
            let end = self.here();
            self.patch(j, end);
        }
        Some(())
    }

    /// Whether `ty` is a prelude `Result<T, Error>` (closed or open): the outcomes whose error a cleanup sees in flight.
    fn is_result_with_error(&self, ty: Ty) -> bool {
        let args = match ty {
            Ty::Instance(i) => self.model.instances().get(i as usize).map(|d| &d.args),
            Ty::OpenApp(j) => self.open_apps().apps.get(j as usize).map(|d| &d.args),
            _ => None,
        };
        let is_result = matches!(
            self.generic_base(ty),
            Some(GenericBase::Enum(g)) if self.model.prelude_enum_name(g) == Some("Result")
        );
        is_result && args.is_some_and(|a| a.get(1) == Some(&Ty::ErrorValue))
    }

    /// The exit of a `return` with value register `v` of type `ty` from inside cleanup scopes: every registered entry
    /// runs. A returned `Err(e)` of a `Result<T, Error>` function is an error outcome (`e` in flight); otherwise the
    /// value is returned unless a cleanup fails.
    fn emit_return_exit(&mut self, v: Option<Reg>, ty: Ty, span: Span) -> Option<()> {
        let all: Vec<bool> = self.cleanup.iter().flatten().copied().collect();
        if all.is_empty() {
            self.emit(Instr::Return { src: v }, span);
            return Some(());
        }
        let v = match v {
            Some(v) => v,
            None => self.load_const(Const::Unit, span)?,
        };
        if self.is_result_with_error(ty) {
            self.fn_ret = Some(ty);
            // Err → the error path with the returned error in flight; Ok → the ordinary path.
            let to_ok = self.emit_tag_test(v, RESULT_ERR, span)?;
            let e = self.alloc_temp();
            self.emit(
                Instr::GetPayload {
                    dst: e,
                    src: v,
                    variant: RESULT_ERR,
                    slot: 0,
                },
                span,
            );
            self.emit_cleanup_exit(&all, 0, Some(e), None, span)?;
            let ok = self.here();
            self.patch(to_ok, ok);
        }
        self.emit_cleanup_exit(&all, 0, None, Some(v), span)
    }

    fn lower_stmt(&mut self, st: &Stmt) -> Option<()> {
        let saved = self.cells_direct;
        self.cells_direct = stmt_call_free(st, self.model);
        let r = self.lower_stmt_inner(st);
        self.cells_direct = saved;
        r
    }

    fn lower_stmt_inner(&mut self, st: &Stmt) -> Option<()> {
        if self.over_budget() {
            return None;
        }
        match st {
            Stmt::Binding {
                name, init, span, ..
            } => {
                let sym = self.model.decl_symbol(name.id)?;
                if self.model.is_cell(sym) {
                    // A captured `var` lives in its dedicated register (reserved for the function). Each execution of
                    // the declaration is a fresh binding: the upvalue of the previous one (a closure made in an earlier
                    // loop iteration) is closed first, before the initializer runs, so that closure keeps its own copy.
                    let local = self.cell_register(sym)?;
                    if !self.loops.is_empty() {
                        self.emit(Instr::UpvalClose { reg: local }, *span);
                    }
                    let r = self.lower_expr(init)?;
                    self.move_into_local(local, r, *span);
                    return Some(());
                }
                let local = self.alloc_local();
                self.reg_of.insert(sym, local);
                let r = self.lower_expr(init)?;
                self.move_into_local(local, r, *span);
                Some(())
            }
            // A `const` is a compile-time value (step 3); it occupies no register and is loaded
            // from the constant pool at each use.
            Stmt::Const(_) => Some(()),
            Stmt::Assign {
                target,
                value,
                span,
            } => {
                let r = self.lower_expr(value)?;
                let sym = self.model.use_symbol(target.id)?;
                if let Some(&idx) = self.upval_idx.get(&sym) {
                    // A captured `var` of an enclosing function: written through the closure's upvalue.
                    self.emit(Instr::SetUpval { idx, src: r }, *span);
                    return Some(());
                }
                let dst = *self.reg_of.get(&sym)?;
                self.move_into_local(dst, r, *span);
                Some(())
            }
            Stmt::SetField {
                target,
                value,
                span,
            } => self.lower_set_field(target, value, *span),
            Stmt::SetIndex {
                target,
                value,
                span,
            } => self.lower_set_index(target, value, *span),
            Stmt::For(f) => self.lower_for(f),
            Stmt::Break { span } => self.lower_break_continue(true, *span),
            Stmt::Continue { span } => self.lower_break_continue(false, *span),
            Stmt::Return { value, span } => {
                let (src, ty) = match value {
                    Some(e) => (Some(self.lower_expr(e)?), self.model.expr_type(e.id())?),
                    None => (None, Ty::Unit),
                };
                self.emit_return_exit(src, ty, *span)
            }
            Stmt::Defer(d) => {
                let info = self.model.defer_info(d.id)?;
                if info.fallible && self.is_result_with_error(info.ret) {
                    self.fn_ret = Some(info.ret);
                }
                self.lower_closure_value(
                    d.id,
                    None,
                    &[],
                    ClosureBody::Defer(&d.body),
                    d.span,
                    true,
                )?;
                self.cleanup.last_mut()?.push(info.fallible);
                Some(())
            }
            Stmt::Using(u) => {
                let info = self.model.using_info(u.name.id)?;
                if info.fallible && self.is_result_with_error(info.ret) {
                    self.fn_ret = Some(info.ret);
                }
                let r = self.lower_expr(&u.init)?;
                let sym = self.model.decl_symbol(u.name.id)?;
                let h = self.alloc_local();
                self.emit(Instr::Move { dst: h, src: r }, u.span);
                self.reg_of.insert(sym, h);
                // The disposal entry belongs to a scope of its own around the body: it is registered only once the
                // acquisition succeeded and runs after the body's own cleanups.
                self.cleanup.push(Vec::new());
                self.emit(
                    Instr::CleanupPushDispose {
                        handle: h,
                        ty: info.handle,
                    },
                    u.span,
                );
                self.cleanup.last_mut()?.push(info.fallible);
                self.lower_block(&u.body)?;
                self.reset_temps();
                self.emit_fall_exit(u.span)?;
                self.cleanup.pop();
                Some(())
            }
            Stmt::Expr(e) => {
                self.lower_expr(e)?;
                Some(())
            }
            Stmt::If { .. } => {
                // An `else if` chain may be arbitrarily long: it is lowered by a loop, not recursion. Each link
                // emits exactly what the recursive form emitted; the "jump over else" of every link targets the
                // end of the whole chain (nothing is emitted between the inner and outer ends).
                let mut cur = st;
                let mut jends: Vec<usize> = Vec::new();
                loop {
                    let Stmt::If {
                        cond,
                        then_block,
                        else_branch,
                        span,
                    } = cur
                    else {
                        self.lower_stmt(cur)?;
                        break;
                    };
                    let rc = self.lower_expr(cond)?;
                    // Synthetic control-flow jumps take the `if` statement's span.
                    let jf = self.emit_jump_if_false(rc, *span);
                    self.lower_block(then_block)?;
                    let Some(eb) = else_branch else {
                        let end = self.here();
                        self.patch(jf, end);
                        break;
                    };
                    // Skip the "jump over else" only if the then-branch can fall through. When it ends in a
                    // `return`, that jump would be dead code and, if the else is the last code, its backpatched
                    // target would be one-past-the-end (an invalid target). So emit it only when the
                    // then-branch does not terminate.
                    let then_terminates = !self.falls_through();
                    if !then_terminates {
                        jends.push(self.emit_jump(*span));
                    }
                    let else_start = self.here();
                    self.patch(jf, else_start);
                    match eb.as_ref() {
                        ElseBranch::Block(b) => {
                            self.lower_block(b)?;
                            break;
                        }
                        ElseBranch::If(s) => cur = s,
                    }
                }
                let end = self.here();
                for j in jends {
                    self.patch(j, end);
                }
                Some(())
            }
            Stmt::While { cond, body, span } => {
                if self.in_loop_nest || !self.hoist {
                    return self.lower_while(cond, body, *span);
                }
                // The outermost loop of a nest: lowered with its constants loaded before the loops; if that made the
                // nest need more registers than the function needed before it and more than `HOIST_FRAME_GUARD`, the
                // nest is lowered again without (the reserved constant registers must not be what pushes a function
                // towards the frame limit). Each nest is lowered at most twice.
                let before = LoweringMark::take(self);
                self.in_loop_nest = true;
                self.nest_loaded_constants = false;
                let hoisted = self.lower_while(cond, body, *span);
                self.in_loop_nest = false;
                let over = self.max_reg > before.max_reg.max(HOIST_FRAME_GUARD);
                if hoisted.is_some()
                    && self.nest_loaded_constants
                    && over
                    && self.diags.len() == before.diags
                    && !self.over_budget()
                    && !self.tm.node_budget_exceeded()
                    && !self.tm.work_exceeded()
                {
                    before.restore(self);
                    #[cfg(test)]
                    NESTS_LOWERED_AGAIN.with(|c| c.set(c.get() + 1));
                    self.hoist = false;
                    let plain = self.lower_while(cond, body, *span);
                    self.hoist = true;
                    return plain;
                }
                hoisted
            }
        }
    }

    /// Lowers a `while` loop. The scalar constants the loop uses (when hoisting is on) are loaded once, before it,
    /// into registers reserved while the loop statement runs (the block releases them when the statement ends); inside
    /// the loop they are read from there instead of being loaded at every iteration (loading a scalar constant cannot
    /// fail and its value cannot change). A constant an enclosing loop already holds is read from that loop's register.
    fn lower_while(&mut self, cond: &Expr, body: &Block, span: Span) -> Option<()> {
        let mark = self.hoisted.len();
        if self.hoist {
            for c in loop_constants(cond, body) {
                if self.hoisted.iter().any(|(h, _)| *h == c) {
                    continue;
                }
                let r = self.alloc_local();
                let k = self.pool.intern(c.clone());
                self.emit(Instr::LoadConst { dst: r, k }, span);
                self.hoisted.push((c, r));
                self.nest_loaded_constants = true;
            }
        }
        let loop_start = self.here();
        let rc = self.lower_expr(cond)?;
        let jf = self.emit_jump_if_false(rc, span);
        self.loops.push(LoopCtx {
            continue_target: loop_start,
            breaks: Vec::new(),
            cleanup_floor: self.cleanup.iter().map(Vec::len).sum(),
            state: None,
        });
        let body_ok = self.lower_block(body);
        let ctx = self.loops.pop()?;
        body_ok?;
        // The back edge is a synthetic jump: attribute it to the `while` statement.
        self.emit(Instr::Jump { target: loop_start }, span);
        let end = self.here();
        self.patch(jf, end);
        for b in ctx.breaks {
            self.patch(b, end);
        }
        self.hoisted.truncate(mark);
        Some(())
    }

    /// Lowers a `for` loop (A5): the collection is evaluated once (a view's receiver for `enumerate`/`keys`/`values`/
    /// `entries`), `IterInit` fills three dedicated state registers that only `IterNext` reads, and each iteration
    /// steps into the binding registers or leaves at the end (which releases the state). `continue` jumps to the
    /// step; `break` releases the hidden reference by overwriting the state's collection register, then jumps to the
    /// end; `return`, `?` and errors release it with the frame.
    fn lower_for(&mut self, f: &pura_ast::ForStmt) -> Option<()> {
        let fl = self.model.for_loop(f.id)?;
        let coll_expr: &Expr = if fl.view {
            match &f.iterable {
                Expr::Apply { callee, .. } => match &**callee {
                    Expr::Field { base, .. } => base,
                    _ => return None,
                },
                _ => return None,
            }
        } else {
            &f.iterable
        };
        let mark = self.hoisted.len();
        if self.hoist {
            for c in loop_constants(&f.iterable, &f.body) {
                if self.hoisted.iter().any(|(h, _)| *h == c) {
                    continue;
                }
                let r = self.alloc_local();
                let k = self.pool.intern(c.clone());
                self.emit(Instr::LoadConst { dst: r, k }, f.span);
                self.hoisted.push((c, r));
                self.nest_loaded_constants = true;
            }
        }
        let rc = self.lower_expr(coll_expr)?;
        let state = self.alloc_local();
        self.alloc_local();
        self.alloc_local();
        let mode = match fl.kind {
            pura_sema::IterKind::Elements => IterMode::Elements,
            pura_sema::IterKind::Enumerate => IterMode::Enumerate,
            pura_sema::IterKind::Keys => IterMode::Keys,
            pura_sema::IterKind::Values => IterMode::Values,
            pura_sema::IterKind::Entries => IterMode::Entries,
        };
        self.emit(
            Instr::IterInit {
                state,
                coll: rc,
                mode,
            },
            f.span,
        );
        // The binding registers (a captured binding lives in a fresh cell per iteration).
        let mut binds: Vec<(pura_ast::NodeId, Reg, Option<Reg>)> = Vec::new();
        for b in std::iter::once(&f.first).chain(f.second.as_ref()) {
            let sym = self.model.decl_symbol(b.id)?;
            let raw = self.alloc_local();
            let cell = if self.model.is_cell(sym) {
                Some(self.cell_register(sym)?)
            } else {
                self.reg_of.insert(sym, raw);
                None
            };
            binds.push((b.id, raw, cell));
        }
        let top = self.here();
        let step = self.code.len();
        self.emit(
            Instr::IterNext {
                state,
                dst: binds[0].1,
                dst2: binds.get(1).map(|b| b.1),
                exit: CodeOffset(0),
            },
            f.span,
        );
        for &(_, raw, cell) in &binds {
            if let Some(c) = cell {
                // A captured binding: a fresh binding per iteration in its dedicated register (the previous
                // iteration's upvalue closed first).
                self.emit(Instr::UpvalClose { reg: c }, f.span);
                self.emit(Instr::Move { dst: c, src: raw }, f.span);
            }
        }
        self.loops.push(LoopCtx {
            continue_target: top,
            breaks: Vec::new(),
            cleanup_floor: self.cleanup.iter().map(Vec::len).sum(),
            state: Some(state),
        });
        let body_ok = self.lower_block(&f.body);
        let ctx = self.loops.pop()?;
        body_ok?;
        self.emit(Instr::Jump { target: top }, f.span);
        let end = self.here();
        self.patch(step, end);
        for b in ctx.breaks {
            self.patch(b, end);
        }
        self.hoisted.truncate(mark);
        Some(())
    }

    /// Lowers `break`/`continue`: the cleanups registered inside the loop run first (as on any scope exit), then a
    /// `break` out of a `for` overwrites the iteration state's collection register (releasing the hidden strong
    /// reference) and jumps to the loop's end; a `continue` jumps to the loop's step or condition.
    fn lower_break_continue(&mut self, is_break: bool, span: Span) -> Option<()> {
        let (floor, state, target) = {
            let ctx = self.loops.last()?;
            (ctx.cleanup_floor, ctx.state, ctx.continue_target)
        };
        let all: Vec<bool> = self.cleanup.iter().flatten().copied().collect();
        if all.len() > floor {
            self.emit_cleanup_exit(&all, floor, None, None, span)?;
        }
        if is_break {
            if let Some(s) = state {
                let k = self.pool.intern(Const::Unit);
                self.emit(Instr::LoadConst { dst: s, k }, span);
            }
            let j = self.code.len();
            self.emit(
                Instr::Jump {
                    target: CodeOffset(0),
                },
                span,
            );
            self.loops.last_mut()?.breaks.push(j);
        } else {
            self.emit(Instr::Jump { target }, span);
        }
        Some(())
    }

    /// The bytecode type operand of a value type (closed: its table entry; otherwise this function's open table).
    fn value_type_ref(&mut self, ty: Ty) -> Option<TypeRef> {
        self.cell_type_ref(ty)
    }

    /// Lowers a list literal or `Set::of(…)`: `CollNew` admits the storage for every element before any element is
    /// evaluated, then each element is evaluated and inserted in order (its checks complete before the next element
    /// is evaluated).
    fn lower_seq_construction(&mut self, ty: Ty, elems: &[Expr], span: Span) -> Option<Reg> {
        let tr = self.value_type_ref(ty)?;
        let reserve = u32::try_from(elems.len()).ok()?;
        let dst = self.alloc_temp();
        self.emit(
            Instr::CollNew {
                dst,
                ty: tr,
                reserve,
            },
            span,
        );
        for x in elems {
            let mark = self.temp_top;
            let r = self.lower_expr(x)?;
            self.emit(
                Instr::CollExtend {
                    coll: dst,
                    base: r,
                    count: 1,
                },
                x.span(),
            );
            self.temp_top = mark;
        }
        Some(dst)
    }

    /// Lowers a map literal: as [`FnLowerer::lower_seq_construction`], each entry's key then value evaluated into a
    /// two-register window and inserted.
    fn lower_map_lit(&mut self, ty: Ty, entries: &[pura_ast::MapEntry], span: Span) -> Option<Reg> {
        let tr = self.value_type_ref(ty)?;
        let reserve = u32::try_from(entries.len()).ok()?;
        let dst = self.alloc_temp();
        self.emit(
            Instr::CollNew {
                dst,
                ty: tr,
                reserve,
            },
            span,
        );
        for en in entries {
            let base = self.temp_top;
            self.temp_top = base + 2;
            self.bump_max();
            let rk = self.lower_expr(&en.key)?;
            self.move_into_local(Reg(base), rk, en.key.span());
            self.temp_top = base + 2;
            self.bump_max();
            let rv = self.lower_expr(&en.value)?;
            self.move_into_local(Reg(base + 1), rv, en.value.span());
            self.emit(
                Instr::CollExtend {
                    coll: dst,
                    base: Reg(base),
                    count: 1,
                },
                en.key.span().to(en.value.span()),
            );
            self.temp_top = base;
        }
        Some(dst)
    }

    /// Lowers a collection native call: the receiver (if any) and the arguments into one window, then `CallNativeT`
    /// with the call's result type declared.
    fn lower_coll_native(
        &mut self,
        id: pura_ast::NodeId,
        native: pura_natives::Native,
        recv: Option<&Expr>,
        args: &[Expr],
        span: Span,
    ) -> Option<Reg> {
        // The native's index in the catalog the program was analysed against (a lowering failure if it has none).
        let index = self.model.native_index(native)?;
        let ret_ty = self.model.expr_type(id)?;
        if let (Some(op), Some(recv), [key]) = (
            self.coll_key_op(native, recv, args)
                .filter(|_| coll_key_enabled()),
            recv,
            args,
        ) {
            // Receiver-copy elision: the generic form's window `[base, base + 1]` and result register `base`; the key is
            // placed in `base + 1` exactly as the generic form places it; a temporary receiver is placed in `base`
            // (= `dst`, released by the result write as the generic one is); a local receiver is read in place, and
            // `CollKey` releases `base`'s previous content before its member operation (`exec::coll_key`), where the
            // generic receiver copy released it before the key's evaluation. Between those two points only the key is
            // evaluated, and every key `coll_key_op` admits (an `Int` expression accepted by `call_free`: `Int`
            // literals and names combined by unary `-` and `+ - * / %`) runs no Pura code, allocates nothing, writes
            // no local and checks no limit except the step budget (its steps are the generic form's). A step-budget
            // fault runs no cleanup (language reference §15.5), and a controlled panic (overflow, division by zero)
            // pops this frame, releasing every register, before any cleanup runs (`exec::drive_unwind`); so no Pura
            // code can run while the two forms' register states differ.
            let base = self.temp_top;
            self.temp_top = base + 2;
            self.bump_max();
            let r = self.lower_expr(recv)?;
            let coll = if r.0 < self.num_locals {
                r
            } else {
                self.move_into_local(Reg(base), r, recv.span());
                Reg(base)
            };
            self.temp_top = base + 2;
            let k = self.lower_expr(key)?;
            self.move_into_local(Reg(base + 1), k, key.span());
            self.temp_top = base;
            let dst = self.alloc_temp();
            let key = Reg(base + 1);
            self.emit(Instr::CollKey { op, dst, coll, key }, span);
            return Some(dst);
        }
        let ret = self.value_type_ref(ret_ty)?;
        let all: Vec<&Expr> = recv.into_iter().chain(args.iter()).collect();
        let argc = u16::try_from(all.len()).ok()?;
        let base = self.temp_top;
        for (i, a) in all.iter().enumerate() {
            self.temp_top = base + u32::from(argc);
            self.bump_max();
            let r = self.lower_expr(a)?;
            self.move_into_local(Reg(base + i as u32), r, a.span());
        }
        self.temp_top = base;
        let dst = self.alloc_temp();
        let at = self.emit(
            Instr::CallNativeT {
                native: NativeIdx(index),
                base: Reg(base),
                argc,
                dst,
                ret,
            },
            span,
        );
        self.note_dst_type(at, ret_ty);
        Some(dst)
    }

    /// Format 10: lowers `recv.contains_key(key)` (map), `recv.contains(key)`, `recv.insert(key)` and
    /// `recv.remove(key)` (set) to one `CollKey` reading both operands from their registers, **only** when the case is
    /// proven: the receiver's static type is a closed `Map<Int, _>` / `Set<Int>` and the key is an `Int` expression made
    /// only of literals, names and unary/binary operators (it can call nothing, so nothing can reassign the receiver
    /// between its evaluation and the operation, which the window copy would otherwise have isolated). Every other case
    /// returns `None` and keeps the generic `CallNativeT`.
    fn coll_key_op(
        &self,
        native: pura_natives::Native,
        recv: Option<&Expr>,
        args: &[Expr],
    ) -> Option<KeyOp> {
        use pura_natives::Native as N;
        let op = match native {
            N::MapContainsKey => KeyOp::MapContainsKey,
            N::SetContains => KeyOp::SetContains,
            N::SetInsert => KeyOp::SetInsert,
            N::SetRemove => KeyOp::SetRemove,
            N::ListPush => KeyOp::ListPush,
            _ => return None,
        };
        let (Some(recv), [key]) = (recv, args) else {
            return None;
        };
        let (kind, parts) = self.model.coll_parts(self.model.expr_type(recv.id())?)?;
        let want = if op.on_map() {
            pura_sema::CollKind::Map
        } else if op.on_list() {
            pura_sema::CollKind::List
        } else {
            pura_sema::CollKind::Set
        };
        // `List.push` of an inline scalar element (`Int`, `Float`, `Bool`): the pushed value placed in the
        // window's second register as the generic form places it, so no heap reference changes its release point.
        let elem_ok = if op.on_list() {
            matches!(parts.first(), Some(Ty::Int | Ty::Float | Ty::Bool))
        } else {
            parts.first() == Some(&Ty::Int)
        };
        if kind != want || !elem_ok || self.model.expr_type(key.id()).as_ref() != parts.first() {
            return None;
        }
        fn call_free(e: &Expr) -> bool {
            match e {
                Expr::Int { .. } | Expr::Bool { .. } | Expr::Name(_) => true,
                Expr::Unary { expr, .. } => call_free(expr),
                Expr::Binary { lhs, rhs, .. } => call_free(lhs) && call_free(rhs),
                _ => false,
            }
        }
        call_free(key).then_some(op)
    }

    /// Lowers a resolved collection operation at node `id` (a member call, an associated-function path or `weak`).
    fn lower_coll_op(
        &mut self,
        id: pura_ast::NodeId,
        op: CollOp,
        recv: Option<&Expr>,
        args: &[Expr],
        span: Span,
    ) -> Option<Reg> {
        match op {
            CollOp::Native(k) => self.lower_coll_native(id, k, recv, args, span),
            CollOp::Len => {
                let r = self.lower_expr(recv?)?;
                let dst = self.alloc_temp();
                self.emit(Instr::Len { dst, coll: r }, span);
                Some(dst)
            }
            CollOp::Upgrade => {
                let r = self.lower_expr(recv?)?;
                let ty = self.value_type_ref(self.model.expr_type(id)?)?;
                let dst = self.alloc_temp();
                self.emit(Instr::Upgrade { dst, src: r, ty }, span);
                Some(dst)
            }
            CollOp::MakeWeak => {
                let r = self.lower_expr(args.first()?)?;
                let dst = self.alloc_temp();
                self.emit(Instr::MakeWeak { dst, src: r }, span);
                Some(dst)
            }
            CollOp::New => {
                let ty = self.value_type_ref(self.model.expr_type(id)?)?;
                let dst = self.alloc_temp();
                self.emit(
                    Instr::CollNew {
                        dst,
                        ty,
                        reserve: 0,
                    },
                    span,
                );
                Some(dst)
            }
            CollOp::Of => {
                let ty = self.model.expr_type(id)?;
                self.lower_seq_construction(ty, args, span)
            }
        }
    }

    /// Lowers `receiver[index] = value`: receiver, index, value, then the write.
    fn lower_set_index(&mut self, target: &Expr, value: &Expr, span: Span) -> Option<()> {
        let Expr::Index { base, index, .. } = target else {
            return None;
        };
        // Format 12: the receiver's static type selects the typed write for a `Map<Int, V>` whose `V` is an inline
        // scalar (the verifier checks the same facts on the registers).
        let typed = if map_set_int_enabled() {
            self.model
                .expr_type(base.id())
                .and_then(|t| self.model.coll_parts(t))
                .and_then(|(kind, parts)| match (kind, parts.first(), parts.get(1)) {
                    (pura_sema::CollKind::Map, Some(Ty::Int), Some(Ty::Int)) => Some(PrimTy::Int),
                    (pura_sema::CollKind::Map, Some(Ty::Int), Some(Ty::Float)) => {
                        Some(PrimTy::Float)
                    }
                    (pura_sema::CollKind::Map, Some(Ty::Int), Some(Ty::Bool)) => Some(PrimTy::Bool),
                    (pura_sema::CollKind::Map, Some(Ty::Int), Some(Ty::Unit)) => Some(PrimTy::Unit),
                    _ => None,
                })
        } else {
            None
        };
        let rc = self.lower_expr(base)?;
        let rk = self.lower_expr(index)?;
        let rv = self.lower_expr(value)?;
        let instr = match typed {
            Some(val) => Instr::MapSetInt {
                map: rc,
                key: rk,
                src: rv,
                val,
            },
            None => Instr::IndexSet {
                coll: rc,
                key: rk,
                src: rv,
            },
        };
        self.emit(instr, span);
        Some(())
    }

    /// Lowers `e` into a register holding its value, or `None` if it uses a step-5 construct.
    fn lower_expr(&mut self, e: &Expr) -> Option<Reg> {
        if self.over_budget() {
            return None;
        }
        if matches!(e, Expr::Binary { .. } | Expr::Field { .. }) {
            return self.lower_spine(e);
        }
        match e {
            Expr::ListLit { id, elems, span } => {
                let ty = self.model.expr_type(*id)?;
                self.lower_seq_construction(ty, elems, *span)
            }
            Expr::MapLit { id, entries, span } => {
                let ty = self.model.expr_type(*id)?;
                self.lower_map_lit(ty, entries, *span)
            }
            Expr::Index {
                id,
                base,
                index,
                span,
            } => {
                let rc = self.lower_expr(base)?;
                let rk = self.lower_expr(index)?;
                let dst = self.alloc_temp();
                let at = self.emit(
                    Instr::IndexGet {
                        dst,
                        coll: rc,
                        key: rk,
                    },
                    *span,
                );
                if let Some(ty) = self.model.expr_type(*id) {
                    self.note_dst_type(at, ty);
                }
                Some(dst)
            }
            Expr::Apply {
                id,
                callee,
                args,
                span,
                ..
            } if self.model.coll_op(*id).is_some() => {
                let op = self.model.coll_op(*id)?;
                let Expr::Field { base, .. } = &**callee else {
                    return None;
                };
                self.lower_coll_op(*id, op, Some(base), args, *span)
            }
            Expr::Call { id, args, span, .. } | Expr::EnumCtor { id, args, span, .. }
                if self.model.coll_op(*id).is_some() =>
            {
                let op = self.model.coll_op(*id)?;
                self.lower_coll_op(*id, op, None, args, *span)
            }
            Expr::Int { value, span, .. } => self.load_const(Const::Int(*value), *span),
            Expr::Float { value, span, .. } => {
                self.load_const(Const::Float(FloatBits::from_f64(*value)), *span)
            }
            Expr::Bool { value, span, .. } => self.load_const(Const::Bool(*value), *span),
            Expr::Str { value, span, .. } => self.load_const(Const::Str(value.clone()), *span),
            Expr::Name(ident) => {
                // A3: the prelude constructor shorthand `None`.
                if self.model.is_prelude_ctor(ident.id) {
                    return self.lower_enum_ctor(ident.id, ident, &[], ident.span);
                }
                // A top-level function name in value position: its plain function value.
                if let Some(fv) = self.model.func_value(ident.id) {
                    return self.lower_func_value(fv.clone(), ident.span);
                }
                let sym = self.model.use_symbol(ident.id)?;
                if let Some(&idx) = self.upval_idx.get(&sym) {
                    // A captured `var` of an enclosing function: a copy of its current value, through the upvalue.
                    let dst = self.alloc_temp();
                    self.emit(Instr::GetUpval { dst, idx }, ident.span);
                    return Some(dst);
                }
                if let Some(&reg) = self.reg_of.get(&sym) {
                    if self.model.is_cell(sym) && !self.cells_direct {
                        // A captured `var` of this function in a statement that may call: a copy taken now.
                        let dst = self.alloc_temp();
                        self.emit(Instr::Move { dst, src: reg }, ident.span);
                        return Some(dst);
                    }
                    // A parameter or local binding (a captured `var` in a call-free statement included): its register.
                    Some(reg)
                } else {
                    // A constant (global or local): load its evaluated value at the use site.
                    let c = self.consts.get(sym)?.clone();
                    self.load_const(c, ident.span)
                }
            }
            Expr::Unary { op, expr, span, .. } => {
                let a = self.lower_expr(expr)?;
                let ty = self.model.expr_type(expr.id())?;
                let dst = self.alloc_temp();
                let instr = match (op, ty) {
                    (UnOp::Neg, Ty::Int) => Instr::NegInt { dst, a },
                    (UnOp::Neg, Ty::Float) => Instr::NegFloat { dst, a },
                    (UnOp::Not, Ty::Bool) => Instr::Not { dst, a },
                    // `~a` is `a ^ -1`: the constant `-1` is loaded after the operand (the operand is evaluated first,
                    // as for every unary operator), and the bit operation writes the result.
                    (UnOp::BitNot, Ty::Int) => {
                        let m = self.load_const(Const::Int(-1), *span)?;
                        Instr::IntBits {
                            op: IntBitsOp::Xor,
                            dst,
                            a,
                            b: m,
                        }
                    }
                    _ => return None,
                };
                self.emit(instr, *span);
                Some(dst)
            }
            Expr::Binary { .. } | Expr::Field { .. } => {
                unreachable!("binary and field chains are lowered by `lower_spine`")
            }
            Expr::Call {
                id,
                callee,
                args,
                span,
                ..
            } => {
                // A3: a prelude constructor shorthand (`Some(x)`, `Ok(x)`, `Err(e)`).
                if self.model.is_prelude_ctor(*id) {
                    return self.lower_enum_ctor(*id, callee, args, *span);
                }
                if matches!(self.model.call_target(*id), Some(Callable::Indirect)) {
                    // A named call through a local binding of a function type (lexical resolution): the
                    // callee is that binding's register.
                    let sym = self.model.use_symbol(callee.id)?;
                    let callee_reg = *self.reg_of.get(&sym)?;
                    self.lower_indirect_call(*id, callee_reg, args, *span)
                } else {
                    self.lower_call(*id, args, *span)
                }
            }
            Expr::Apply {
                id,
                callee,
                args,
                span,
                ..
            } if self.model.is_member_call(*id) => {
                // A user-declared method: a direct call whose first argument is the receiver, evaluated once,
                // before the arguments.
                let Expr::Field { base, .. } = &**callee else {
                    return None;
                };
                self.lower_call_with(*id, Some(base), args, *span)
            }
            Expr::Apply {
                id,
                callee,
                args,
                span,
                ..
            } => {
                // The callee expression is evaluated first, then the arguments, left to right.
                let callee_reg = self.lower_expr(callee)?;
                self.lower_indirect_call(*id, callee_reg, args, *span)
            }
            Expr::GenericName { id, span, .. } => {
                let fv = self.model.func_value(*id)?.clone();
                self.lower_func_value(fv, *span)
            }
            Expr::RecordLit {
                id, fields, span, ..
            } => self.lower_record_lit(*id, fields, *span),
            // A user-declared associated function `Type::name(args)`: a direct call.
            Expr::EnumCtor { id, args, span, .. } if self.model.is_assoc_call(*id) => {
                self.lower_call(*id, args, *span)
            }
            Expr::EnumCtor {
                id,
                variant,
                args,
                span,
                ..
            } => self.lower_enum_ctor(*id, variant, args, *span),
            Expr::Match {
                scrutinee,
                arms,
                span,
                ..
            } => self.lower_match(scrutinee, arms, *span),
            Expr::Try { id, expr, span } => self.lower_try(*id, expr, *span),
            Expr::Closure(c) => {
                self.lower_closure(c.id, c.name.as_ref(), &c.params, &c.body, c.span)
            }
        }
    }

    /// Lowers a closure literal: its body becomes a closure-body chunk (lowered by its own lowerer, numbered after
    /// the top-level functions), and the literal becomes a `MakeClosure` capturing, in slot order, the registers
    /// that hold the captured bindings here. Every evaluation creates a new instance.
    fn lower_closure(
        &mut self,
        id: pura_ast::NodeId,
        name: Option<&Ident>,
        params: &[pura_ast::Param],
        body: &Block,
        span: Span,
    ) -> Option<Reg> {
        self.lower_closure_value(id, name, params, ClosureBody::Block(body), span, false)
    }

    /// Lowers a closure literal (`MakeClosure` into a new register) or a `defer` body (`CleanupPushClosure`: the
    /// instance is built inside a new cleanup entry of the current frame and never exists in a register). The body is
    /// lowered once as a closure-body function.
    fn lower_closure_value(
        &mut self,
        id: pura_ast::NodeId,
        name: Option<&Ident>,
        params: &[pura_ast::Param],
        body: ClosureBody<'_>,
        span: Span,
        cleanup: bool,
    ) -> Option<Reg> {
        let info = self.model.closure(id)?.clone();
        for s in &info.captures {
            // Every capture is reachable here: an upvalue of this body, or a register of this function.
            if !self.upval_idx.contains_key(s) && !self.reg_of.contains_key(s) {
                return None;
            }
        }
        // A body already lowered (by the first lowering of a loop nest lowered again) is reused as it is.
        let reused = self
            .tm
            .closure_slots
            .borrow()
            .get(&id)
            .copied()
            .filter(|&k| matches!(self.tm.closure_chunks.borrow().get(k), Some(Some(_))));
        let slot = match reused {
            Some(k) => k,
            None => {
                let mut chunks = self.tm.closure_chunks.borrow_mut();
                chunks.push(None);
                self.tm
                    .closure_slots
                    .borrow_mut()
                    .insert(id, chunks.len() - 1);
                chunks.len() - 1
            }
        };
        let func = self
            .tm
            .closure_base
            .get()
            .checked_add(u32::try_from(slot).ok()?)?;
        // A closure in a generic function is generic over all of the enclosing function's type parameters (with
        // their bounds): its body is lowered once, in the enclosing scope's open tables, and each creation passes
        // the enclosing parameters through as its type arguments.
        if reused.is_none() {
            #[cfg(test)]
            CLOSURE_BODIES_LOWERED.with(|c| c.set(c.get() + 1));
            let before = Charges::of(self.tm);
            let lowered = {
                let mut lw = Lowerer::new(
                    self.model,
                    self.tm,
                    self.consts,
                    &mut *self.pool,
                    self.generic,
                );
                let r = lw.lower_closure_body(&info, name, params, body, span);
                for d in lw.diags.items() {
                    self.diags.push(d.clone());
                }
                r
            };
            self.closure_charges = self
                .closure_charges
                .plus(before.spent_until(Charges::of(self.tm)));
            let l = lowered?;
            if let Some(c) = self.tm.closure_chunks.borrow_mut().get_mut(slot) {
                *c = Some(l);
            }
        }
        let n_targs = self.generic.map_or(0, |d| d.params.len());
        let mut targs = Vec::with_capacity(n_targs);
        for k in 0..n_targs {
            targs.push(TypeExpr::Param(u16::try_from(k).ok()?));
        }
        // The capture operands: a captured `var` declared here is passed as its (open) upvalue, a captured `var` of an
        // enclosing function as the upvalue this body holds, anything else as its register (a copy of its value).
        let mut caps = Vec::with_capacity(info.captures.len());
        for s in &info.captures {
            if let Some(&idx) = self.upval_idx.get(s) {
                let t = self.alloc_temp();
                self.emit(Instr::GetCapture { dst: t, idx }, span);
                caps.push(t);
            } else if self.model.is_cell(*s) {
                let reg = self.cell_register(*s)?;
                let ty = self.cell_type_ref(self.model.symbol(*s).ty)?;
                let t = self.alloc_temp();
                self.emit(
                    Instr::UpvalOpen {
                        dst: t,
                        src: reg,
                        ty,
                    },
                    span,
                );
                caps.push(t);
            } else {
                caps.push(*self.reg_of.get(s)?);
            }
        }
        let dst = self.alloc_temp();
        if cleanup {
            self.emit(
                Instr::CleanupPushClosure {
                    func: FuncIdx(func),
                    targs,
                    caps,
                },
                span,
            );
        } else {
            self.emit(
                Instr::MakeClosure {
                    dst,
                    func: FuncIdx(func),
                    targs,
                    caps,
                },
                span,
            );
        }
        Some(dst)
    }

    /// Lowers a closure body: parameters in the first registers, then one local per captured binding, read from
    /// its capture slot on entry, and the literal's own name (if any) bound to the called instance.
    fn lower_closure_body(
        &mut self,
        info: &ClosureInfo,
        name: Option<&Ident>,
        params: &[pura_ast::Param],
        body: ClosureBody<'_>,
        span: Span,
    ) -> Option<LoweredFunction> {
        let body_span = match body {
            ClosureBody::Block(b) | ClosureBody::Defer(pura_ast::DeferBody::Block(b)) => b.span,
            ClosureBody::Defer(pura_ast::DeferBody::Expr(e)) => e.span(),
        };
        for (i, p) in params.iter().enumerate() {
            let sym = self.model.decl_symbol(p.name.id)?;
            self.reg_of.insert(sym, Reg(u32::try_from(i).ok()?));
        }
        self.num_locals = u32::try_from(params.len()).ok()?;
        self.temp_top = self.num_locals;
        self.max_reg = self.num_locals;
        for (i, s) in info.captures.iter().enumerate() {
            let idx = u16::try_from(i).ok()?;
            if self.model.is_cell(*s) {
                // A captured `var`: read and written through the upvalue in slot `idx`, never copied into a register.
                self.upval_idx.insert(*s, idx);
                continue;
            }
            let r = self.alloc_local();
            self.emit(Instr::GetCapture { dst: r, idx }, body_span);
            self.reg_of.insert(*s, r);
        }
        if let Some(s) = info.self_symbol {
            let r = self.alloc_local();
            self.emit(Instr::LoadSelf { dst: r }, body_span);
            self.reg_of.insert(s, r);
        }
        match body {
            ClosureBody::Block(b) | ClosureBody::Defer(pura_ast::DeferBody::Block(b)) => {
                self.reserve_cell_registers(&b.stmts, &[])?;
            }
            ClosureBody::Defer(pura_ast::DeferBody::Expr(e)) => {
                self.reserve_cell_registers(&[], &[e])?
            }
        }
        match body {
            ClosureBody::Block(b) | ClosureBody::Defer(pura_ast::DeferBody::Block(b)) => {
                self.lower_block(b)?;
                if self.falls_through() {
                    self.emit(Instr::Return { src: None }, body_span);
                }
            }
            // `defer expr`: the cleanup's result is the expression's value (`Unit` or `Result<Unit, Error>`).
            ClosureBody::Defer(pura_ast::DeferBody::Expr(e)) => {
                let r = self.lower_expr(e)?;
                self.emit(Instr::Return { src: Some(r) }, span);
            }
        }
        let open = self.open_apps();
        let mut params_ty = Vec::with_capacity(info.params.len());
        for &t in &info.params {
            params_ty.push(self.tm.ty_expr(t, open)?);
        }
        let ret_ty = self.tm.ty_expr(info.ret, open)?;
        let mut captures = Vec::with_capacity(info.captures.len());
        for s in &info.captures {
            // A celled `var` is captured as its cell (shared); anything else as a copy of its value.
            let kind = if self.model.is_cell(*s) {
                CaptureKind::Cell
            } else {
                CaptureKind::Value
            };
            captures.push(CaptureSlot {
                kind,
                ty: self.tm.ty_expr(self.model.symbol(*s).ty, open)?,
            });
        }
        let chunk = FunctionChunk {
            name: name.map_or_else(|| "closure".to_string(), |n| n.name.to_string()),
            arity: u16::try_from(params.len()).ok()?,
            num_registers: self.max_reg,
            kind: FunctionKind::ClosureBody,
            generic_params: self
                .generic
                .map_or_else(Vec::new, |d| d.params.iter().map(|c| caps_of(*c)).collect()),
            params_ty,
            ret_ty,
            type_exprs: std::mem::take(&mut self.type_exprs),
            captures,
            code: std::mem::take(&mut self.code),
        };
        Some((
            chunk,
            std::mem::take(&mut self.spans),
            std::mem::take(&mut self.scalar_dst),
        ))
    }

    /// Lowers an enum constructor `EnumName::Variant(args)` to `NewEnum`. The enum's type-def index comes
    /// from the resolved semantic type (the type-def section lists enums after records, so the index is
    /// `record_count + Ty::Enum(idx)`); the variant tag is the variant's position in declaration order.
    /// Arguments are evaluated left to right.
    fn lower_enum_ctor(
        &mut self,
        id: pura_ast::NodeId,
        variant: &Ident,
        args: &[Expr],
        span: Span,
    ) -> Option<Reg> {
        let ty = self.model.expr_type(id)?;
        let variant_tag = self.variant_tag(ty, &variant.name)?;
        // A closed enum names its canonical instance; an open application (inside a generic function) names
        // this function's open-table entry, resolved against the activation's type environment at runtime.
        let type_ref = self.construct_ref(ty)?;
        let mut arg_regs = Vec::with_capacity(args.len());
        for a in args {
            arg_regs.push(self.lower_expr(a)?);
        }
        let dst = self.alloc_temp();
        self.emit(
            Instr::NewEnum {
                dst,
                ty: type_ref,
                variant: variant_tag,
                arg_regs,
            },
            span,
        );
        Some(dst)
    }

    /// Lowers `expr?`. The operand (a prelude `Result` or `Option`) is evaluated once into a stable local. If its tag
    /// is the failure variant (`Err` / `None`), the enclosing function or closure returns its own return type's
    /// failure variant — `Err` with the operand's error payload, or `None` — built with `NewEnum` (the return type may
    /// differ from the operand's in the success type). Otherwise the expression is the success payload. Only existing
    /// instructions are used: `GetTag`, `IntCmp`, `JumpIfFalse`, `GetPayload`, `NewEnum`, `Return`.
    fn lower_try(&mut self, id: pura_ast::NodeId, inner: &Expr, span: Span) -> Option<Reg> {
        let op_ty = self.model.expr_type(inner.id())?;
        let ret_ty = self.model.try_return(id)?;
        let (ok_name, fail_name) = if self.variant_tag(op_ty, "Ok").is_some() {
            ("Ok", "Err")
        } else {
            ("Some", "None")
        };
        let ok_tag = self.variant_tag(op_ty, ok_name)?;
        let fail_tag = self.variant_tag(op_ty, fail_name)?;
        let ret_fail_tag = self.variant_tag(ret_ty, fail_name)?;
        let ret_ref = self.construct_ref(ret_ty)?;
        let v0 = self.lower_expr(inner)?;
        let v = self.alloc_local();
        self.emit(Instr::Move { dst: v, src: v0 }, span);
        // Not the failure variant → continue with the success payload.
        let to_success = self.emit_tag_test(v, fail_tag, span)?;
        let mut arg_regs = Vec::new();
        if fail_name == "Err" {
            let e = self.alloc_temp();
            self.emit(
                Instr::GetPayload {
                    dst: e,
                    src: v,
                    variant: fail_tag,
                    slot: 0,
                },
                span,
            );
            arg_regs.push(e);
        }
        let all: Vec<bool> = self.cleanup.iter().flatten().copied().collect();
        if !all.is_empty() && fail_name == "Err" && self.is_result_with_error(ret_ty) {
            // The propagated `Error` is in flight while every registered cleanup runs; the function returns `Err` of
            // it (with any cleanup failure appended).
            self.fn_ret = Some(ret_ty);
            self.emit_cleanup_exit(&all, 0, Some(arg_regs[0]), None, span)?;
        } else {
            let r = self.alloc_temp();
            self.emit(
                Instr::NewEnum {
                    dst: r,
                    ty: ret_ref,
                    variant: ret_fail_tag,
                    arg_regs,
                },
                span,
            );
            if all.is_empty() {
                self.emit(Instr::Return { src: Some(r) }, span);
            } else {
                self.emit_cleanup_exit(&all, 0, None, Some(r), span)?;
            }
        }
        let success = self.here();
        self.patch(to_success, success);
        let out = self.alloc_temp();
        self.emit(
            Instr::GetPayload {
                dst: out,
                src: v,
                variant: ok_tag,
                slot: 0,
            },
            span,
        );
        Some(out)
    }

    /// Lowers a `match` expression. The scrutinee is evaluated **once** into a stable local. Arms are
    /// tested in source order (first-match semantics): each non-final arm emits its pattern test, and on
    /// failure jumps to the next arm; on success it binds, evaluates its body into the shared `result`
    /// register, and jumps to the end. The final arm is emitted **without a test** — semantic analysis has
    /// proven the match exhaustive, so any value reaching the last arm must match it (first-match +
    /// exhaustiveness) — which both preserves first-match semantics and guarantees `result` is written on
    /// every path reaching the end (no uninitialized read, no trap opcode needed).
    fn lower_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], span: Span) -> Option<Reg> {
        if let Some(shape) = self.map_match_shape(scrutinee, arms) {
            return self.lower_map_match(&shape, span);
        }
        let scrut_ty = self.model.expr_type(scrutinee.id())?;
        // Evaluate the scrutinee once into a stable local (survives temp resets inside block arm bodies).
        let sv = self.lower_expr(scrutinee)?;
        let scrut = self.alloc_local();
        self.emit(
            Instr::Move {
                dst: scrut,
                src: sv,
            },
            span,
        );
        let result = self.alloc_local();
        let mut end_jumps: Vec<usize> = Vec::new();
        let n = arms.len();
        for (i, arm) in arms.iter().enumerate() {
            let saved_nl = self.num_locals;
            let saved_tt = self.temp_top;
            let is_last = i + 1 == n;
            let mut fail: Vec<usize> = Vec::new();
            if is_last {
                self.lower_pattern_bind(&arm.pattern, scrut, scrut_ty)?;
            } else {
                self.lower_pattern_test(&arm.pattern, scrut, scrut_ty, &mut fail)?;
            }
            self.lower_match_body(&arm.body, result)?;
            if !is_last {
                end_jumps.push(self.emit_jump(arm.span));
            }
            let next = self.here();
            for fj in fail {
                self.patch(fj, next);
            }
            // Free the arm's binding/payload locals for reuse by the next arm (scrut/result stay live).
            self.num_locals = saved_nl;
            self.temp_top = saved_tt;
        }
        let end = self.here();
        for ej in end_jumps {
            self.patch(ej, end);
        }
        Some(result)
    }

    /// Format 11: the map-match shape of `match scrutinee { arms }`, selected by static shape only, or `None`
    /// (the match keeps its generic lowering). Every condition is required:
    /// - the scrutinee is `recv.get(key)` / `recv.remove(key)` resolved to the catalog's `Map.get` / `Map.remove`;
    /// - `recv` is a name bound to a local register of this function (not a captured variable, a cell, a constant or a
    ///   function value), whose static type is a closed `Map<K, V>` with `V` an inline scalar (`Int`, `Float`, `Bool`,
    ///   `Unit`);
    /// - `key` can call nothing (literals, names and unary/binary operators: nothing can reassign the receiver between
    ///   its read and the operation) and creates no heap temporary (its type is `Int` or `Bool`, or it is a name read in
    ///   place);
    /// - exactly two arms: `Some(p)` with `p` a binding name or `_`, and `None` (or `_` after the `Some` arm), in either
    ///   order.
    ///
    /// Work: O(1) (two arms, a bounded key-expression walk).
    fn map_match_shape<'e>(
        &self,
        scrutinee: &'e Expr,
        arms: &'e [MatchArm],
    ) -> Option<MapMatchShape<'e>> {
        use pura_natives::Native as N;
        if !map_match_enabled() {
            return None;
        }
        let Expr::Apply {
            id, callee, args, ..
        } = scrutinee
        else {
            return None;
        };
        let op = match self.model.coll_op(*id)? {
            CollOp::Native(N::MapGet) => pura_bytecode::MapMatchOp::Get,
            CollOp::Native(N::MapRemove) => pura_bytecode::MapMatchOp::Remove,
            _ => return None,
        };
        let Expr::Field { base: recv, .. } = &**callee else {
            return None;
        };
        let [key] = args.as_slice() else {
            return None;
        };
        // The receiver: a local register read in place (exactly the registers `Expr::Name` lowers to without code).
        let Expr::Name(rid) = &**recv else {
            return None;
        };
        if self.model.is_prelude_ctor(rid.id) || self.model.func_value(rid.id).is_some() {
            return None;
        }
        let sym = self.model.use_symbol(rid.id)?;
        if self.upval_idx.contains_key(&sym) || self.model.is_cell(sym) {
            return None;
        }
        let reg = *self.reg_of.get(&sym)?;
        if reg.0 >= self.num_locals {
            return None;
        }
        let (kind, parts) = self.model.coll_parts(self.model.expr_type(recv.id())?)?;
        if kind != pura_sema::CollKind::Map {
            return None;
        }
        let val = match parts.get(1)? {
            Ty::Int => PrimTy::Int,
            Ty::Float => PrimTy::Float,
            Ty::Bool => PrimTy::Bool,
            Ty::Unit => PrimTy::Unit,
            _ => return None,
        };
        // The key: call-free, and no heap temporary.
        fn call_free(e: &Expr) -> bool {
            match e {
                Expr::Int { .. } | Expr::Bool { .. } | Expr::Name(_) => true,
                Expr::Unary { expr, .. } => call_free(expr),
                Expr::Binary { lhs, rhs, .. } => call_free(lhs) && call_free(rhs),
                _ => false,
            }
        }
        let key_ty = self.model.expr_type(key.id())?;
        let key_in_place = match key {
            Expr::Name(kid) => self.model.use_symbol(kid.id).is_some_and(|ks| {
                !self.upval_idx.contains_key(&ks)
                    && !self.model.is_cell(ks)
                    && self.reg_of.get(&ks).is_some_and(|r| r.0 < self.num_locals)
            }),
            _ => false,
        };
        if !call_free(key) || !(key_in_place || matches!(key_ty, Ty::Int | Ty::Bool)) {
            return None;
        }
        if parts.first() != Some(&key_ty) {
            return None;
        }
        // The arms.
        let opt_ty = self.model.expr_type(scrutinee.id())?;
        let some_tag = self.variant_tag(opt_ty, "Some")?;
        let none_tag = self.variant_tag(opt_ty, "None")?;
        let [a0, a1] = arms else {
            return None;
        };
        // `Some(p)`: the binding (or `None` for `_`); `Err(())` when the arm is not a `Some` arm of this shape.
        let some_of = |arm: &'e MatchArm| -> Result<Option<&'e Ident>, ()> {
            let (pid, subs) = match &arm.pattern {
                Pattern::Variant {
                    id, subpatterns, ..
                } => (*id, &subpatterns[..]),
                Pattern::QualifiedVariant(q) => (q.id, &q.subpatterns[..]),
                _ => return Err(()),
            };
            if self.model.pattern_variant_tag(pid) != Some(some_tag) {
                return Err(());
            }
            match subs {
                [Pattern::Wildcard { .. }] => Ok(None),
                [Pattern::Ident(b)]
                    if self.model.pattern_variant_tag(b.id).is_none()
                        && self.model.pattern_const(b.id).is_none() =>
                {
                    Ok(Some(b))
                }
                _ => Err(()),
            }
        };
        let is_none = |arm: &MatchArm, wildcard_ok: bool| match &arm.pattern {
            Pattern::Ident(i) => self.model.pattern_variant_tag(i.id) == Some(none_tag),
            Pattern::Variant {
                id, subpatterns, ..
            } => subpatterns.is_empty() && self.model.pattern_variant_tag(*id) == Some(none_tag),
            Pattern::QualifiedVariant(q) => {
                q.subpatterns.is_empty() && self.model.pattern_variant_tag(q.id) == Some(none_tag)
            }
            Pattern::Wildcard { .. } => wildcard_ok,
            _ => false,
        };
        let (some_arm, none_arm, binding) = if let Ok(b) = some_of(a0) {
            if !is_none(a1, true) {
                return None;
            }
            (a0, a1, b)
        } else if let (true, Ok(b)) = (is_none(a0, false), some_of(a1)) {
            (a1, a0, b)
        } else {
            return None;
        };
        Some(MapMatchShape {
            op,
            recv,
            key,
            some_arm,
            none_arm,
            binding,
            val,
        })
    }

    /// Format 11: lowers a selected map match ([`Self::map_match_shape`]) to one `MapMatch` reading the map's local
    /// register and the key in place, then the `Some` arm (binding its payload register), a jump to the end, and the
    /// `None` arm at the instruction's `none` target. Both arms write the shared `result` register, as in
    /// [`Self::lower_match`].
    fn lower_map_match(&mut self, shape: &MapMatchShape<'_>, span: Span) -> Option<Reg> {
        let map = self.lower_expr(shape.recv)?;
        let key = self.lower_expr(shape.key)?;
        let result = self.alloc_local();
        let saved_nl = self.num_locals;
        let saved_tt = self.temp_top;
        let dst = shape.binding.map(|b| {
            let d = self.alloc_local();
            self.bind_pattern_ident(b, d);
            d
        });
        let mm = self.emit(
            Instr::MapMatch {
                op: shape.op,
                map,
                key,
                dst,
                val: shape.val,
                none: CodeOffset(0),
            },
            span,
        );
        self.lower_match_body(&shape.some_arm.body, result)?;
        let to_end = self.emit_jump(shape.some_arm.span);
        self.num_locals = saved_nl;
        self.temp_top = saved_tt;
        let none = self.here();
        self.patch(mm, none);
        self.lower_match_body(&shape.none_arm.body, result)?;
        self.num_locals = saved_nl;
        self.temp_top = saved_tt;
        let end = self.here();
        self.patch(to_end, end);
        Some(result)
    }

    fn lower_match_body(&mut self, body: &MatchBody, result: Reg) -> Option<()> {
        match body {
            MatchBody::Expr(e) => {
                let r = self.lower_expr(e)?;
                self.emit(
                    Instr::Move {
                        dst: result,
                        src: r,
                    },
                    e.span(),
                );
            }
            MatchBody::Block(b) => {
                // A block arm yields `Unit` (no block-as-value in this batch).
                self.lower_block(b)?;
                let u = self.load_const(Const::Unit, b.span)?;
                self.emit(
                    Instr::Move {
                        dst: result,
                        src: u,
                    },
                    b.span,
                );
            }
        }
        Some(())
    }

    /// Emits a refutable test of `pat` against the value in `val` (of type `val_ty`): on a non-match it
    /// jumps (the jump's patch index is pushed to `fail`, to be patched to the next arm); on a match it
    /// binds any binding sub-patterns and falls through. Payload extraction (`GetPayload`) is emitted only
    /// after the variant-tag test, so it never runs on a value of the wrong variant (its runtime guard).
    fn lower_pattern_test(
        &mut self,
        pat: &Pattern,
        val: Reg,
        val_ty: Ty,
        fail: &mut Vec<usize>,
    ) -> Option<()> {
        match pat {
            Pattern::Wildcard { .. } => Some(()),
            Pattern::Ident(ident) => {
                if let Some(tag) = self.model.pattern_variant_tag(ident.id) {
                    let fj = self.emit_tag_test(val, tag, ident.span)?;
                    fail.push(fj);
                    Some(())
                } else if let Some(csym) = self.model.pattern_const(ident.id) {
                    let cval = self.consts.get(csym)?.clone();
                    let k = self.load_const(cval, ident.span)?;
                    let cond = self.emit_value_eq(val_ty, val, k, ident.span)?;
                    fail.push(self.emit_jump_if_false(cond, ident.span));
                    Some(())
                } else {
                    self.bind_pattern_ident(ident, val);
                    Some(())
                }
            }
            Pattern::Variant {
                id,
                subpatterns,
                span,
                ..
            } => self.lower_variant_pattern(val, val_ty, *id, subpatterns, *span, Some(fail)),
            // The qualifier was checked in semantic analysis: it lowers exactly as the unqualified form.
            Pattern::QualifiedVariant(q) => {
                self.lower_variant_pattern(val, val_ty, q.id, &q.subpatterns, q.span, Some(fail))
            }
            Pattern::Int { value, span } => {
                let k = self.load_const(Const::Int(*value), *span)?;
                let cond = self.emit_value_eq(val_ty, val, k, *span)?;
                fail.push(self.emit_jump_if_false(cond, *span));
                Some(())
            }
            Pattern::Bool { value, span } => {
                let k = self.load_const(Const::Bool(*value), *span)?;
                let cond = self.emit_value_eq(val_ty, val, k, *span)?;
                fail.push(self.emit_jump_if_false(cond, *span));
                Some(())
            }
            Pattern::Str { value, span } => {
                let k = self.load_const(Const::Str(value.clone()), *span)?;
                let cond = self.emit_value_eq(val_ty, val, k, *span)?;
                fail.push(self.emit_jump_if_false(cond, *span));
                Some(())
            }
            Pattern::Float { value, span } => {
                let k = self.load_const(Const::Float(FloatBits::from_f64(*value)), *span)?;
                let cond = self.emit_value_eq(val_ty, val, k, *span)?;
                fail.push(self.emit_jump_if_false(cond, *span));
                Some(())
            }
        }
    }

    /// Binds `pat` against `val` **without any test**, for the final (exhaustiveness-guaranteed) arm. Only
    /// binding patterns produce code (`GetPayload` for the payloads they reach); literal / variant-tag
    /// checks are omitted because the value is guaranteed to match.
    fn lower_pattern_bind(&mut self, pat: &Pattern, val: Reg, val_ty: Ty) -> Option<()> {
        match pat {
            Pattern::Wildcard { .. }
            | Pattern::Int { .. }
            | Pattern::Bool { .. }
            | Pattern::Str { .. }
            | Pattern::Float { .. } => Some(()),
            Pattern::Ident(ident) => {
                if self.model.pattern_variant_tag(ident.id).is_some()
                    || self.model.pattern_const(ident.id).is_some()
                {
                    Some(()) // a nullary variant or a constant binds nothing
                } else {
                    self.bind_pattern_ident(ident, val);
                    Some(())
                }
            }
            Pattern::Variant {
                id,
                subpatterns,
                span,
                ..
            } => self.lower_variant_pattern(val, val_ty, *id, subpatterns, *span, None),
            Pattern::QualifiedVariant(q) => {
                self.lower_variant_pattern(val, val_ty, q.id, &q.subpatterns, q.span, None)
            }
        }
    }

    /// Lowers a variant pattern (qualified or not) with node `id`. `fail` selects the mode, as for
    /// [`Self::lower_variant_subpatterns`]: `Some` → test the variant tag (jumping to the next arm on a mismatch),
    /// then the sub-patterns; `None` → the variant is guaranteed, so only the sub-patterns' bindings are lowered.
    fn lower_variant_pattern(
        &mut self,
        val: Reg,
        val_ty: Ty,
        id: pura_ast::NodeId,
        subpatterns: &[Pattern],
        span: Span,
        fail: Option<&mut Vec<usize>>,
    ) -> Option<()> {
        let tag = self.model.pattern_variant_tag(id)?;
        let fail = match fail {
            Some(fail) => {
                let fj = self.emit_tag_test(val, tag, span)?;
                fail.push(fj);
                Some(fail)
            }
            None => None,
        };
        let payload_tys = self.variant_payload_tys(val_ty, tag, id)?;
        self.lower_variant_subpatterns(val, tag, payload_tys, subpatterns, span, fail)
    }

    /// Extracts each payload of variant `tag` from `val` into a stable local and recurses into the
    /// sub-pattern. `fail` selects the mode: `Some` → refutable test (sub-patterns may jump to the next
    /// arm); `None` → irrefutable bind (final arm). Called only where `val`'s variant is `tag` (after the
    /// tag test, or guaranteed by exhaustiveness), so `GetPayload`'s runtime variant guard always holds.
    fn lower_variant_subpatterns(
        &mut self,
        val: Reg,
        tag: u16,
        payload_tys: Vec<Ty>,
        subpatterns: &[Pattern],
        span: Span,
        mut fail: Option<&mut Vec<usize>>,
    ) -> Option<()> {
        if payload_tys.len() < subpatterns.len() {
            return None;
        }
        for (i, sp) in subpatterns.iter().enumerate() {
            let pay = self.alloc_local();
            self.emit(
                Instr::GetPayload {
                    dst: pay,
                    src: val,
                    variant: tag,
                    slot: u16::try_from(i).ok()?,
                },
                span,
            );
            match &mut fail {
                Some(f) => self.lower_pattern_test(sp, pay, payload_tys[i], f)?,
                None => self.lower_pattern_bind(sp, pay, payload_tys[i])?,
            }
        }
        Some(())
    }

    /// The payload types of variant `tag` of the scrutinee type `val_ty` for the variant pattern `pattern`: over an open
    /// application (inside a generic body) the symbolic types semantic analysis recorded for this pattern; over a
    /// concrete enum they are substituted here.
    fn variant_payload_tys(
        &self,
        val_ty: Ty,
        tag: u16,
        pattern: pura_ast::NodeId,
    ) -> Option<Vec<Ty>> {
        match val_ty {
            Ty::OpenApp(_) => Some(self.model.open_pattern_payloads(pattern)?.to_vec()),
            _ => self.payload_tys(val_ty, tag),
        }
    }

    /// Binds a binding-pattern identifier to the register already holding its matched value. The value
    /// register is a stable local (the scrutinee local or a payload local), so the binding aliases it; the
    /// binding is immutable, so no copy is needed.
    fn bind_pattern_ident(&mut self, ident: &Ident, val: Reg) {
        if let Some(sym) = self.model.decl_symbol(ident.id) {
            self.reg_of.insert(sym, val);
        }
    }

    /// Emits `GetTag(val) == tag` and a `JumpIfFalse` on mismatch; returns the jump's patch index.
    fn emit_tag_test(&mut self, val: Reg, tag: u16, span: Span) -> Option<usize> {
        let tag_reg = self.alloc_temp();
        self.emit(
            Instr::GetTag {
                dst: tag_reg,
                src: val,
            },
            span,
        );
        let k = self.load_const(Const::Int(i64::from(tag)), span)?;
        let cond = self.alloc_temp();
        self.emit(
            Instr::IntCmp {
                op: CmpOp::Eq,
                dst: cond,
                a: tag_reg,
                b: k,
            },
            span,
        );
        Some(self.emit_jump_if_false(cond, span))
    }

    /// Emits a value-equality test for a primitive `ty`, returning the boolean result register. Literal
    /// and constant patterns only ever have primitive types (checked by sema), so a non-primitive type is
    /// an internal error (`None` → lowering failure).
    fn emit_value_eq(&mut self, ty: Ty, a: Reg, b: Reg, span: Span) -> Option<Reg> {
        let dst = self.alloc_temp();
        let instr = match ty {
            Ty::Int => Instr::IntCmp {
                op: CmpOp::Eq,
                dst,
                a,
                b,
            },
            Ty::Float => Instr::FloatCmp {
                op: CmpOp::Eq,
                dst,
                a,
                b,
            },
            Ty::Bool => Instr::BoolEq {
                ne: false,
                dst,
                a,
                b,
            },
            Ty::Str => Instr::StrEq {
                ne: false,
                dst,
                a,
                b,
            },
            _ => return None,
        };
        self.emit(instr, span);
        Some(dst)
    }

    /// Lowers a record literal to `NewRecord`. Field **values are evaluated in source (left-to-right)
    /// order** — the order the programmer wrote them — and only the *slots* are then arranged into
    /// declaration order so the object layout matches the type definition. (Evaluation order must not
    /// depend on the declaration order.) Sema has already checked that every declared field
    /// is present exactly once with the right type.
    fn lower_record_lit(
        &mut self,
        id: pura_ast::NodeId,
        fields: &[pura_ast::FieldInit],
        span: Span,
    ) -> Option<Reg> {
        let ty = self.model.expr_type(id)?;
        // Only the field count is used here (no field is named by the empty string).
        let field_count = self.record_field(ty, "")?.0;
        let type_ref = self.construct_ref(ty)?;
        // (1) Evaluate each field value in SOURCE order, capturing name → register.
        let mut evaluated: Vec<(String, Reg)> = Vec::with_capacity(fields.len());
        for fi in fields {
            let r = self.lower_expr(&fi.value)?;
            evaluated.push((fi.name.name.to_string(), r));
        }
        // (2) Arrange the registers into DECLARATION order for the record's slots.
        // The first value given for a field is the one used; every field needs one. (Analysis has rejected
        // unknown, repeated and missing fields; a literal it did not accept is not lowered.)
        let mut slots: Vec<Option<Reg>> = vec![None; field_count];
        for (name, r) in &evaluated {
            if let Some(Some(slot)) = self.record_field(ty, name)?.1.map(|i| slots.get_mut(i)) {
                slot.get_or_insert(*r);
            }
        }
        let field_regs = slots.into_iter().collect::<Option<Vec<Reg>>>()?;
        let dst = self.alloc_temp();
        self.emit(
            Instr::NewRecord {
                dst,
                // The canonical instance of a closed record type, or this function's open-table entry for
                // an open application (resolved against the activation's type environment at runtime).
                ty: type_ref,
                field_regs,
            },
            span,
        );
        Some(dst)
    }

    /// Lowers `target.field = value` with copy-on-write write-back along the field path.
    ///
    /// The new value is evaluated first (source order), then written into the lvalue. For a nested
    /// path `p.a.b = v`, the write propagates upward: `SetField` on each level copies that level
    /// (if shared) and the possibly-new object is written back into its own lvalue, so aliases of
    /// any outer object are left untouched. See [`Self::assign_into_lvalue`].
    fn lower_set_field(&mut self, target: &Expr, value: &Expr, span: Span) -> Option<()> {
        let value_reg = self.lower_expr(value)?;
        self.assign_into_lvalue(target, value_reg, span)
    }

    /// Writes `value_reg` into the lvalue `target`.
    ///
    /// - A leaf `Name` lvalue resolves to the variable's own register, so a redundant self-`Move`
    ///   is skipped; otherwise the value is moved into the variable's register.
    /// - A `Field` lvalue loads its base into a register, `SetField`s the resolved slot (which is
    ///   copy-on-write on that register), then recurses to write the possibly-new base back into
    ///   ITS lvalue. Recursion terminates at the leaf `Name`.
    fn assign_into_lvalue(&mut self, target: &Expr, value_reg: Reg, span: Span) -> Option<()> {
        // The field path, from the outermost link to the innermost (the path may be arbitrarily long).
        let mut links: Vec<(&Expr, &Ident, Span)> = Vec::new();
        let mut root = target;
        while let Expr::Field {
            base, field, span, ..
        } = root
        {
            links.push((base, field, *span));
            root = base;
        }
        links.reverse();
        let Expr::Name(ident) = root else {
            return None;
        };
        // Each prefix of the path is loaded once, outermost first, into its own register (`bases[i]` holds the value
        // the `i`-th link reads its field from). The prefixes are only read before any of them is written: the writes
        // below go to these registers (copy-on-write) and reach the variable only at the end.
        let mut bases: Vec<Reg> = Vec::with_capacity(links.len());
        if let Some(&(first, ..)) = links.first() {
            bases.push(self.lower_expr(first)?);
        }
        for k in 1..links.len() {
            let (base, field, link_span) = links[k - 1];
            let src = bases[k - 1];
            bases.push(self.lower_field(base, src, field, link_span, None)?);
        }
        // Written back innermost first: each link's field takes the (possibly new) value below it.
        let mut value_reg = value_reg;
        for (k, &(base, field, _)) in links.iter().enumerate().rev() {
            let slot = self.field_slot(self.model.expr_type(base.id())?, &field.name)?;
            self.emit(
                Instr::SetField {
                    target: bases[k],
                    field_idx: slot,
                    value: value_reg,
                },
                span,
            );
            value_reg = bases[k];
        }
        // The (possibly new) root value goes back into the variable.
        let sym = self.model.use_symbol(ident.id)?;
        if let Some(&idx) = self.upval_idx.get(&sym) {
            // The new value of a captured `var` of an enclosing function (its updated copy, for a field path) is stored
            // back through the upvalue.
            self.emit(
                Instr::SetUpval {
                    idx,
                    src: value_reg,
                },
                span,
            );
            return Some(());
        }
        let dst = *self.reg_of.get(&sym)?;
        if dst != value_reg {
            self.emit(
                Instr::Move {
                    dst,
                    src: value_reg,
                },
                span,
            );
        }
        Some(())
    }

    /// Lowers field access to `GetField`, resolving the field name to its declared slot index.
    /// Lowers a left spine of binary operators and field accesses (`a + b + …`, `r.a.b…`), which may be
    /// arbitrarily long, **iteratively**. The emitted code and register allocation are exactly those of the
    /// recursive definition: descending the spine, each `&&`/`||` allocates its result register before its left
    /// operand is lowered (as the recursive form did); then the innermost operand is lowered, and each link is
    /// completed bottom-up — its right operand (lowered after the left one) or its field.
    fn lower_spine(&mut self, top: &Expr) -> Option<Reg> {
        let mut spine: Vec<(&Expr, Option<Reg>)> = Vec::new();
        let mut cur = top;
        loop {
            match cur {
                Expr::Binary { op, lhs, .. } => {
                    let dst = matches!(op, BinOp::And | BinOp::Or).then(|| self.alloc_temp());
                    spine.push((cur, dst));
                    cur = lhs;
                }
                Expr::Field { base, .. } => {
                    spine.push((cur, None));
                    cur = base;
                }
                _ => break,
            }
        }
        // In a spine without `&&`/`||` (whose result registers are reserved while descending), each link's result
        // reuses the first temporary of the spine: once a link has its operands, every temporary allocated for them is
        // dead, and its instruction reads its operands before it writes its result.
        let reuse = spine
            .iter()
            .all(|(_, d)| d.is_none())
            .then_some(self.temp_top);
        let mut reg = self.lower_expr(cur)?;
        for &(node, dst) in spine.iter().rev() {
            if self.over_budget() {
                return None;
            }
            reg = match (node, dst) {
                (Expr::Binary { op, rhs, span, .. }, Some(dst)) => {
                    self.lower_short_circuit(*op, dst, reg, rhs, *span)?
                }
                (
                    Expr::Binary {
                        op, lhs, rhs, span, ..
                    },
                    None,
                ) => self.lower_binary(*op, lhs, reg, rhs, *span, reuse)?,
                (
                    Expr::Field {
                        base, field, span, ..
                    },
                    _,
                ) => self.lower_field(base, reg, field, *span, reuse)?,
                _ => unreachable!("only binary and field links are collected"),
            };
        }
        Some(reg)
    }

    /// Completes a (non-logical) binary operator whose left operand `lhs` is already in register `a`: lowers the
    /// right operand, then the operator.
    fn lower_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        a: Reg,
        rhs: &Expr,
        span: Span,
        reuse: Option<u32>,
    ) -> Option<Reg> {
        let b = self.lower_expr(rhs)?;
        self.release_temps_to(reuse);
        let lty = self.model.expr_type(lhs.id())?;
        // `Unit` equality (`Unit` is Equatable). Both operands were evaluated
        // above, preserving evaluation order and side effects; the single `Unit` value makes the
        // result constant (`()==()` → true, `()!=()` → false), so load it directly — there is no
        // `Unit` comparison opcode and none is needed.
        if matches!(op, BinOp::Eq | BinOp::Ne) && lty == Ty::Unit {
            let _ = (a, b);
            return self.load_const(Const::Bool(matches!(op, BinOp::Eq)), span);
        }
        let dst = self.alloc_temp();
        let instr = self.binary_instr(op, lty, dst, a, b)?;
        self.emit(instr, span);
        Some(dst)
    }

    /// Lowers field access to `GetField` on the already-lowered base in `src`, resolving the field name to its
    /// declared slot index.
    fn lower_field(
        &mut self,
        base: &Expr,
        src: Reg,
        field: &Ident,
        span: Span,
        reuse: Option<u32>,
    ) -> Option<Reg> {
        let slot = self.field_slot(self.model.expr_type(base.id())?, &field.name)?;
        self.release_temps_to(reuse);
        let dst = self.alloc_temp();
        self.emit(
            Instr::GetField {
                dst,
                src,
                field_idx: slot,
            },
            span,
        );
        Some(dst)
    }

    /// Lowers `&&`/`||` with **effective** short-circuit: the right operand is evaluated only on the
    /// path where it is needed, left to right. The result is a `Bool` in `dst`.
    ///
    /// `a && b` = if `a` then `b` else `false`; `a || b` = if `a` then `true` else `b`.
    ///
    /// `dst` was allocated, and the left operand lowered into `la`, by [`Self::lower_spine`].
    fn lower_short_circuit(
        &mut self,
        op: BinOp,
        dst: Reg,
        la: Reg,
        rhs: &Expr,
        span: Span,
    ) -> Option<Reg> {
        // The branch and the result Moves are synthetic: attribute them to the whole `&&`/`||`
        // expression span.
        let jf = self.emit_jump_if_false(la, span);
        match op {
            BinOp::And => {
                // Fall-through (la true): result = rhs.
                let rb = self.lower_expr(rhs)?;
                self.emit(Instr::Move { dst, src: rb }, span);
                let jend = self.emit_jump(span);
                // jf target (la false): result = false (= la).
                let false_case = self.here();
                self.patch(jf, false_case);
                self.emit(Instr::Move { dst, src: la }, span);
                let end = self.here();
                self.patch(jend, end);
            }
            BinOp::Or => {
                // Fall-through (la true): result = true (= la).
                self.emit(Instr::Move { dst, src: la }, span);
                let jend = self.emit_jump(span);
                // jf target (la false): result = rhs.
                let eval_rhs = self.here();
                self.patch(jf, eval_rhs);
                let rb = self.lower_expr(rhs)?;
                self.emit(Instr::Move { dst, src: rb }, span);
                let end = self.here();
                self.patch(jend, end);
            }
            _ => unreachable!("lower_short_circuit on a non-logical operator"),
        }
        Some(dst)
    }

    /// Lowers a call. Arguments are evaluated left to right into consecutive registers
    /// `[base, base + argc)` (the calling convention); evaluating one argument (including a nested
    /// call) never clobbers an already-filled argument slot, because argument evaluation uses
    /// registers above the argument block. The result is written to `base` (redirected by `move_into_local` when the call
    /// result is assigned directly to a local or is an argument of an enclosing call). The callee identity
    /// comes from the semantic model (`Func` vs `Native`) — no re-resolution.
    fn lower_call(&mut self, call_id: pura_ast::NodeId, args: &[Expr], span: Span) -> Option<Reg> {
        self.lower_call_with(call_id, None, args, span)
    }

    /// Lowers a direct call. With a `receiver` (a user-declared method call), the receiver is the call's first
    /// argument: it is evaluated once, into the first window slot, before the arguments.
    fn lower_call_with(
        &mut self,
        call_id: pura_ast::NodeId,
        receiver: Option<&Expr>,
        args: &[Expr],
        span: Span,
    ) -> Option<Reg> {
        // A generic call carries its resolved callee and type arguments (in this function's scope); any other
        // call resolves to a non-generic function or a native.
        let target = match self.model.generic_call(call_id) {
            Some(res) => {
                let mut targs = Vec::with_capacity(res.type_args.len());
                for t in &res.type_args {
                    targs.push(self.tm.ty_expr(*t, self.open_apps())?);
                }
                CallTarget::Generic(self.tm.funcs.checked_add(res.func.0)?, targs)
            }
            None => match self.model.call_target(call_id)? {
                Callable::Func(fid) => CallTarget::Func(fid.0),
                Callable::Native(nid) => CallTarget::Native(nid.0),
                // Lowered by `lower_indirect_call`; never routed here.
                Callable::Indirect => return None,
            },
        };
        // Controlled limit (not a silent truncation): the calling convention encodes the argument
        // count in a u16. A call exceeding that is reported, failing this function's lowering.
        let all = args.len().saturating_add(usize::from(receiver.is_some()));
        if all > u16::MAX as usize {
            let diag_span = args.first().map_or(span, Expr::span);
            self.diags.push(Diagnostic::error(
                Category::Semantic,
                codes::LOWERING_FAILED,
                "too many call arguments (exceeds the bytecode argument-count limit)",
                diag_span,
            ));
            return None;
        }
        let argc = all as u32;
        let base = self.temp_top;
        for (i, arg) in receiver.into_iter().chain(args.iter()).enumerate() {
            // Argument evaluation uses registers above the [base, base+argc) block, so earlier
            // arguments and nested-call arguments stay intact.
            self.temp_top = base + argc;
            self.bump_max();
            let r = self.lower_expr(arg)?;
            // The argument is written into its window slot: directly by the instruction that computed it when that
            // is possible (see `move_into_local`; the slot is above every live local and below the temporaries the
            // argument used), otherwise by a copy attributed to the argument expression.
            self.move_into_local(Reg(base + i as u32), r, arg.span());
        }
        // The result occupies `base` (arguments are consumed by the call).
        self.temp_top = base;
        let dst = self.alloc_temp();
        let instr = match target {
            CallTarget::Func(f) => Instr::Call {
                func: FuncIdx(f),
                base: Reg(base),
                argc: u16::try_from(argc).ok()?,
                dst,
                targs: Vec::new(),
            },
            CallTarget::Generic(f, targs) => Instr::Call {
                func: FuncIdx(f),
                base: Reg(base),
                argc: u16::try_from(argc).ok()?,
                dst,
                targs,
            },
            CallTarget::Native(n) => {
                let native = self.model.native(pura_sema::NativeId(n))?.native;
                match native.signature().call_form() {
                    pura_natives::CallForm::Plain => Instr::CallNative {
                        native: NativeIdx(n),
                        base: Reg(base),
                        argc: u16::try_from(argc).ok()?,
                        dst,
                    },
                    // A composite result: the typed native call, with the call's result type declared (the verifier
                    // checks it against the native's signature).
                    pura_natives::CallForm::Typed => {
                        let ret_ty = self.model.expr_type(call_id)?;
                        let ret = self.value_type_ref(ret_ty)?;
                        let at = self.emit(
                            Instr::CallNativeT {
                                native: NativeIdx(n),
                                base: Reg(base),
                                argc: u16::try_from(argc).ok()?,
                                dst,
                                ret,
                            },
                            span,
                        );
                        self.note_dst_type(at, ret_ty);
                        return Some(dst);
                    }
                }
            }
        };
        // The call instruction is attributed to the whole call expression.
        self.emit(instr, span);
        Some(dst)
    }

    /// Lowers a function-value expression to `MakeFunc`: a non-generic function, or a generic function with its
    /// explicit type arguments (expanded in this function's scope).
    fn lower_func_value(&mut self, fv: FuncValueRef, span: Span) -> Option<Reg> {
        let (func, targs) = match fv {
            FuncValueRef::Plain(fid) => (fid.0, Vec::new()),
            FuncValueRef::Generic(g, tys) => {
                let mut targs = Vec::with_capacity(tys.len());
                for t in &tys {
                    targs.push(self.tm.ty_expr(*t, self.open_apps())?);
                }
                (self.tm.funcs.checked_add(g.0)?, targs)
            }
        };
        let dst = self.alloc_temp();
        self.emit(
            Instr::MakeFunc {
                dst,
                func: FuncIdx(func),
                targs,
            },
            span,
        );
        Some(dst)
    }

    /// Lowers a call through the function value in `callee` to `CallIndirect`: the arguments are evaluated
    /// left to right into the window `[base, base + argc)` above every live register (so the callee register is
    /// preserved), and the result lands in `base` (the call-window convention).
    ///
    /// The call expression's static type (the callee's result type) is recorded as rule-I6 evidence for the result
    /// register (`note_dst_type`).
    fn lower_indirect_call(
        &mut self,
        id: pura_ast::NodeId,
        callee: Reg,
        args: &[Expr],
        span: Span,
    ) -> Option<Reg> {
        if args.len() > u16::MAX as usize {
            let diag_span = args.first().map_or(span, Expr::span);
            self.diags.push(Diagnostic::error(
                Category::Semantic,
                codes::LOWERING_FAILED,
                "too many call arguments (exceeds the bytecode argument-count limit)",
                diag_span,
            ));
            return None;
        }
        let argc = args.len() as u32;
        let base = self.temp_top;
        for (i, arg) in args.iter().enumerate() {
            self.temp_top = base + argc;
            self.bump_max();
            let r = self.lower_expr(arg)?;
            self.move_into_local(Reg(base + i as u32), r, arg.span());
        }
        self.temp_top = base;
        let dst = self.alloc_temp();
        let at = self.emit(
            Instr::CallIndirect {
                base: Reg(base),
                argc: u16::try_from(argc).ok()?,
                callee,
            },
            span,
        );
        if let Some(ty) = self.model.expr_type(id) {
            self.note_dst_type(at, ty);
        }
        Some(dst)
    }

    fn load_const(&mut self, c: Const, span: Span) -> Option<Reg> {
        if let Some(&(_, r)) = self.hoisted.iter().rev().find(|(h, _)| *h == c) {
            return Some(r);
        }
        let k = self.pool.intern(c);
        let dst = self.alloc_temp();
        self.emit(Instr::LoadConst { dst, k }, span);
        Some(dst)
    }

    fn binary_instr(&self, op: BinOp, lty: Ty, dst: Reg, a: Reg, b: Reg) -> Option<Instr> {
        let instr = match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let nb = num_op(op);
                match lty {
                    Ty::Int => Instr::IntArith { op: nb, dst, a, b },
                    Ty::Float => Instr::FloatArith { op: nb, dst, a, b },
                    _ => return None,
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let c = cmp_op(op);
                match lty {
                    Ty::Int => Instr::IntCmp { op: c, dst, a, b },
                    Ty::Float => Instr::FloatCmp { op: c, dst, a, b },
                    // Ordering on `String` (lexicographic by Unicode scalar value) and on a `Comparable`
                    // type parameter: the value-polymorphic ordering opcode, which defines both.
                    Ty::Str | Ty::Param(_) => Instr::ValueCmp { op: c, dst, a, b },
                    _ => return None,
                }
            }
            BinOp::Eq | BinOp::Ne => {
                let ne = op == BinOp::Ne;
                let cmp = if ne { CmpOp::Ne } else { CmpOp::Eq };
                match lty {
                    Ty::Int => Instr::IntCmp { op: cmp, dst, a, b },
                    Ty::Float => Instr::FloatCmp { op: cmp, dst, a, b },
                    Ty::Bool => Instr::BoolEq { ne, dst, a, b },
                    Ty::Str => Instr::StrEq { ne, dst, a, b },
                    // A5: collections (structural, metered) and weak references (identity) compare through the
                    // value-polymorphic opcode, which the verifier admits for them.
                    Ty::Instance(_) if self.model.coll_parts(lty).is_some() => {
                        Instr::ValueEq { ne, dst, a, b }
                    }
                    // Composite structural equality (A1.2): the fallible, resource-bounded engine —
                    // for a concrete composite, generic instances included.
                    Ty::Record(_) | Ty::Enum(_) | Ty::Instance(_) => {
                        Instr::CompositeEq { ne, dst, a, b }
                    }
                    // Equality on a type parameter or an open application: value-polymorphic equality. On a
                    // function type: value identity, through the same value-polymorphic opcode.
                    // Function values (closed or open types) compare by identity; parameters and open applications by
                    // their run-time types.
                    Ty::Param(_) | Ty::OpenApp(_) | Ty::Func(_) | Ty::OpenFunc(_) => {
                        Instr::ValueEq { ne, dst, a, b }
                    }
                    // An opaque value type declared `Equatable`: the value-polymorphic opcode (the verifier checks the
                    // declared capability; the analyser refused the comparison of a type that does not declare it).
                    Ty::Opaque(_) => Instr::ValueEq { ne, dst, a, b },
                    _ => return None,
                }
            }
            BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::UShr => match lty {
                Ty::Int => Instr::IntBits {
                    op: crate::bits_op(op),
                    dst,
                    a,
                    b,
                },
                _ => return None,
            },
            BinOp::And | BinOp::Or => return None,
        };
        Some(instr)
    }
}

/// The most constants loaded before one loop.
const MAX_LOOP_CONSTANTS: usize = 8;

#[cfg(test)]
thread_local! {
    /// How many closure (and `defer`) bodies were lowered (tests check that none is lowered twice).
    static CLOSURE_BODIES_LOWERED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// How many loop nests were lowered a second time.
    static NESTS_LOWERED_AGAIN: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The register count up to which a loop nest may need more registers because of its loaded constants: a nest that
/// would push the function's register count past both this and what the function needed before it is lowered again
/// without them. So loading constants never makes a function need more than `max(HOIST_FRAME_GUARD, the registers it
/// needs without them)`: a frame limit of at least this many registers never refuses a function because of it.
const HOIST_FRAME_GUARD: u32 = 256;

/// The lowering state a loop nest may be lowered again from: everything the nest's lowering changes, except the
/// caches it fills (constant pool, type tables), which the second lowering finds filled with the same entries.
struct LoweringMark {
    code: usize,
    end_label: Option<usize>,
    label_at: Option<usize>,
    num_locals: u32,
    temp_top: u32,
    max_reg: u32,
    hoisted: usize,
    diags: usize,
    type_exprs: usize,
    charges: Charges,
    work_used: u64,
    closure_charges: Charges,
}

impl LoweringMark {
    fn take(lw: &Lowerer<'_>) -> Self {
        LoweringMark {
            code: lw.code.len(),
            end_label: lw.end_label,
            label_at: lw.label_at.get(),
            num_locals: lw.num_locals,
            temp_top: lw.temp_top,
            max_reg: lw.max_reg,
            hoisted: lw.hoisted.len(),
            diags: lw.diags.len(),
            type_exprs: lw.type_exprs.len(),
            charges: Charges::of(lw.tm),
            work_used: lw.tm.work_used.get(),
            closure_charges: lw.closure_charges,
        }
    }

    /// Discards everything this function's lowering did since the mark was taken — its code and spans, its
    /// registers, the open and cell type entries it added, and the instructions, type-expression nodes and L7 work
    /// they were charged — so the second lowering is charged exactly as a first one. The closure bodies lowered since
    /// are kept, with their charges: the second lowering reuses them (each body is lowered once).
    fn restore(self, lw: &mut Lowerer<'_>) {
        let kept = lw.closure_charges;
        let kept = Charges {
            instrs: kept.instrs.saturating_sub(self.closure_charges.instrs),
            nodes: kept.nodes.saturating_sub(self.closure_charges.nodes),
            work: kept.work.saturating_sub(self.closure_charges.work),
        };
        lw.code.truncate(self.code);
        lw.spans.truncate(self.code);
        lw.scalar_dst.truncate(self.code);
        lw.end_label = self.end_label;
        lw.label_at.set(self.label_at);
        lw.num_locals = self.num_locals;
        lw.temp_top = self.temp_top;
        lw.max_reg = self.max_reg;
        lw.hoisted.truncate(self.hoisted);
        lw.type_exprs.truncate(self.type_exprs);
        let entries = u32::try_from(self.type_exprs).unwrap_or(u32::MAX);
        lw.open_slots.retain(|_, e| *e < entries);
        lw.cell_slots.retain(|_, e| *e < entries);
        lw.tm
            .remaining_instrs
            .set(self.charges.instrs.saturating_sub(kept.instrs));
        lw.tm
            .remaining_nodes
            .set(self.charges.nodes.saturating_sub(kept.nodes));
        lw.tm
            .remaining_work
            .set(self.charges.work.saturating_sub(kept.work));
        lw.tm
            .work_used
            .set(self.work_used.saturating_add(kept.work));
    }
}

/// The distinct scalar constants (`Int`, `Float`, `Bool` literals) a `while` loop's condition and body use, in order of
/// first use, at most [`MAX_LOOP_CONSTANTS`]. Nested loops are not searched (they load their own) and neither are
/// closures (their bodies are other functions). The walk uses an explicit stack: expressions may be deeply nested.
/// The declaring identifiers (`NodeId`s) of every `var` binding and `for` binding declared in `stmts` and `exprs`,
/// nested blocks included, **excluding** the bodies of closure literals and `defer`s (other functions), in source
/// order. Iterative (a deep nest never recurses). Exhaustive over statements and expressions on purpose: a new form
/// does not compile until it is classified here.
/// Format v9: whether no call can run while the statement's own expressions are evaluated (nested blocks are separate
/// statements). Conservative: a call or application anywhere in them, a `match` with a block arm, or a `return` (its
/// cleanups run after the value is computed) is not call-free. Closure literals are not entered (creating a closure does
/// not run it). Iterative.
fn stmt_call_free(st: &Stmt, model: &SemanticModel) -> bool {
    let roots: Vec<&Expr> = match st {
        Stmt::Binding { init, .. } => vec![init],
        Stmt::Assign { value, .. } => vec![value],
        Stmt::SetField { target, value, .. } | Stmt::SetIndex { target, value, .. } => {
            vec![target, value]
        }
        Stmt::Expr(e) => vec![e],
        Stmt::If { cond, .. } | Stmt::While { cond, .. } => vec![cond],
        Stmt::For(f) => vec![&f.iterable],
        Stmt::Using(u) => vec![&u.init],
        Stmt::Return { .. } => return false,
        Stmt::Defer(_) | Stmt::Const(_) | Stmt::Break { .. } | Stmt::Continue { .. } => {
            return true
        }
    };
    let mut stack = roots;
    while let Some(e) = stack.pop() {
        match e {
            Expr::Call { .. } | Expr::Apply { .. } => return false,
            // A user-declared associated function `Type::name(args)` is a call.
            Expr::EnumCtor { id, .. } if model.is_assoc_call(*id) => return false,
            Expr::Unary { expr, .. } | Expr::Try { expr, .. } => stack.push(expr),
            Expr::Binary { lhs, rhs, .. } => {
                stack.push(lhs);
                stack.push(rhs);
            }
            Expr::Field { base, .. } => stack.push(base),
            Expr::EnumCtor { args, .. } => stack.extend(args.iter()),
            Expr::RecordLit { fields, .. } => stack.extend(fields.iter().map(|f| &f.value)),
            Expr::ListLit { elems, .. } => stack.extend(elems.iter()),
            Expr::MapLit { entries, .. } => {
                for en in entries.iter() {
                    stack.push(&en.key);
                    stack.push(&en.value);
                }
            }
            Expr::Index { base, index, .. } => {
                stack.push(base);
                stack.push(index);
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                stack.push(scrutinee);
                for a in arms {
                    match &a.body {
                        pura_ast::MatchBody::Expr(x) => stack.push(x),
                        pura_ast::MatchBody::Block(_) => return false,
                    }
                }
            }
            Expr::Closure(_)
            | Expr::Int { .. }
            | Expr::Float { .. }
            | Expr::Bool { .. }
            | Expr::Str { .. }
            | Expr::Name(_)
            | Expr::GenericName { .. } => {}
        }
    }
    true
}

fn declared_var_nodes(stmts: &[Stmt], exprs: &[&Expr]) -> Vec<pura_ast::NodeId> {
    enum Node<'a> {
        E(&'a Expr),
        S(&'a Stmt),
        B(&'a Block),
    }
    let mut out = Vec::new();
    let mut stack: Vec<Node<'_>> = Vec::new();
    stack.extend(exprs.iter().rev().map(|e| Node::E(e)));
    stack.extend(stmts.iter().rev().map(Node::S));
    while let Some(n) = stack.pop() {
        match n {
            Node::B(b) => stack.extend(b.stmts.iter().rev().map(Node::S)),
            Node::S(st) => match st {
                Stmt::Binding {
                    mutable,
                    name,
                    init,
                    ..
                } => {
                    if *mutable {
                        out.push(name.id);
                    }
                    stack.push(Node::E(init));
                }
                Stmt::Assign { value, .. } => stack.push(Node::E(value)),
                Stmt::SetField { target, value, .. } | Stmt::SetIndex { target, value, .. } => {
                    stack.push(Node::E(value));
                    stack.push(Node::E(target));
                }
                Stmt::If {
                    cond,
                    then_block,
                    else_branch,
                    ..
                } => {
                    if let Some(e) = else_branch {
                        match &**e {
                            pura_ast::ElseBranch::Block(b) => stack.push(Node::B(b)),
                            pura_ast::ElseBranch::If(s) => stack.push(Node::S(s)),
                        }
                    }
                    stack.push(Node::B(then_block));
                    stack.push(Node::E(cond));
                }
                Stmt::While { cond, body, .. } => {
                    stack.push(Node::B(body));
                    stack.push(Node::E(cond));
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        stack.push(Node::E(v));
                    }
                }
                Stmt::Expr(e) => stack.push(Node::E(e)),
                Stmt::Using(u) => {
                    stack.push(Node::B(&u.body));
                    stack.push(Node::E(&u.init));
                }
                Stmt::For(f) => {
                    out.push(f.first.id);
                    if let Some(s) = &f.second {
                        out.push(s.id);
                    }
                    stack.push(Node::B(&f.body));
                    stack.push(Node::E(&f.iterable));
                }
                // A `defer` body is a closure body (another function); constants, `break` and `continue` declare
                // nothing.
                Stmt::Defer(_) | Stmt::Const(_) | Stmt::Break { .. } | Stmt::Continue { .. } => {}
            },
            Node::E(e) => match e {
                Expr::Unary { expr, .. } | Expr::Try { expr, .. } => stack.push(Node::E(expr)),
                Expr::Binary { lhs, rhs, .. } => {
                    stack.push(Node::E(rhs));
                    stack.push(Node::E(lhs));
                }
                Expr::Field { base, .. } => stack.push(Node::E(base)),
                Expr::Call { args, .. } | Expr::EnumCtor { args, .. } => {
                    stack.extend(args.iter().rev().map(Node::E));
                }
                Expr::Apply { callee, args, .. } => {
                    stack.extend(args.iter().rev().map(Node::E));
                    stack.push(Node::E(callee));
                }
                Expr::RecordLit { fields, .. } => {
                    stack.extend(fields.iter().rev().map(|f| Node::E(&f.value)));
                }
                Expr::ListLit { elems, .. } => stack.extend(elems.iter().rev().map(Node::E)),
                Expr::MapLit { entries, .. } => {
                    for en in entries.iter().rev() {
                        stack.push(Node::E(&en.value));
                        stack.push(Node::E(&en.key));
                    }
                }
                Expr::Index { base, index, .. } => {
                    stack.push(Node::E(index));
                    stack.push(Node::E(base));
                }
                Expr::Match {
                    scrutinee, arms, ..
                } => {
                    for a in arms.iter().rev() {
                        match &a.body {
                            pura_ast::MatchBody::Expr(x) => stack.push(Node::E(x)),
                            pura_ast::MatchBody::Block(b) => stack.push(Node::B(b)),
                        }
                    }
                    stack.push(Node::E(scrutinee));
                }
                // A closure literal is another function; the rest have no sub-expression.
                Expr::Closure(_)
                | Expr::Int { .. }
                | Expr::Float { .. }
                | Expr::Bool { .. }
                | Expr::Str { .. }
                | Expr::Name(_)
                | Expr::GenericName { .. } => {}
            },
        }
    }
    out
}

fn loop_constants(cond: &Expr, body: &Block) -> Vec<Const> {
    enum Node<'a> {
        E(&'a Expr),
        S(&'a Stmt),
        B(&'a Block),
    }
    let mut found: Vec<Const> = Vec::new();
    let mut stack = vec![Node::B(body), Node::E(cond)];
    while let Some(n) = stack.pop() {
        if found.len() == MAX_LOOP_CONSTANTS {
            break;
        }
        match n {
            Node::B(b) => stack.extend(b.stmts.iter().rev().map(Node::S)),
            Node::S(st) => match st {
                Stmt::Binding { init, .. } => stack.push(Node::E(init)),
                Stmt::Assign { value, .. } => stack.push(Node::E(value)),
                Stmt::SetField { target, value, .. } => {
                    stack.push(Node::E(value));
                    stack.push(Node::E(target));
                }
                Stmt::If {
                    cond,
                    then_block,
                    else_branch,
                    ..
                } => {
                    if let Some(e) = else_branch {
                        match &**e {
                            pura_ast::ElseBranch::Block(b) => stack.push(Node::B(b)),
                            pura_ast::ElseBranch::If(s) => stack.push(Node::S(s)),
                        }
                    }
                    stack.push(Node::B(then_block));
                    stack.push(Node::E(cond));
                }
                Stmt::Return { value: Some(v), .. } => stack.push(Node::E(v)),
                Stmt::Expr(e) => stack.push(Node::E(e)),
                Stmt::SetIndex { target, value, .. } => {
                    stack.push(Node::E(value));
                    stack.push(Node::E(target));
                }
                // Nested loops load their own constants; the others hold no expression evaluated here.
                _ => {}
            },
            Node::E(e) => {
                let c = match e {
                    Expr::Int { value, .. } => Some(Const::Int(*value)),
                    Expr::Float { value, .. } => Some(Const::Float(FloatBits::from_f64(*value))),
                    Expr::Bool { value, .. } => Some(Const::Bool(*value)),
                    _ => None,
                };
                if let Some(c) = c {
                    if !found.contains(&c) {
                        found.push(c);
                    }
                    continue;
                }
                match e {
                    Expr::Unary { expr, .. } | Expr::Try { expr, .. } => stack.push(Node::E(expr)),
                    Expr::Binary { lhs, rhs, .. } => {
                        stack.push(Node::E(rhs));
                        stack.push(Node::E(lhs));
                    }
                    Expr::Field { base, .. } => stack.push(Node::E(base)),
                    Expr::Call { args, .. } | Expr::EnumCtor { args, .. } => {
                        stack.extend(args.iter().rev().map(Node::E));
                    }
                    Expr::Apply { callee, args, .. } => {
                        stack.extend(args.iter().rev().map(Node::E));
                        stack.push(Node::E(callee));
                    }
                    Expr::RecordLit { fields, .. } => {
                        stack.extend(fields.iter().rev().map(|f| Node::E(&f.value)));
                    }
                    Expr::ListLit { elems, .. } => stack.extend(elems.iter().rev().map(Node::E)),
                    Expr::MapLit { entries, .. } => {
                        for en in entries.iter().rev() {
                            stack.push(Node::E(&en.value));
                            stack.push(Node::E(&en.key));
                        }
                    }
                    Expr::Index { base, index, .. } => {
                        stack.push(Node::E(index));
                        stack.push(Node::E(base));
                    }
                    Expr::Match {
                        scrutinee, arms, ..
                    } => {
                        for a in arms.iter().rev() {
                            match &a.body {
                                pura_ast::MatchBody::Expr(x) => stack.push(Node::E(x)),
                                pura_ast::MatchBody::Block(b) => stack.push(Node::B(b)),
                            }
                        }
                        stack.push(Node::E(scrutinee));
                    }
                    // Closures are other functions; names, strings and generic names are not scalar literals.
                    _ => {}
                }
            }
        }
    }
    found
}

/// Whether the copy of `src` into `dst` at position `here` may be replaced by redirecting the previous instruction's
/// result: `src` must be a temporary (not a local, whose value may be needed again), and no jump may reach `here` —
/// neither a forward jump patched to it (`end_label`) nor a backward target taken at it (`label_at`) — or the value
/// would also come from another path that the redirection would skip. (The lowering does not currently produce a
/// redirectable write followed by such a join; the check keeps the rewrite sound whatever the surrounding code.)
fn may_redirect(
    src: Reg,
    dst: Reg,
    num_locals: u32,
    here: usize,
    end_label: Option<usize>,
    label_at: Option<usize>,
) -> bool {
    src != dst && src.0 >= num_locals && end_label != Some(here) && label_at != Some(here)
}

/// The result register of an instruction whose result may be redirected to another register: it writes exactly that
/// register, only when it succeeds, after reading all its operands (so the new destination may be one of them).
fn retargetable_dst(instr: &mut Instr) -> Option<&mut Reg> {
    match instr {
        Instr::LoadConst { dst, .. }
        | Instr::IntArith { dst, .. }
        // Format 13: reads both operands, then writes `dst` only on success (the VM's `IntBits` arm).
        | Instr::IntBits { dst, .. }
        | Instr::FloatArith { dst, .. }
        | Instr::NegInt { dst, .. }
        | Instr::NegFloat { dst, .. }
        | Instr::Not { dst, .. }
        | Instr::IntCmp { dst, .. }
        | Instr::FloatCmp { dst, .. }
        | Instr::BoolEq { dst, .. }
        | Instr::StrEq { dst, .. }
        | Instr::ValueEq { dst, .. }
        | Instr::ValueCmp { dst, .. }
        | Instr::CompositeEq { dst, .. }
        | Instr::GetField { dst, .. }
        | Instr::GetTag { dst, .. }
        | Instr::GetPayload { dst, .. } => Some(dst),
        _ => None,
    }
}

/// The result register of a direct or native call, which may be redirected to another register like the instructions of
/// [`retargetable_dst`]: the call reads its whole argument window when it starts (the callee receives copies) and writes
/// its result register only when it returns successfully, after its frame is gone, so the new destination may even be
/// one of the argument registers, and a failed call leaves it unchanged. (`CallIndirect` has no separate result
/// register in the format: its result is written to its window base.)
fn call_result_dst(instr: &mut Instr) -> Option<&mut Reg> {
    match instr {
        Instr::Call { dst, .. } | Instr::CallNative { dst, .. } => Some(dst),
        _ => None,
    }
}

/// [`retargetable_dst`] or [`call_result_dst`].
fn redirectable_dst(instr: &mut Instr) -> Option<&mut Reg> {
    if matches!(instr, Instr::Call { .. } | Instr::CallNative { .. }) {
        call_result_dst(instr)
    } else {
        retargetable_dst(instr)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pura_bytecode::{FuncIdx, NumBinOp};

    fn lower(src: &str) -> LowerResult {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "parse errors");
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        assert!(!consts.diagnostics.has_errors(), "const-eval errors");
        lower_module(&parsed.program, &model, &consts, "t.pr")
    }

    #[test]
    fn lowers_arithmetic_binding() {
        let r = lower("fn main() { let x = 1 + 2 }");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert_eq!(f.name, "main");
        assert!(f.code.iter().any(|i| matches!(
            i,
            Instr::IntArith {
                op: NumBinOp::Add,
                ..
            }
        )));
        assert!(matches!(f.code.last(), Some(Instr::Return { src: None })));
        // 1 and 2 are interned.
        assert!(r.module.consts.len() >= 2);
    }

    #[test]
    fn unit_equality_lowers_to_a_constant_bool() {
        // `() == ()` lowers end-to-end (no E0026): both operands are evaluated (the two calls to `u`),
        // then the constant result is loaded — there is no Unit comparison opcode.
        let r = lower("fn u() {}\nfn main() { let b = u() == u(); }");
        assert!(
            !r.diagnostics.has_errors(),
            "unexpected: {:?}",
            r.diagnostics
        );
        let main = (0..)
            .map_while(|i| r.module.function(FuncIdx(i)))
            .find(|f| f.name == "main")
            .expect("main");
        // Both operands evaluated: two calls to `u`.
        assert_eq!(
            main.code
                .iter()
                .filter(|i| matches!(i, Instr::Call { .. }))
                .count(),
            2,
            "both Unit operands must be evaluated (side effects preserved): {:?}",
            main.code
        );
        // Result is a loaded constant, not a comparison opcode.
        assert!(
            main.code
                .iter()
                .any(|i| matches!(i, Instr::LoadConst { .. })),
            "Unit `==` loads a constant Bool: {:?}",
            main.code
        );
    }

    #[test]
    fn generic_instance_signature_and_field_access_lower() {
        // A concrete generic instance in a non-generic signature, and a field read through it. (Before
        // generic lowering existed this program failed closed with E0026; it now lowers completely.)
        let r =
            lower("record Box<T> { v: T }\nfn f(b: Box<Int>) -> Int { return b.v }\nfn main() {}");
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        // No non-generic composite: `Box` is type definition 0, with one unconstrained parameter.
        assert!(matches!(
            &r.module.type_defs[0],
            pura_bytecode::TypeDef::Record { params, fields, .. }
                if params == &vec![CapabilityBits::empty()] && fields[0].1 == TypeExpr::Param(0)
        ));
        // The model's concrete instance `Box<Int>` is serialized as instance 0.
        assert_eq!(
            r.module.closed,
            vec![ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![ClosedArg::Prim(PrimTy::Int)],
            })]
        );
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert_eq!(
            f.params_ty,
            vec![TypeExpr::App {
                base: 0,
                args: vec![TypeExpr::Prim(PrimTy::Int)],
            }]
        );
        assert!(f
            .code
            .iter()
            .any(|i| matches!(i, Instr::GetField { field_idx: 0, .. })));
    }

    #[test]
    fn generic_function_call_lowers_with_type_arguments() {
        // A generic function is emitted once (after the non-generic functions) with its bounds; its `==` on a
        // type parameter is value-polymorphic; the call carries the resolved type argument. (Previously E0026.)
        let r = lower(
            "fn u() {}\nfn eq<T: Equatable>(a: T, b: T) -> Bool { return a == b }\n\
             fn main() { let r = eq::<Unit>(u(), u()) }",
        );
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        // Non-generic `u` (0) and `main` (1), then generic `eq` (2).
        let eq = r.module.function(FuncIdx(2)).unwrap();
        assert_eq!(eq.name, "eq");
        assert_eq!(eq.generic_params, vec![CapabilityBits::EQUATABLE]);
        assert_eq!(eq.params_ty, vec![TypeExpr::Param(0), TypeExpr::Param(0)]);
        assert!(eq
            .code
            .iter()
            .any(|i| matches!(i, Instr::ValueEq { ne: false, .. })));
        let main = r.module.function(FuncIdx(1)).unwrap();
        assert!(main.code.iter().any(|i| matches!(
            i,
            Instr::Call { func: FuncIdx(2), targs, .. } if targs == &vec![TypeExpr::Prim(PrimTy::Unit)]
        )));
    }

    /// The lowered function named `name`.
    fn func_named<'m>(r: &'m LowerResult, name: &str) -> &'m FunctionChunk {
        r.module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("no function `{name}`"))
    }

    #[test]
    fn generic_function_body_is_emitted_once_for_all_instantiations() {
        // The subject is the generic call itself: lower without the evaluated inlining (-g would inline the closed
        // scalar site). Thread-local switch, restored at the end.
        crate::inline::set_inlining_for_tests(false);
        // Three instantiations of `id` share ONE body (no per-instantiation copies); each call carries its own
        // resolved type argument.
        let r = lower(
            "record Box<T> { v: T }\nfn id<T>(x: T) -> T { return x }\n\
             fn main() { let a = id::<Int>(1)\nlet b = id::<String>(\"s\")\nlet c = id::<Box<Int>>(Box::<Int> { v: 2 }) }",
        );
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        assert_eq!(
            r.module.functions.iter().filter(|f| f.name == "id").count(),
            1
        );
        let id_idx = r
            .module
            .functions
            .iter()
            .position(|f| f.name == "id")
            .unwrap() as u32;
        let targs: Vec<Vec<TypeExpr>> = func_named(&r, "main")
            .code
            .iter()
            .filter_map(|i| match i {
                Instr::Call { func, targs, .. } if func.0 == id_idx => Some(targs.clone()),
                _ => None,
            })
            .collect();
        let int = TypeExpr::Prim(PrimTy::Int);
        assert_eq!(
            targs,
            vec![
                vec![int.clone()],
                vec![TypeExpr::Prim(PrimTy::Str)],
                vec![TypeExpr::App {
                    base: 0,
                    args: vec![int]
                }],
            ]
        );
        crate::inline::set_inlining_for_tests(true);
    }

    #[test]
    fn concrete_instances_keep_the_models_identity_and_stay_canonical() {
        // One non-generic record (`R`, definition 0), then generic `Pair` (definition 1). The model's instances
        // `Pair<Int, String>` and `Pair<String, Int>` are distinct; naming the first twice interns it once.
        let src = "record R { x: Int }\nrecord Pair<A, B> { a: A, b: B }\n\
                   fn f(p: Pair<Int, String>, q: Pair<String, Int>, s: Pair<Int, String>) {}\nfn main() {}";
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        let r = lower_module(&parsed.program, &model, &consts, "t.pr");
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        assert_eq!(model.instances().len(), 2);
        // Instance table: `App(R, [])`, then the model's instance i at id 1 + i, same base and arguments.
        assert_eq!(r.module.closed.len(), 3);
        assert_eq!(
            r.module.closed[0],
            ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![]
            })
        );
        for (i, d) in model.instances().iter().enumerate() {
            let e = r.module.closed[1 + i]
                .as_instance()
                .expect("an instance entry");
            assert_eq!(e.base, 1, "generic base Pair is definition 1");
            let expect: Vec<ClosedArg> = d
                .args
                .iter()
                .map(|a| ClosedArg::Prim(prim_of(*a).expect("primitive arguments")))
                .collect();
            assert_eq!(e.args, expect);
        }
        assert_ne!(r.module.closed[1], r.module.closed[2]);
        // The signature's first and third parameters denote the same canonical type.
        let f = func_named(&r, "f");
        assert_eq!(f.params_ty[0], f.params_ty[2]);
        assert_ne!(f.params_ty[0], f.params_ty[1]);
    }

    #[test]
    fn bounds_are_lowered_capability_for_capability() {
        let r = lower(
            "record Key<T: Hashable> { k: T }\nfn f<A: Comparable, B: Printable>(a: A, b: B) {}\n\
             fn g<C: Equatable>(c: C) {}\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        assert!(matches!(
            &r.module.type_defs[0],
            pura_bytecode::TypeDef::Record { params, .. } if params == &vec![CapabilityBits::HASHABLE]
        ));
        assert_eq!(
            func_named(&r, "f").generic_params,
            vec![CapabilityBits::COMPARABLE, CapabilityBits::PRINTABLE]
        );
        assert_eq!(
            func_named(&r, "g").generic_params,
            vec![CapabilityBits::EQUATABLE]
        );
        // A combined bound maps to the union of its capabilities.
        let r = lower("fn h<T: Equatable + Printable>(t: T) {}\nfn main() {}");
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        assert_eq!(
            func_named(&r, "h").generic_params,
            vec![CapabilityBits(
                CapabilityBits::EQUATABLE.0 | CapabilityBits::PRINTABLE.0
            )]
        );
    }

    #[test]
    fn open_and_closed_constructions_in_a_generic_body() {
        // Inside `mk<T>`, `Box<Int>` is closed (its canonical instance) and `Box<T>` is open (an entry of
        // mk's own open table, resolved at runtime against the activation's type environment).
        let r = lower(
            "record Box<T> { v: T }\nfn mk<T>(x: T) -> Box<T> { let c: Box<Int> = Box::<Int> { v: 1 }\nreturn Box::<T> { v: x } }\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        let mk = func_named(&r, "mk");
        assert_eq!(
            mk.type_exprs,
            vec![TypeExpr::App {
                base: 0,
                args: vec![TypeExpr::Param(0)]
            }]
        );
        let refs: Vec<TypeRef> = mk
            .code
            .iter()
            .filter_map(|i| match i {
                Instr::NewRecord { ty, .. } => Some(*ty),
                _ => None,
            })
            .collect();
        // `Box<Int>` is the model's only instance: id 0 (there are no non-generic definitions).
        assert_eq!(refs, vec![TypeRef::Instance(0), TypeRef::Open(0)]);
    }

    #[test]
    fn string_ordering_lowers_to_value_cmp() {
        // `String` is in the Comparable domain: ordering two strings lowers to `ValueCmp` (lexicographic by
        // Unicode scalar value); equality keeps `StrEq`; `Int` ordering keeps `IntCmp`.
        let r = lower(
            "fn f(a: String, b: String) -> Bool { let x = a < b\nlet y = a >= b\nreturn a == b }\n\
             fn g(a: Int, b: Int) -> Bool { return a < b }\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        let f = &func_named(&r, "f").code;
        assert!(f
            .iter()
            .any(|i| matches!(i, Instr::ValueCmp { op: CmpOp::Lt, .. })));
        assert!(f
            .iter()
            .any(|i| matches!(i, Instr::ValueCmp { op: CmpOp::Ge, .. })));
        assert!(f
            .iter()
            .any(|i| matches!(i, Instr::StrEq { ne: false, .. })));
        let g = &func_named(&r, "g").code;
        assert!(g
            .iter()
            .any(|i| matches!(i, Instr::IntCmp { op: CmpOp::Lt, .. })));
        assert!(!g.iter().any(|i| matches!(i, Instr::ValueCmp { .. })));
    }

    #[test]
    fn operators_on_type_parameters_are_value_polymorphic() {
        let r = lower(
            "record Box<T> { v: T }\n\
             fn ops<T: Equatable + Comparable>(a: T, b: T) -> Bool { let x = a == b\nlet y = a != b\nlet z = a < b\nreturn a >= b }\n\
             fn boxes<T: Equatable>(p: Box<T>, q: Box<T>) -> Bool { return p == q }\n\
             fn concrete(p: Box<Int>, q: Box<Int>) -> Bool { return p == q }\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
        let ops = &func_named(&r, "ops").code;
        assert_eq!(
            ops.iter()
                .filter(|i| matches!(i, Instr::ValueEq { .. }))
                .count(),
            2
        );
        assert!(ops
            .iter()
            .any(|i| matches!(i, Instr::ValueCmp { op: CmpOp::Lt, .. })));
        assert!(ops
            .iter()
            .any(|i| matches!(i, Instr::ValueCmp { op: CmpOp::Ge, .. })));
        assert!(func_named(&r, "boxes")
            .code
            .iter()
            .any(|i| matches!(i, Instr::ValueEq { .. })));
        assert!(func_named(&r, "concrete")
            .code
            .iter()
            .any(|i| matches!(i, Instr::CompositeEq { .. })));
    }

    #[test]
    fn params_occupy_leading_registers_and_return_value() {
        let r = lower("fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() {}");
        assert!(!r.diagnostics.has_errors());
        let add = r.module.function(FuncIdx(0)).unwrap();
        assert_eq!(add.arity, 2);
        // a=Reg0, b=Reg1 read directly; result returned.
        assert!(add.code.iter().any(|i| matches!(
            i,
            Instr::IntArith {
                a: Reg(0),
                b: Reg(1),
                ..
            }
        )));
        assert!(matches!(
            add.code.last(),
            Some(Instr::Return { src: Some(_) })
        ));
    }

    #[test]
    fn global_const_reference_is_loaded_from_pool() {
        let r = lower("const K = 5\nfn main() { let x = K }");
        assert!(!r.diagnostics.has_errors());
        assert!(r.module.consts.entries().contains(&Const::Int(5)));
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f.code.iter().any(|i| matches!(i, Instr::LoadConst { .. })));
    }

    #[test]
    fn comparison_and_string_equality_select_typed_opcodes() {
        let r = lower(
            "fn main() {\n  let a = 1 < 2\n  let b = \"x\" == \"y\"\n  let c = true == false\n}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f.code.iter().any(|i| matches!(i, Instr::IntCmp { .. })));
        assert!(f.code.iter().any(|i| matches!(i, Instr::StrEq { .. })));
        assert!(f.code.iter().any(|i| matches!(i, Instr::BoolEq { .. })));
    }

    #[test]
    fn a_value_computed_by_one_instruction_is_written_into_the_binding_directly() {
        // `var a = 1; a = 2`: each constant is loaded straight into `a`'s register; no copy is needed.
        let r = lower("fn main() {\n  var a = 1\n  a = 2\n}");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        let loads: Vec<Reg> = f
            .code
            .iter()
            .filter_map(|i| match i {
                Instr::LoadConst { dst, .. } => Some(*dst),
                _ => None,
            })
            .collect();
        assert_eq!(loads, vec![Reg(0), Reg(0)], "code: {:?}", f.code);
        assert!(
            !f.code.iter().any(|i| matches!(i, Instr::Move { .. })),
            "code: {:?}",
            f.code
        );
    }

    #[test]
    fn a_loop_loads_its_scalar_constants_once_before_it() {
        // The loop body (from the loop's condition to its back edge) loads no constant: `3`, `7` and `1` are loaded
        // before the loop. With ten distinct constants (`2`, `10` … `80`, `1`, in order of first use), the first eight
        // are loaded before the loop and `80` and `1` stay in the body.
        let body_loads = |src: &str| {
            let r = lower(src);
            assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
            let code = &r.module.function(FuncIdx(0)).unwrap().code;
            let back = code
                .iter()
                .rposition(|i| matches!(i, Instr::Jump { .. }))
                .expect("a back edge");
            let Instr::Jump { target } = code[back] else {
                unreachable!()
            };
            code[target.0 as usize..back]
                .iter()
                .filter(|i| matches!(i, Instr::LoadConst { .. }))
                .count()
        };
        assert_eq!(
            body_loads("fn main() {\n  var i = 0\n  var s = 0\n  while i < 3 {\n    s = s + i % 7\n    i = i + 1\n  }\n  print(s)\n}"),
            0
        );
        assert_eq!(
            body_loads("fn main() {\n  var i = 0\n  var s = 0\n  while i < 2 {\n    s = s + 10 + 20 + 30 + 40 + 50 + 60 + 70 + 80\n    i = i + 1\n  }\n  print(s)\n}"),
            2
        );
    }

    #[test]
    fn a_copy_is_redirected_only_from_a_temporary_at_a_point_no_jump_reaches() {
        let (t, x) = (Reg(5), Reg(1));
        assert!(may_redirect(t, x, 3, 10, None, None));
        assert!(may_redirect(t, x, 3, 10, Some(9), Some(4)));
        // A forward jump patched to this point, or a backward target taken here: the value also comes from elsewhere.
        assert!(!may_redirect(t, x, 3, 10, Some(10), None));
        assert!(!may_redirect(t, x, 3, 10, None, Some(10)));
        // A local (its value may be read again) or a self-copy.
        assert!(!may_redirect(Reg(2), x, 3, 10, None, None));
        assert!(!may_redirect(x, x, 3, 10, None, None));
        // The first temporary is a temporary.
        assert!(may_redirect(Reg(3), x, 3, 10, None, None));
    }

    /// Format 13: a bit operation writes the binding directly (no copy), also when the binding is an operand.
    #[test]
    fn a_bit_operation_result_is_written_directly_into_its_binding() {
        let r = lower("fn f(a: Int, b: Int) -> Int {\n  var x = a & b\n  x = x << b\n  return x\n}\nfn main() {\n  print(f(6, 3))\n}");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert_eq!(f.name, "f");
        assert!(
            matches!(
                f.code[..],
                [
                    Instr::IntBits {
                        dst: Reg(2),
                        a: Reg(0),
                        b: Reg(1),
                        ..
                    },
                    Instr::IntBits {
                        dst: Reg(2),
                        a: Reg(2),
                        b: Reg(1),
                        ..
                    },
                    Instr::Return { src: Some(Reg(2)) },
                ]
            ),
            "code: {:?}",
            f.code
        );
    }

    #[test]
    fn a_value_reaching_the_assignment_from_several_paths_is_still_copied() {
        // `b = b && c`: the result is written on two paths that join just before the assignment, so the copy stays
        // (redirecting one path's write would skip the other).
        let r = lower("fn main() {\n  var b = true\n  let c = false\n  b = b && c\n  print(b)\n}");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            f.code
                .iter()
                .any(|i| matches!(i, Instr::Move { dst: Reg(0), .. })),
            "code: {:?}",
            f.code
        );
    }

    #[test]
    fn field_assignment_lowers_to_single_setfield_writing_the_binding() {
        // `var p = Point{..}; p.x = 50` — a direct field write is one COW `SetField` on the
        // binding's own register; the leaf write-back is the identity register, so no self-`Move`.
        let r = lower(
            "record Point { x: Int, y: Int }\nfn main() {\n  var p = Point { x: 10, y: 20 }\n  p.x = 50\n}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        let setfields: Vec<_> = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::SetField { .. }))
            .collect();
        assert_eq!(setfields.len(), 1, "code: {:?}", f.code);
        assert!(
            matches!(setfields[0], Instr::SetField { field_idx: 0, .. }),
            "slot of `x` is 0: {:?}",
            setfields[0]
        );
    }

    #[test]
    fn nested_field_assignment_lowers_to_setfield_writeback_chain() {
        // `o.inner.v = 99` propagates copy-on-write upward: load `o.inner` (GetField), `SetField`
        // its `v`, then `SetField` the (possibly new) inner back into `o` — two writes, no stray
        // `Move` of the inner over the outer binding.
        let r = lower(
            "record Inner { v: Int }\nrecord Outer { inner: Inner }\nfn main() {\n  var o = Outer { inner: Inner { v: 1 } }\n  o.inner.v = 99\n}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        let setfields = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::SetField { .. }))
            .count();
        assert_eq!(
            setfields, 2,
            "write-back chain is two SetFields: {:?}",
            f.code
        );
        assert!(
            f.code.iter().any(|i| matches!(i, Instr::GetField { .. })),
            "the inner base is loaded with GetField: {:?}",
            f.code
        );
    }

    #[test]
    fn enum_constructor_lowers_to_newenum_with_variant_tag_and_offset_typedef() {
        // One record + one enum: the enum's type-def index is `record_count + Ty::Enum(idx)` = 1, and the
        // variant tag is the variant's declaration position (Online = 1). The payload reg is passed through.
        let r = lower(
            "record R { x: Int }\nenum Status { Offline, Online(Int) }\nfn main() {\n  let a = Status::Offline\n  let b = Status::Online(7)\n}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        let news: Vec<_> = f
            .code
            .iter()
            .filter_map(|i| match i {
                // v4: NewEnum carries a TypeRef; non-generic construction uses Instance(id), and the
                // instance id equals the enum's type-def index (one App(idx, []) per type def).
                Instr::NewEnum {
                    ty: pura_bytecode::TypeRef::Instance(idx),
                    variant,
                    ..
                } => Some((*idx, *variant)),
                _ => None,
            })
            .collect();
        // Offline → (instance 1, variant 0); Online → (instance 1, variant 1).
        assert_eq!(news, vec![(1, 0), (1, 1)], "code: {:?}", f.code);
        // Two enum type-defs? No — one record then one enum, so the enum is type-def index 1.
        assert!(matches!(
            r.module.type_defs.get(1),
            Some(pura_bytecode::TypeDef::Enum { .. })
        ));
    }

    #[test]
    fn match_lowers_to_tag_test_payload_extract_and_branches() {
        // A two-arm enum match: the first (non-final) arm emits a GetTag + IntCmp + JumpIfFalse; the
        // payload binding arm (final) extracts via GetPayload with no further tag test.
        let r = lower(
            "enum Status { Offline, Online(Int) }\nfn f(s: Status) -> Int {\n  return match s {\n    Offline => 0,\n    Online(n) => n\n  }\n}\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            f.code.iter().any(|i| matches!(i, Instr::GetTag { .. })),
            "a variant arm tests the tag: {:?}",
            f.code
        );
        assert!(
            f.code
                .iter()
                .any(|i| matches!(i, Instr::JumpIfFalse { .. })),
            "a non-final arm branches on mismatch: {:?}",
            f.code
        );
        assert!(
            f.code.iter().any(|i| matches!(i, Instr::GetPayload { .. })),
            "the payload binding is extracted: {:?}",
            f.code
        );
        // The final arm emits no trailing tag test for itself: exactly one GetTag (for the first arm).
        let tags = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::GetTag { .. }))
            .count();
        assert_eq!(tags, 1, "only the non-final arm tests a tag: {:?}", f.code);
    }

    #[test]
    fn composite_equality_lowers_to_compositeeq() {
        // `a == b` / `a != b` on records (or enums) lower to the CompositeEq opcode, carrying `ne`.
        let r = lower(
            "record P { x: Int }\nfn f(a: P, b: P) -> Bool { return a == b }\nfn g(a: P, b: P) -> Bool { return a != b }\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            f.code
                .iter()
                .any(|i| matches!(i, Instr::CompositeEq { ne: false, .. })),
            "`==` → CompositeEq{{ne:false}}: {:?}",
            f.code
        );
        let g = r.module.function(FuncIdx(1)).unwrap();
        assert!(
            g.code
                .iter()
                .any(|i| matches!(i, Instr::CompositeEq { ne: true, .. })),
            "`!=` → CompositeEq{{ne:true}}: {:?}",
            g.code
        );
    }

    #[test]
    fn register_window_counts_locals() {
        let r = lower("fn main() {\n  let a = 1\n  let b = 2\n  let c = 3\n}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f.num_registers >= 3, "at least 3 locals");
    }

    // ---- step 5: control flow + calls ------------------------------------------------

    #[test]
    fn if_else_lowers_with_jumps() {
        // A non-returning if/else: the then-branch falls through, so a skip-else Jump is emitted
        // (when both branches return, that jump is dead and correctly omitted — see
        // `if_else_both_return_has_no_dead_jump`).
        let r = lower("fn main() {\n  var x = 0\n  if true { x = 1 } else { x = 2 }\n}");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f
            .code
            .iter()
            .any(|i| matches!(i, Instr::JumpIfFalse { .. })));
        assert!(f.code.iter().any(|i| matches!(i, Instr::Jump { .. })));
        for t in jump_targets(&f.code) {
            assert!(t < f.code.len(), "resolved target in range");
        }
    }

    #[test]
    fn if_else_both_return_has_no_dead_jump() {
        // When the then-branch returns, the skip-else Jump would be dead and its target would be
        // one-past-the-end; it is correctly omitted, so there is no out-of-range jump.
        let r = lower(
            "fn f(n: Int) -> Int {\n  if n < 0 { return 0 } else { return n }\n}\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            !f.code.iter().any(|i| matches!(i, Instr::Jump { .. })),
            "no dead skip-else jump: {:?}",
            f.code
        );
        for t in jump_targets(&f.code) {
            assert!(t < f.code.len(), "no one-past-the-end target");
        }
    }

    #[test]
    fn while_lowers_with_backedge() {
        let r = lower("fn main() {\n  var n = 3\n  while n > 0 { n = n - 1 }\n}");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        // A back edge: an unconditional Jump to an earlier instruction.
        let jump_back = f
            .code
            .iter()
            .enumerate()
            .any(|(idx, i)| matches!(i, Instr::Jump { target } if (target.0 as usize) < idx));
        assert!(jump_back, "while must emit a back edge: {:?}", f.code);
        assert!(f
            .code
            .iter()
            .any(|i| matches!(i, Instr::JumpIfFalse { .. })));
    }

    #[test]
    fn short_circuit_and_uses_conditional_branch() {
        let r = lower("fn main() { let b = true && false }");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        // The right operand is evaluated under a conditional branch.
        assert!(f
            .code
            .iter()
            .any(|i| matches!(i, Instr::JumpIfFalse { .. })));
    }

    #[test]
    fn pura_call_resolves_to_funcidx() {
        // `main` (FuncIdx 0) calls `g` (FuncIdx 1) — a forward reference.
        let r = lower("fn main() { g() }\nfn g() {}");
        assert!(!r.diagnostics.has_errors());
        let main = r.module.function(FuncIdx(0)).unwrap();
        assert!(main.code.iter().any(|i| matches!(
            i,
            Instr::Call {
                func: FuncIdx(1),
                argc: 0,
                ..
            }
        )));
    }

    #[test]
    fn native_call_is_distinguished_from_pura_call() {
        let r = lower("fn main() {\n  print(1)\n  g()\n}\nfn g() {}");
        assert!(!r.diagnostics.has_errors());
        let main = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            main.code
                .iter()
                .any(|i| matches!(i, Instr::CallNative { .. })),
            "print"
        );
        assert!(
            main.code.iter().any(|i| matches!(i, Instr::Call { .. })),
            "g"
        );
    }

    #[test]
    fn recursive_call_targets_itself() {
        let r = lower(
            "fn f(n: Int) -> Int {\n  if n < 1 { return 0 }\n  return f(n - 1)\n}\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f.code.iter().any(|i| matches!(
            i,
            Instr::Call {
                func: FuncIdx(0),
                ..
            }
        )));
    }

    #[test]
    fn nested_call_preserves_argument_slots() {
        // Checks the lowering itself; the evaluated inlining pass (which would replace these calls) is off here.
        crate::inline::set_inlining_for_tests(false);
        // `add(add(1, 2), 3)`: the outer call's first argument slot must survive evaluation of its
        // own nested call (which uses higher registers). Lowering succeeds and emits two Calls.
        let r = lower(
            "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { let x = add(add(1, 2), 3) }",
        );
        assert!(!r.diagnostics.has_errors());
        let main = r.module.function(FuncIdx(1)).unwrap();
        let calls = main
            .code
            .iter()
            .filter(|i| matches!(i, Instr::Call { .. }))
            .count();
        assert_eq!(calls, 2, "two Calls for the nested invocation");
    }

    #[test]
    fn lowering_is_deterministic() {
        let src = "fn main() {\n  var n = 2\n  while n > 0 { n = n - 1 }\n  print(n)\n}";
        let a = lower(src);
        let b = lower(src);
        let fa = a.module.function(FuncIdx(0)).unwrap();
        let fb = b.module.function(FuncIdx(0)).unwrap();
        assert_eq!(fa.code, fb.code, "same input lowers to identical bytecode");
        assert_eq!(fa.num_registers, fb.num_registers);
    }

    #[test]
    fn whole_valid_program_lowers_without_diagnostics() {
        // A program exercising control flow + calls lowers completely (no E0026, no omission).
        let r = lower(
            "fn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() {\n  var i = 0\n  while i < 3 {\n    print(fact(i))\n    i = i + 1\n  }\n}",
        );
        assert!(
            !r.diagnostics.has_errors(),
            "diags: {:?}",
            r.diagnostics.semantic_ids()
        );
        assert_eq!(r.module.functions.len(), 2, "both functions lowered");
    }

    // ---- complementary review: structural inspection -------------------------

    fn regs_of(i: &Instr) -> Vec<u32> {
        match *i {
            Instr::LoadConst { dst, .. } => vec![dst.0],
            Instr::Move { dst, src } => vec![dst.0, src.0],
            Instr::IntArith { dst, a, b, .. }
            | Instr::FloatArith { dst, a, b, .. }
            | Instr::IntCmp { dst, a, b, .. }
            | Instr::FloatCmp { dst, a, b, .. }
            | Instr::BoolEq { dst, a, b, .. }
            | Instr::StrEq { dst, a, b, .. } => vec![dst.0, a.0, b.0],
            Instr::NegInt { dst, a } | Instr::NegFloat { dst, a } | Instr::Not { dst, a } => {
                vec![dst.0, a.0]
            }
            Instr::Jump { .. } => vec![],
            Instr::JumpIfFalse { cond, .. } => vec![cond.0],
            Instr::Call {
                base, argc, dst, ..
            }
            | Instr::CallNative {
                base, argc, dst, ..
            } => {
                let mut v = vec![dst.0];
                for k in 0..u32::from(argc) {
                    v.push(base.0 + k);
                }
                v
            }
            Instr::Return { src } => src.map_or_else(Vec::new, |r| vec![r.0]),
            // Composite ops (v3) are not produced by the current lowering (records/enums step); this
            // structural test helper ignores them.
            _ => vec![],
        }
    }

    fn max_reg_used(code: &[Instr]) -> u32 {
        code.iter().flat_map(regs_of).max().unwrap_or(0)
    }

    fn jump_targets(code: &[Instr]) -> Vec<usize> {
        code.iter()
            .filter_map(|i| match i {
                Instr::Jump { target } | Instr::JumpIfFalse { target, .. } => {
                    Some(target.0 as usize)
                }
                _ => None,
            })
            .collect()
    }

    #[test]
    fn num_registers_covers_all_used_registers() {
        for src in [
            "fn main() { let x = 1 + 2 * 3 }",
            "fn f(a: Int, b: Int) -> Int { return a + b }\nfn main() {}",
            "fn main() {\n  var n = 3\n  while n > 0 { n = n - 1 }\n}",
            "fn f(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * f(n - 1)\n}\nfn main() {}",
        ] {
            let r = lower(src);
            assert!(!r.diagnostics.has_errors(), "{src}");
            for f in &r.module.functions {
                if f.code.iter().any(|i| !regs_of(i).is_empty()) {
                    assert!(
                        max_reg_used(&f.code) < f.num_registers,
                        "{}: max used {} must be < num_registers {}",
                        f.name,
                        max_reg_used(&f.code),
                        f.num_registers
                    );
                }
            }
        }
    }

    #[test]
    fn temporaries_do_not_clobber_parameters() {
        let r = lower("fn f(a: Int, b: Int) -> Int { return a + b + 1 }\nfn main() {}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        for i in &f.code {
            if let Instr::IntArith { dst, .. } = i {
                assert!(dst.0 >= 2, "temp dst {} overwrites a parameter", dst.0);
            }
        }
    }

    #[test]
    fn sequential_statements_reuse_temporaries() {
        let r = lower("fn main() {\n  let a = 1 + 2\n  let b = 3 + 4\n  let c = 5 + 6\n}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            f.num_registers <= 7,
            "temps should be reused, got {}",
            f.num_registers
        );
    }

    #[test]
    fn all_jump_targets_are_in_range() {
        for src in [
            "fn f(n: Int) -> Int { if n < 0 { return 0 } else { return n } }\nfn main() {}",
            "fn f(n: Int) -> Int { if n > 0 { return 1 }\n return 0 }\nfn main() {}",
            "fn main() {\n  var n = 3\n  while n > 0 {\n    if n == 2 { n = n - 1 }\n    n = n - 1\n  }\n}",
            "fn main() { let b = (true && false) || true }",
        ] {
            let r = lower(src);
            assert!(!r.diagnostics.has_errors(), "{src}");
            for f in &r.module.functions {
                for t in jump_targets(&f.code) {
                    assert!(
                        t < f.code.len(),
                        "{}: jump target {} out of range (len {})",
                        f.name,
                        t,
                        f.code.len()
                    );
                }
            }
        }
    }

    #[test]
    fn if_without_else_targets_following_code() {
        let r =
            lower("fn f(n: Int) -> Int {\n  if n > 0 { return 1 }\n  return 0\n}\nfn main() {}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        let (idx, target) = f
            .code
            .iter()
            .enumerate()
            .find_map(|(idx, i)| match i {
                Instr::JumpIfFalse { target, .. } => Some((idx, target.0 as usize)),
                _ => None,
            })
            .unwrap();
        assert!(target > idx && target < f.code.len());
    }

    #[test]
    fn implicit_unit_return_is_appended() {
        let r = lower("fn main() {}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert_eq!(f.code.len(), 1);
        assert!(matches!(f.code[0], Instr::Return { src: None }));
    }

    #[test]
    fn early_return_emits_multiple_returns() {
        let r =
            lower("fn f(n: Int) -> Int {\n  if n < 0 { return 0 }\n  return n\n}\nfn main() {}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        let returns = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::Return { .. }))
            .count();
        assert_eq!(returns, 2);
    }

    #[test]
    fn short_circuit_and_guards_right_operand() {
        // Checks the lowering itself; the evaluated inlining pass (which would replace these calls) is off here.
        crate::inline::set_inlining_for_tests(false);
        let r = lower("fn g() -> Bool { return true }\nfn main() { let b = false && g() }");
        assert!(!r.diagnostics.has_errors());
        let main = r.module.function(FuncIdx(1)).unwrap();
        let call = main
            .code
            .iter()
            .position(|i| matches!(i, Instr::Call { .. }))
            .expect("call to g");
        let guarded = main.code.iter().enumerate().any(|(idx, i)| {
            matches!(i, Instr::JumpIfFalse { target, .. } if idx < call && (target.0 as usize) > call)
        });
        assert!(guarded, "right operand must be guarded: {:?}", main.code);
    }

    #[test]
    fn short_circuit_or_guards_right_operand() {
        // Checks the lowering itself; the evaluated inlining pass (which would replace these calls) is off here.
        crate::inline::set_inlining_for_tests(false);
        let r = lower("fn g() -> Bool { return true }\nfn main() { let b = true || g() }");
        let main = r.module.function(FuncIdx(1)).unwrap();
        let call = main
            .code
            .iter()
            .position(|i| matches!(i, Instr::Call { .. }))
            .expect("call to g");
        let guarded = main.code.iter().enumerate().any(|(idx, i)| {
            matches!(i, Instr::Jump { target } if idx < call && (target.0 as usize) > call)
        });
        assert!(guarded, "right operand must be guarded: {:?}", main.code);
    }

    #[test]
    fn nested_calls_use_disjoint_argument_blocks() {
        // Checks the lowering itself; the evaluated inlining pass (which would replace these calls) is off here.
        crate::inline::set_inlining_for_tests(false);
        let r = lower(
            "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { let x = add(add(1, 2), 3) }",
        );
        let main = r.module.function(FuncIdx(1)).unwrap();
        let calls: Vec<_> = main
            .code
            .iter()
            .filter_map(|i| match i {
                Instr::Call { base, argc, .. } => Some((base.0, u32::from(*argc))),
                _ => None,
            })
            .collect();
        assert_eq!(calls.len(), 2);
        let (inner_base, _) = calls[0];
        let (outer_base, outer_argc) = calls[1];
        assert!(
            inner_base >= outer_base + outer_argc,
            "inner base {inner_base} must be above outer block {outer_base}+{outer_argc}"
        );
    }

    #[test]
    fn funcidx_matches_callee_position() {
        let r = lower("fn main() { h() }\nfn g() {}\nfn h() {}");
        let main = r.module.function(FuncIdx(0)).unwrap();
        let callee = main
            .code
            .iter()
            .find_map(|i| match i {
                Instr::Call { func, .. } => Some(func.0),
                _ => None,
            })
            .unwrap();
        assert_eq!(r.module.functions[callee as usize].name, "h");
    }

    #[test]
    fn indirect_recursion_resolves_both_directions() {
        let r = lower(
            "fn a(n: Int) -> Int {\n  if n < 1 { return 0 }\n  return b(n - 1)\n}\nfn b(n: Int) -> Int { return a(n - 1) }\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let fa = r.module.function(FuncIdx(0)).unwrap();
        let fb = r.module.function(FuncIdx(1)).unwrap();
        assert!(fa
            .code
            .iter()
            .any(|i| matches!(i, Instr::Call { func, .. } if func.0 == 1)));
        assert!(fb
            .code
            .iter()
            .any(|i| matches!(i, Instr::Call { func, .. } if func.0 == 0)));
    }

    #[test]
    fn module_wide_determinism() {
        let src = "const K = 7\nfn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() {\n  var i = 0\n  while i < K {\n    print(fact(i))\n    i = i + 1\n  }\n}";
        let a = lower(src);
        let b = lower(src);
        assert!(!a.diagnostics.has_errors());
        assert_eq!(a.module.consts.entries(), b.module.consts.entries());
        assert_eq!(a.module.functions.len(), b.module.functions.len());
        for (fa, fb) in a.module.functions.iter().zip(b.module.functions.iter()) {
            assert_eq!(fa.name, fb.name);
            assert_eq!(fa.code, fb.code);
            assert_eq!(fa.num_registers, fb.num_registers);
        }
    }

    // ---- Type-expression node budget (L5) at lowering ------------------------------------------------

    /// Lowers `src` with an explicit type-expression node budget.
    fn lower_limited(src: &str, max_nodes: u64) -> LowerResult {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "parse errors");
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        lower_module_with_limits(
            &parsed.program,
            &model,
            &consts,
            "t.pr",
            DEFAULT_DIAGNOSTIC_BUDGET,
            max_nodes,
        )
    }

    /// Counts every type-expression node a module serializes — definition slots, function signatures,
    /// open-type tables and call type arguments — one per primitive, parameter or application node. Written
    /// independently of the lowering's own size computation.
    fn serialized_type_nodes(m: &pura_bytecode::BytecodeModule) -> u64 {
        fn count(t: &TypeExpr) -> u64 {
            match t {
                TypeExpr::App { args, .. } => 1 + args.iter().map(count).sum::<u64>(),
                TypeExpr::Func { params, ret } => {
                    1 + params.iter().map(count).sum::<u64>() + count(ret)
                }
                _ => 1,
            }
        }
        // v5: a closed-table function type counts `1 + p` nodes (`p` = primitive parameters and return); a
        // serialized instance counts none (the inherited rule).
        let mut n: u64 = m
            .closed
            .iter()
            .filter(|e| matches!(e, ClosedEntry::Func(_)))
            .map(|e| 1 + e.args().filter(|a| matches!(a, ClosedArg::Prim(_))).count() as u64)
            .sum();
        for d in &m.type_defs {
            match d {
                pura_bytecode::TypeDef::Record { fields, .. } => {
                    n += fields.iter().map(|(_, t)| count(t)).sum::<u64>();
                }
                pura_bytecode::TypeDef::Enum { variants, .. } => {
                    n += variants
                        .iter()
                        .flat_map(|v| v.payloads.iter())
                        .map(count)
                        .sum::<u64>();
                }
            }
        }
        for f in &m.functions {
            n += f.params_ty.iter().map(count).sum::<u64>() + count(&f.ret_ty);
            n += f.type_exprs.iter().map(count).sum::<u64>();
            for i in &f.code {
                if let Instr::Call { targs, .. } = i {
                    n += targs.iter().map(count).sum::<u64>();
                }
            }
        }
        n
    }

    /// `dup` applied `n` times to a value: `Pair<…<Pair<Int, Int>>…>`, shared by the model, expanded as a
    /// tree in the call type arguments.
    fn dup_chain(n: usize) -> String {
        format!(
            "record Pair<A, B> {{ a: A, b: B }}\nfn dup<T>(x: T) -> Pair<T, T> {{ return Pair::<T, T> {{ a: x, b: x }} }}\n\
             fn main() {{\n    let v = {}1{}\n}}\n",
            "dup(".repeat(n),
            ")".repeat(n)
        )
    }

    /// The same nesting inside a generic body, where the shared types are open applications.
    fn open_dup_chain(n: usize) -> String {
        let body: String = (1..=n)
            .map(|i| format!("    let a{i} = dup(a{})\n", i - 1))
            .collect();
        format!(
            "record Pair<A, B> {{ a: A, b: B }}\nfn dup<T>(x: T) -> Pair<T, T> {{ return Pair::<T, T> {{ a: x, b: x }} }}\n\
             fn g<T>(a0: T) {{\n{body}}}\nfn main() {{\n    g::<Int>(1)\n}}\n"
        )
    }

    fn assert_exact_node_budget(src: &str) {
        let full = lower(src);
        assert!(!full.diagnostics.has_errors(), "{:?}", full.diagnostics);
        let n = serialized_type_nodes(&full.module);
        // Exactly the serialized count fits; one less is the single controlled limit diagnostic.
        let ok = lower_limited(src, n);
        assert!(!ok.diagnostics.has_errors(), "{:?}", ok.diagnostics);
        assert_eq!(
            pura_bytecode::encode(&ok.module).unwrap(),
            pura_bytecode::encode(&full.module).unwrap()
        );
        let over = lower_limited(src, n - 1);
        assert_eq!(
            over.diagnostics.semantic_ids(),
            vec!["semantic:E0031".to_string()]
        );
        // The decoder counts the same unit: the module decodes with an L5 of n and not n - 1.
        let bytes = pura_bytecode::encode(&full.module).unwrap();
        let limits = |l5: u64| pura_bytecode::DecodeLimits {
            max_type_expr_nodes: l5,
            ..pura_bytecode::DecodeLimits::default()
        };
        assert!(pura_bytecode::decode_with_limits(&bytes, &limits(n)).is_ok());
        assert_eq!(
            pura_bytecode::decode_with_limits(&bytes, &limits(n - 1)).unwrap_err(),
            pura_bytecode::DecodeError::TypeExprBudget
        );
    }

    #[test]
    fn type_expression_node_budget_is_exact_for_shared_closed_types() {
        assert_exact_node_budget(&dup_chain(10));
    }

    #[test]
    fn type_expression_node_budget_is_exact_for_shared_open_applications() {
        assert_exact_node_budget(&open_dup_chain(10));
    }

    #[test]
    fn exponential_type_expansion_is_rejected_before_it_is_built() {
        // A sub-kilobyte program whose shared type would expand to about 2^32 nodes (the deepest nesting
        // semantic analysis accepts): rejected by the default budget with one diagnostic, without building
        // the expansion — the test would otherwise exhaust memory. Same in a generic body.
        for src in [dup_chain(32), open_dup_chain(30)] {
            let r = lower(&src);
            assert_eq!(
                r.diagnostics.semantic_ids(),
                vec!["semantic:E0031".to_string()]
            );
        }
        // Under the default budget (65,536), nesting 15 fits and 16 does not — the inherited boundary.
        // `dup_chain(n)` serializes the call type arguments `Pair^k<Int>` for k < n as trees,
        // Σ (2^(k+1) − 1) = 2^(n+1) − n − 2 nodes, plus 10 fixed signature and slot nodes; its closed table holds
        // only instances, which charge no node (serialized instance entries keep the inherited accounting). So
        // n = 15 needs 65,519 + 10 = 65,529 nodes (7 to spare) and n = 16 needs 131,054 + 10 = 131,064.
        assert!(!lower(&dup_chain(15)).diagnostics.has_errors());
        assert_eq!(
            lower(&dup_chain(16)).diagnostics.semantic_ids(),
            vec!["semantic:E0031".to_string()]
        );
    }

    // ---- Function-type expansion accounting (shared subterms) ----------------------------------------

    /// `B₀ = Int`, `Bₖ₊₁ = fn(Bₖ, Bₖ) -> Bₖ`, as source text (a tree of `s(k) = (3^(k+1) − 1) / 2` nodes, which
    /// semantic analysis interns into a DAG of `k + 1` nodes).
    fn b_type(k: u32) -> String {
        let mut t = "Int".to_string();
        for _ in 0..k {
            t = format!("fn({t}, {t}) -> {t}");
        }
        t
    }

    fn b_size(k: u32) -> u64 {
        (3u64.pow(k + 1) - 1) / 2
    }

    /// Lowers `src` with explicit L5 and L7 budgets; returns the result and the L7 the estimations consumed.
    fn lower_budgets(src: &str, l5: u64, l7: u64) -> (LowerResult, u64) {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "parse errors");
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        lower_module_with_budgets(
            &parsed.program,
            &model,
            &consts,
            "t.pr",
            DEFAULT_DIAGNOSTIC_BUDGET,
            LowerBudgets {
                max_type_expr_nodes: l5,
                l7,
                max_instructions: default_max_instructions(),
            },
        )
    }

    #[test]
    fn function_type_expansion_estimation_costs_distinct_nodes_plus_child_references() {
        // `fn f(x: Bₖ) {}` + `fn main() {}`: the estimations are Bₖ (V = k + 1 distinct nodes, E = 3k child
        // references: 4k + 1 units) and the two `Unit` returns (1 each) — exactly 4k + 3, independent of the
        // expanded size.
        for k in [1u32, 5, 9] {
            let src = format!("fn f(x: {}) {{}}\nfn main() {{}}\n", b_type(k));
            let (r, used) = lower_budgets(&src, u64::MAX / 2, u64::MAX / 2);
            assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
            assert_eq!(used, u64::from(4 * k + 3), "k = {k}");
        }
        // B₁₀ expands to 88,573 nodes: rejected by the default L5 before it is built, after an estimation of
        // exactly 4·10 + 1 = 41 units (its function's return is then not estimated; `main`'s return is: 42).
        let src = format!("fn f(x: {}) {{}}\nfn main() {{}}\n", b_type(10));
        let (r, used) = lower_budgets(&src, 65_536, u64::MAX / 2);
        assert_eq!(
            r.diagnostics.semantic_ids(),
            vec!["semantic:E0031".to_string()]
        );
        assert_eq!(used, 42);
        assert_eq!(b_size(9), 29_524);
        assert_eq!(b_size(10), 88_573);
    }

    #[test]
    fn function_type_expansion_estimation_is_charged_to_l7_before_the_work() {
        // With exactly the estimation work available the module lowers; one unit less fails closed with one
        // diagnostic.
        let k = 5u32;
        let src = format!("fn f(x: {}) {{}}\nfn main() {{}}\n", b_type(k));
        let need = u64::from(4 * k + 3);
        let (ok, used) = lower_budgets(&src, u64::MAX / 2, need);
        assert!(!ok.diagnostics.has_errors(), "{:?}", ok.diagnostics);
        assert_eq!(used, need);
        let (bad, _) = lower_budgets(&src, u64::MAX / 2, need - 1);
        assert_eq!(
            bad.diagnostics.semantic_ids(),
            vec!["semantic:E0031".to_string()]
        );
    }

    /// A generic body whose local `fₖ` has the open type `Bₖ` over `T` (`B₀ = T`, `Bₖ₊₁ = fn(Bₖ, Bₖ) -> Bₖ`), built
    /// from linear source text by inference: `dup(x)` returns `fn(X, X) -> X` for an argument of type `X`.
    fn open_b_src(k: u32) -> String {
        let mut body = "    let f0 = x\n".to_string();
        for i in 1..=k {
            body.push_str(&format!("    let f{i} = dup(f{})\n", i - 1));
        }
        format!(
            "fn dup<X>(x: X) -> fn(X, X) -> X {{ return fn(a: X, b: X) -> X {{ return a }} }}\nfn g<T>(x: T) {{\n{body}}}\nfn main() {{}}\n"
        )
    }

    #[test]
    fn an_open_function_type_family_is_precharged_exactly_over_its_shared_dag() {
        // In `g`, `Bₖ` is an open function type interned as a DAG of k open nodes over `T`; its expansion has
        // s(k) = (3^(k+1) − 1) / 2 nodes. The estimation costs 4k + 1 L7 units (V = k + 1 distinct nodes, E = 3k child
        // references); the L5 precharge accepts with exactly s(k) remaining and rejects with one node less, building
        // nothing.
        let k = 9u32;
        let src = open_b_src(k);
        let (_, parsed) = pura_parser::parse_source("t.pr", &src);
        assert!(!parsed.diagnostics.has_errors());
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let g = model
            .generic_funcs()
            .iter()
            .find(|d| d.name == "g")
            .expect("g");
        assert_eq!(g.open_funcs.len(), k as usize);
        let open = Open {
            apps: &g.open_apps,
            funcs: &g.open_funcs,
        };
        let bk = Ty::OpenFunc(k - 1);
        let tm = TypeMap::new(&model, b_size(k), u64::MAX / 2, u64::MAX);
        let te = tm.ty_expr(bk, open).expect("fits exactly");
        fn count(t: &TypeExpr) -> (u64, u64) {
            match t {
                TypeExpr::Func { params, ret } => {
                    let mut n = (1, 0);
                    for c in params.iter().chain(std::iter::once(&**ret)) {
                        let (a, p) = count(c);
                        n = (n.0 + a, n.1 + p);
                    }
                    n
                }
                TypeExpr::Param(_) => (1, 1),
                _ => (1, 0),
            }
        }
        // s(k) nodes, of which 3^k are the parameter leaves.
        assert_eq!(count(&te), (b_size(k), 3u64.pow(k)));
        assert_eq!(tm.work_used.get(), u64::from(4 * k + 1));
        let tight = TypeMap::new(&model, b_size(k) - 1, u64::MAX / 2, u64::MAX);
        assert!(tight.ty_expr(bk, open).is_none());
        assert!(tight.node_budget_exceeded());
        assert_eq!(tight.work_used.get(), u64::from(4 * k + 1));
    }

    #[test]
    fn function_type_precharge_is_exact_before_materialization() {
        // The L5 precharge of Bₖ accepts with a remaining budget of exactly its expanded size and rejects with
        // one node less, returning no tree (nothing is built) and setting the module-level limit flag.
        let k = 9u32;
        let src = format!("fn f(x: {}) {{}}\nfn main() {{}}\n", b_type(k));
        let (_, parsed) = pura_parser::parse_source("t.pr", &src);
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let bk = Ty::Func(model.func_types().len() as u32 - 1);
        let tm = TypeMap::new(&model, b_size(k), u64::MAX / 2, u64::MAX);
        let te = tm.ty_expr(bk, Open::NONE).expect("fits exactly");
        fn count(t: &TypeExpr) -> u64 {
            match t {
                TypeExpr::Func { params, ret } => {
                    1 + params.iter().map(count).sum::<u64>() + count(ret)
                }
                TypeExpr::App { args, .. } => 1 + args.iter().map(count).sum::<u64>(),
                _ => 1,
            }
        }
        assert_eq!(count(&te), b_size(k));
        assert!(!tm.node_budget_exceeded());
        assert_eq!(tm.work_used.get(), u64::from(4 * k + 1));
        let tight = TypeMap::new(&model, b_size(k) - 1, u64::MAX / 2, u64::MAX);
        assert!(tight.ty_expr(bk, Open::NONE).is_none());
        assert!(tight.node_budget_exceeded());
        assert_eq!(
            tight.work_used.get(),
            u64::from(4 * k + 1),
            "estimated, then refused"
        );
    }

    #[test]
    fn repeated_child_references_are_each_examined_and_counted() {
        // `fn(Int, …, Int) -> Int` with m parameters: V = 2 distinct nodes, E = m + 1 references — m + 3 units.
        let m = 200usize;
        let ps = vec!["Int"; m].join(", ");
        let args: String = (0..m)
            .map(|i| format!("a{i}: Int"))
            .collect::<Vec<_>>()
            .join(", ");
        let src = format!(
            "fn g({args}) -> Int {{ return 0 }}\nfn main() {{\n    let f: fn({ps}) -> Int = g\n}}\n"
        );
        let (_, parsed) = pura_parser::parse_source("t.pr", &src);
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let wide = Ty::Func(model.func_types().len() as u32 - 1);
        let tm = TypeMap::new(&model, u64::MAX / 2, u64::MAX / 2, u64::MAX);
        assert!(tm.ty_expr(wide, Open::NONE).is_some());
        assert_eq!(tm.work_used.get(), m as u64 + 3);
    }

    // ---- Aggregate instruction budget (code is charged while it is emitted) ----------------------------------

    /// Lowers `src` with the default type budgets and an explicit module instruction budget.
    fn lower_instr_budget(src: &str, max_instructions: u64) -> LowerResult {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "parse errors");
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        lower_module_with_budgets(
            &parsed.program,
            &model,
            &consts,
            "t.pr",
            DEFAULT_DIAGNOSTIC_BUDGET,
            LowerBudgets {
                max_type_expr_nodes: u64::from(
                    pura_sema::generics::GenericsLimits::DEFAULT.max_type_expr_nodes,
                ),
                l7: l7_remaining(&model),
                max_instructions,
            },
        )
        .0
    }

    fn total_instructions(m: &BytecodeModule) -> u64 {
        m.functions.iter().map(|f| f.code.len() as u64).sum()
    }

    /// Records `R0 … R{n}` (`R{i}.a: R{i+1}`, `R{n}.v: Int`) and a function `w{tag}` that builds a value and
    /// assigns through the whole `n`-link path (`r0.a.….a.v = 9`): its write-back reloads every prefix, so its
    /// code grows quadratically with `n`.
    fn write_back_fn(n: usize, tag: &str) -> String {
        let mut s = String::new();
        for i in 0..n {
            s.push_str(&format!("record {tag}R{i} {{ a: {tag}R{} }}\n", i + 1));
        }
        s.push_str(&format!("record {tag}R{n} {{ v: Int }}\nfn w{tag}() {{\n"));
        s.push_str(&format!("    let r{n} = {tag}R{n} {{ v: 7 }}\n"));
        for i in (0..n).rev() {
            let kw = if i == 0 { "var" } else { "let" };
            s.push_str(&format!("    {kw} r{i} = {tag}R{i} {{ a: r{} }}\n", i + 1));
        }
        s.push_str(&format!(
            "    r0{}.v = 9\n    print(r0{}.v)\n}}\n",
            ".a".repeat(n),
            ".a".repeat(n)
        ));
        s
    }

    #[test]
    fn the_default_instruction_budget_is_the_specified_program_limit() {
        // Pinned to the specified value, not derived from the code under test: 4,194,304 instructions per program,
        // the same as the verifier's default and its supported ceiling.
        assert_eq!(default_max_instructions(), 4_194_304);
        assert_eq!(
            default_max_instructions(),
            pura_bytecode::VerifyLimits::default().max_total_instructions
        );
        assert_eq!(
            default_max_instructions(),
            pura_bytecode::MAX_SUPPORTED_TOTAL_INSTRUCTIONS
        );
    }

    #[test]
    fn instruction_budget_is_exact_and_aggregate_over_the_module() {
        // Checks the lowering itself; the evaluated inlining pass (which would replace these calls) is off here.
        crate::inline::set_inlining_for_tests(false);
        let src =
            "fn f(x: Int) -> Int { return x + 1 + 2 }\nfn g(x: Int) -> Int { return x * 2 }\n\
                   fn main() {\n    print(f(1) + g(2))\n}\n";
        let full = lower(src);
        assert!(!full.diagnostics.has_errors(), "{:?}", full.diagnostics);
        let n = total_instructions(&full.module);
        let largest = full
            .module
            .functions
            .iter()
            .map(|f| f.code.len() as u64)
            .max()
            .unwrap();
        assert!(largest < n - 1, "the program needs several functions' code");
        // Exactly the module's instruction count fits, with byte-identical output.
        let ok = lower_instr_budget(src, n);
        assert!(!ok.diagnostics.has_errors(), "{:?}", ok.diagnostics);
        assert_eq!(
            pura_bytecode::encode(&ok.module).unwrap(),
            pura_bytecode::encode(&full.module).unwrap()
        );
        // One less is one controlled diagnostic, although every single function fits the budget: the budget is
        // aggregate over the module.
        for budget in [n - 1, largest] {
            let over = lower_instr_budget(src, budget);
            assert_eq!(
                over.diagnostics.semantic_ids(),
                vec!["semantic:E0026".to_string()],
                "budget {budget}"
            );
            assert!(total_instructions(&over.module) <= budget);
        }
    }

    /// A generic leaf is inlined only at a site whose type arguments make its signature scalar — a closed
    /// `Int` site is inlined (no `Call` remains to it), an open site inside a generic caller and a `Str` site are not.
    #[test]
    fn generic_leaves_are_inlined_only_at_closed_scalar_sites() {
        let calls_to_id = |r: &LowerResult| -> usize {
            let id = r
                .module
                .functions
                .iter()
                .position(|f| f.is_generic() && f.code.len() <= 2)
                .expect("the generic leaf is emitted");
            r.module
                .functions
                .iter()
                .flat_map(|f| f.code.iter())
                .filter(|i| matches!(i, Instr::Call { func, .. } if func.0 as usize == id))
                .count()
        };
        crate::inline::set_inlining_for_tests(true);
        let closed =
            lower("fn id<T>(x: T) -> T { return x }\nfn main() {\n    print(id(41) + 1)\n}\n");
        assert!(!closed.diagnostics.has_errors());
        assert_eq!(calls_to_id(&closed), 0, "the closed Int site is inlined");
        let open = lower(
            "fn id<T>(x: T) -> T { return x }\nfn twice<U>(x: U) -> U { return id(x) }\n\
             fn main() {\n    print(twice(41))\n}\n",
        );
        assert!(!open.diagnostics.has_errors());
        assert_eq!(
            calls_to_id(&open),
            1,
            "the open site inside the generic caller stays a call"
        );
        let text =
            lower("fn id<T>(x: T) -> T { return x }\nfn main() {\n    print(id(\"a\"))\n}\n");
        assert!(!text.diagnostics.has_errors());
        assert_eq!(calls_to_id(&text), 1, "a Str site stays a call");
    }

    /// The inlining pass and the instruction budget. With the budget exactly the inlined module's size the
    /// module is the unlimited one (inlined); one less still fits the module without inlining, which is then emitted
    /// exactly as with the pass off (all-or-nothing fallback, no diagnostic); one less than the un-inlined size is the
    /// controlled diagnostic, as without the pass.
    #[test]
    fn inlining_fits_the_instruction_budget_or_falls_back_to_the_uninlined_module() {
        let src =
            "fn f(x: Int) -> Int { return x + 1 + 2 }\nfn g(x: Int) -> Int { return x * 2 }\n\
                   fn main() {\n    print(f(1) + g(2))\n}\n";
        crate::inline::set_inlining_for_tests(false);
        let plain = lower(src);
        crate::inline::set_inlining_for_tests(true);
        let sites = crate::inline::INLINED_SITES.with(std::cell::Cell::get);
        let inlined = lower(src);
        assert_eq!(
            crate::inline::INLINED_SITES.with(std::cell::Cell::get) - sites,
            2,
            "both calls inlined"
        );
        let (n0, n1) = (
            total_instructions(&plain.module),
            total_instructions(&inlined.module),
        );
        assert!(n1 > n0, "inlining adds instructions here ({n0} -> {n1})");
        let enc = |r: &LowerResult| pura_bytecode::encode(&r.module).unwrap();
        let at = lower_instr_budget(src, n1);
        assert!(!at.diagnostics.has_errors());
        assert_eq!(enc(&at), enc(&inlined), "the inlined module fits exactly");
        let fb = crate::inline::INLINE_FALLBACKS.with(std::cell::Cell::get);
        let below = lower_instr_budget(src, n1 - 1);
        assert!(
            !below.diagnostics.has_errors(),
            "the program still fits without inlining: not refused"
        );
        assert_eq!(
            crate::inline::INLINE_FALLBACKS.with(std::cell::Cell::get) - fb,
            1,
            "the fallback ran"
        );
        assert_eq!(
            enc(&below),
            enc(&plain),
            "the fallback is exactly the un-inlined module"
        );
        let refused = lower_instr_budget(src, n0 - 1);
        assert!(
            refused.diagnostics.has_errors(),
            "the base budget rule is unchanged"
        );
    }

    #[test]
    fn a_loop_nest_lowered_again_is_charged_once_for_the_code_it_keeps() {
        // 300 bindings put `main` past the loop-constant guard, so its loop (with a closure inside) is lowered twice;
        // only the kept lowering's instructions count: the module's exact instruction count fits, one less does not.
        let mut src = String::from("fn main() {\n    var x = 0\n    var i = 0\n");
        for k in 0..300 {
            src += &format!("    let v{k} = {k}\n");
        }
        src += "    while i < 2 {\n        let f = fn(v: Int) -> Int { return v + 1 }\n";
        for c in [3, 5, 7, 11, 13, 17, 19, 23] {
            src += &format!("        x = x + {c}\n");
        }
        src += "        x = f(x)\n        i = i + 1\n    }\n    print(x + v299)\n}\n";
        let full = lower(&src);
        assert!(!full.diagnostics.has_errors(), "{:?}", full.diagnostics);
        // Past the guard: the nest was lowered a second time, without loop constants.
        let main = &full.module.functions[0];
        assert!(main.num_registers > HOIST_FRAME_GUARD);
        // Exactly `main` and the one closure: the first lowering's closure body was discarded with its code, and the
        // closure kept is the one the kept code creates.
        assert_eq!(full.module.functions.len(), 2);
        assert!(main.code.iter().any(|i| matches!(
            i,
            pura_bytecode::Instr::MakeClosure {
                func: pura_bytecode::FuncIdx(1),
                ..
            }
        )));
        let n = total_instructions(&full.module);
        let fits = lower_instr_budget(&src, n);
        assert!(!fits.diagnostics.has_errors(), "{:?}", fits.diagnostics);
        assert_eq!(
            pura_bytecode::encode(&fits.module).unwrap(),
            pura_bytecode::encode(&full.module).unwrap()
        );
        assert_eq!(
            lower_instr_budget(&src, n - 1).diagnostics.semantic_ids(),
            vec!["semantic:E0026".to_string()]
        );
    }

    /// A function past the loop-constant guard whose loop holds a closure whose body is itself past the guard with a
    /// loop holding a closure, `depth` levels deep: every nest is lowered twice.
    fn nested_closures_in_loops(depth: usize) -> String {
        fn body(d: usize, ind: &str, out: &mut String) {
            for k in 0..300 {
                out.push_str(&format!("{ind}let v{k} = {k}\n"));
            }
            out.push_str(&format!(
                "{ind}var x = 0\n{ind}var i = 0\n{ind}while i < 1 {{\n"
            ));
            if d > 0 {
                out.push_str(&format!("{ind}    let f = fn(a: Int) -> Int {{\n"));
                body(d - 1, &format!("{ind}        "), out);
                out.push_str(&format!(
                    "{ind}        return a + x + v299\n{ind}    }}\n{ind}    x = f(x)\n"
                ));
            }
            for c in [3, 5, 7, 11, 13, 17, 19, 23] {
                out.push_str(&format!("{ind}    x = x + {c}\n"));
            }
            out.push_str(&format!("{ind}    i = i + 1\n{ind}}}\n"));
        }
        let mut s = String::from("fn main() {\n");
        body(depth, "    ", &mut s);
        s.push_str("    print(x)\n}\n");
        s
    }

    #[test]
    fn a_closure_body_is_lowered_once_however_many_loop_nests_are_lowered_again() {
        // Each of the 10 nested closures sits in a loop nest that is lowered a second time; its body is lowered once
        // and reused, so the work stays linear in the nesting (lowering it again at each level would be 2^10 times).
        for depth in [1usize, 4, 10] {
            CLOSURE_BODIES_LOWERED.with(|c| c.set(0));
            let r = lower(&nested_closures_in_loops(depth));
            assert!(!r.diagnostics.has_errors(), "{:?}", r.diagnostics);
            assert_eq!(CLOSURE_BODIES_LOWERED.with(|c| c.get()), depth as u64);
            assert_eq!(r.module.functions.len(), depth + 1);
            // Every nest was lowered again: no function keeps loop constants past the guard.
            assert!(r
                .module
                .functions
                .iter()
                .all(|f| f.num_registers > HOIST_FRAME_GUARD));
        }
    }

    /// The smallest type-expression node budget (`nodes`) or L7 work budget (otherwise) `src` lowers within.
    fn least_budget(src: &str, nodes: bool) -> u64 {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        let full_nodes =
            u64::from(pura_sema::generics::GenericsLimits::DEFAULT.max_type_expr_nodes);
        let fits = |b: u64| {
            !lower_module_with_budgets(
                &parsed.program,
                &model,
                &consts,
                "t.pr",
                DEFAULT_DIAGNOSTIC_BUDGET,
                LowerBudgets {
                    max_type_expr_nodes: if nodes { b } else { full_nodes },
                    l7: if nodes { l7_remaining(&model) } else { b },
                    max_instructions: 1 << 22,
                },
            )
            .0
            .diagnostics
            .has_errors()
        };
        let (mut lo, mut hi) = (
            0u64,
            if nodes {
                full_nodes
            } else {
                l7_remaining(&model)
            },
        );
        assert!(fits(hi));
        while lo < hi {
            let mid = (lo + hi) / 2;
            if fits(mid) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        lo
    }

    #[test]
    fn nested_closures_in_a_nest_lowered_again_are_charged_once() {
        // Two levels of closures, each calling generic functions on nested records, inside a loop of a function past
        // the guard (lowered twice); and the same program with its loop constants replaced by a variable (lowered
        // once). Their type-expression node and L7 work needs must be equal.
        let program = |constants: bool| {
            let k = |c: i64| {
                if constants {
                    c.to_string()
                } else {
                    "one".to_string()
                }
            };
            let mut s = String::from(
                "record Box<T> { v: T }\nfn id<T>(x: T) -> T { return x }\nfn main() {\n    var x = 0\n    var i = 0\n    var one = 1\n",
            );
            for n in 0..300 {
                s += &format!("    let v{n} = {n}\n");
            }
            s += "    while i < one {\n";
            s += "        let outer = fn(a: Int) -> Int {\n";
            s += "            let inner = fn(b: Int) -> Box<Box<Int>> { return id::<Box<Box<Int>>>(Box::<Box<Int>> { v: Box::<Int> { v: b } }) }\n";
            s += "            return id::<Box<Int>>(inner(a).v).v\n        }\n";
            s += "        x = x + id::<Box<Box<Int>>>(Box::<Box<Int>> { v: Box::<Int> { v: one } }).v.v\n";
            for c in [3, 5, 7, 11, 13, 17, 19, 23] {
                s += &format!("        x = outer(x) + {}\n", k(c));
            }
            s += "        i = i + one\n    }\n    print(x + v299)\n}\n";
            s
        };
        NESTS_LOWERED_AGAIN.with(|c| c.set(0));
        let relowered = lower(&program(true));
        assert!(
            !relowered.diagnostics.has_errors(),
            "{:?}",
            relowered.diagnostics
        );
        assert_eq!(NESTS_LOWERED_AGAIN.with(|c| c.get()), 1);
        NESTS_LOWERED_AGAIN.with(|c| c.set(0));
        assert!(!lower(&program(false)).diagnostics.has_errors());
        assert_eq!(NESTS_LOWERED_AGAIN.with(|c| c.get()), 0);
        for nodes in [true, false] {
            let (a, b) = (
                least_budget(&program(true), nodes),
                least_budget(&program(false), nodes),
            );
            assert!(a > 0, "nodes={nodes}: {a} {b}");
            assert_eq!(a, b, "nodes={nodes}");
        }
    }

    /// The smallest type-expression node budget `src` lowers within.
    fn least_node_budget(src: &str) -> u64 {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        let fits = |nodes: u64| {
            !lower_module_with_budgets(
                &parsed.program,
                &model,
                &consts,
                "t.pr",
                DEFAULT_DIAGNOSTIC_BUDGET,
                LowerBudgets {
                    max_type_expr_nodes: nodes,
                    l7: l7_remaining(&model),
                    max_instructions: 1 << 22,
                },
            )
            .0
            .diagnostics
            .has_errors()
        };
        let (mut lo, mut hi) = (0u64, 1u64 << 16);
        assert!(fits(hi));
        while lo < hi {
            let mid = (lo + hi) / 2;
            if fits(mid) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        lo
    }

    #[test]
    fn a_loop_nest_lowered_again_is_charged_its_type_expressions_once() {
        // Generic calls, a record literal and closures inside a loop of a function past the guard (lowered twice), and
        // the same loop with its constants replaced by variables (nothing to load before it, lowered once): the same
        // type expressions, so the same least node budget.
        let program = |constants: bool| {
            let mut s = String::from(
                "record Box<T> { v: T }\nfn id<T>(x: T) -> T { return x }\nfn main() {\n    var x = 0\n    var i = 0\n    var one = 1\n",
            );
            for k in 0..300 {
                s += &format!("    let v{k} = {k}\n");
            }
            s += "    while i < one {\n        let b = id::<Box<Box<Int>>>(Box::<Box<Int>> { v: Box::<Int> { v: x } })\n        let f = fn(a: Int) -> Box<Int> { return id::<Box<Int>>(Box::<Int> { v: a }) }\n        x = f(b.v.v).v\n";
            for c in [3, 5, 7, 11, 13, 17, 19, 23] {
                if constants {
                    s += &format!("        x = x + {c}\n");
                } else {
                    s += "        x = x + one\n";
                }
            }
            s += "        i = i + one\n    }\n    print(x + v299)\n}\n";
            s
        };
        NESTS_LOWERED_AGAIN.with(|c| c.set(0));
        let relowered = lower(&program(true));
        assert_eq!(NESTS_LOWERED_AGAIN.with(|c| c.get()), 1);
        NESTS_LOWERED_AGAIN.with(|c| c.set(0));
        let plain = lower(&program(false));
        assert!(!plain.diagnostics.has_errors(), "{:?}", plain.diagnostics);
        assert_eq!(NESTS_LOWERED_AGAIN.with(|c| c.get()), 0);
        assert!(
            !relowered.diagnostics.has_errors(),
            "{:?}",
            relowered.diagnostics
        );
        assert!(relowered.module.functions[0].num_registers > HOIST_FRAME_GUARD);
        let (a, b) = (
            least_node_budget(&program(true)),
            least_node_budget(&program(false)),
        );
        assert!(a > 0, "{a} {b}");
        assert_eq!(a, b, "{a} {b}");
    }

    #[test]
    fn write_back_code_is_charged_before_it_is_stored() {
        // A 60-link write-back: its exact code size fits, one instruction less does not.
        let src60 = format!("{}fn main() {{\n    wA()\n}}\n", write_back_fn(60, "A"));
        let full = lower(&src60);
        assert!(!full.diagnostics.has_errors(), "{:?}", full.diagnostics);
        let n = total_instructions(&full.module);
        assert!(!lower_instr_budget(&src60, n).diagnostics.has_errors());
        let over = lower_instr_budget(&src60, n - 1);
        assert_eq!(
            over.diagnostics.semantic_ids(),
            vec!["semantic:E0026".to_string()]
        );
        // A 4,000-link write-back (about 20,000 instructions) under a 10,000-instruction budget: rejected once the
        // budget is spent; no stored code exceeds it.
        let src4000 = format!("{}fn main() {{\n    wB()\n}}\n", write_back_fn(4000, "B"));
        let big = lower_instr_budget(&src4000, 10_000);
        assert_eq!(
            big.diagnostics.semantic_ids(),
            vec!["semantic:E0026".to_string()]
        );
        assert!(total_instructions(&big.module) <= 10_000);
        // Two independently valid write-back paths in separate functions, each fitting the budget alone, are
        // rejected together.
        let two = format!(
            "{}{}fn main() {{\n    wC()\n    wD()\n}}\n",
            write_back_fn(60, "C"),
            write_back_fn(60, "D")
        );
        let full_two = lower(&two);
        assert!(!full_two.diagnostics.has_errors());
        let each = full_two
            .module
            .functions
            .iter()
            .map(|f| f.code.len() as u64)
            .max()
            .unwrap();
        let total_two = total_instructions(&full_two.module);
        assert!(each < total_two - 1);
        assert!(!lower_instr_budget(&two, total_two).diagnostics.has_errors());
        assert_eq!(
            lower_instr_budget(&two, total_two - 1)
                .diagnostics
                .semantic_ids(),
            vec!["semantic:E0026".to_string()]
        );
    }

    #[test]
    fn a_write_back_is_linear_in_its_path_length() {
        // Each prefix of the path is loaded once and written back once: a 3,000-link write-back takes a few
        // instructions and one register per link (formerly about 4.5 million instructions, beyond the default limit).
        // The rejection of code beyond the instruction limit while lowering is covered by the budgeted tests above,
        // which take the same path with a smaller limit.
        let n = 3000;
        let src = format!("{}fn main() {{\n    wE()\n}}\n", write_back_fn(n, "E"));
        let r = lower(&src);
        assert!(
            !r.diagnostics.has_errors(),
            "{:?}",
            r.diagnostics.semantic_ids()
        );
        let f = r
            .module
            .functions
            .iter()
            .find(|f| f.name == "wE")
            .expect("wE");
        assert!(f.code.len() < 6 * n, "{} instructions", f.code.len());
        assert!(
            (f.num_registers as usize) < 3 * n,
            "{} registers",
            f.num_registers
        );
    }
}
