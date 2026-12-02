//! Bytecode verifier (M0.3 step 7).
//!
//! Given a [`BytecodeModule`](crate::BytecodeModule) — **from any source**: the decoder, the
//! compiler, or direct programmatic construction — the verifier decides whether the module is
//! *structurally sound and safe to hand to an executor*, **without executing it** and **without
//! depending on the frontend** (this crate stays `std`-only, MILESTONE_0 §12).
//!
//! It never assumes the module came through [`decode`](crate::decode): every check is performed from
//! scratch. Verification covers four layers that must not be conflated (see
//! `docs/internals/bytecode-verification.md`):
//!
//! 1. **Structural validity** (all instructions, *including unreachable ones*): constant / function
//!    / native indices in range, registers within the frame, call argument ranges (checked with
//!    64-bit arithmetic so `base + argc` cannot overflow), call arity, jump targets in range.
//! 2. **Control-flow analysis**: a minimal CFG (entry, successors, conditional/unconditional jumps,
//!    joins, backedges), reachability, and the absence of invalid fallthrough past the end of the
//!    code. Infinite-but-valid loops are **accepted** — the verifier does not prove termination.
//! 3. **Definite register initialization**: a conservative, fixpoint "must" analysis. A reachable
//!    instruction may read only registers that are initialized on **every** reachable path to it
//!    (intersection at joins); an uninitialized register is **not** `Unit`/`nil`/any value.
//! 4. **Static type safety from the v2 signatures** (ADR-0025): each instruction's operand/result
//!    types follow from its opcode, the constant pool, and the authoritative per-function signatures.
//!    The parameter baseline is typed from the declared parameters; a call result is typed from the
//!    callee's (or native's) declared return; a direct-call argument and a return value are reconciled
//!    against the declared signature. A statically *known-wrong* type is **rejected**. What remains
//!    statically unknown (a join of two concrete types, or a native argument whose type the registry
//!    does not pin down) is recorded as an explicit **VM obligation**, never silently assumed safe.
//!
//! The verifier is **not** a sandbox, does not guarantee termination, and does not replace runtime
//! resource controls (those are the VM, M0.4). A successful verification is a *witness* ([`Verified`])
//! that borrows the module immutably, so the module cannot be mutated behind the witness's back.

use std::collections::VecDeque;
use std::fmt;

use std::collections::HashMap;

use crate::{
    const_in_range, func_in_range, offset_in_range, BytecodeModule, FunctionChunk, InstanceArg,
    InstanceEntry, Instr, PrimTy, TypeDef, TypeExpr, TypeRef, TypeTag,
};

// ---- Native registry (injected; no frontend dependency, no per-name logic) --------------

/// A value type the verifier reasons about. These mirror the constant kinds and the types implied
/// by the typed opcodes; they are **not** a runtime value representation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValTy {
    Int,
    Float,
    Bool,
    Str,
    Unit,
    /// A composite (record/enum) type, identified by its module-local type-definition index (v3).
    /// Two composite values are the same verifier type iff their type-def indices are equal.
    Composite(u32),
}

impl ValTy {
    fn name(self) -> &'static str {
        match self {
            ValTy::Int => "Int",
            ValTy::Float => "Float",
            ValTy::Bool => "Bool",
            ValTy::Str => "Str",
            ValTy::Unit => "Unit",
            ValTy::Composite(_) => "composite",
        }
    }

    /// The verifier value type a serialized [`TypeTag`] (v2 signatures, ADR-0025) denotes. The two
    /// enums are deliberately 1:1 for the M0/A1.0 primitive subset; reserved tags do not exist as
    /// `TypeTag` values (the decoder rejects unknown tag bytes), so this is total. Public so the VM can
    /// reconcile a runtime value's type against a declared signature at the call/return boundary.
    #[must_use]
    pub fn from_tag(t: TypeTag) -> ValTy {
        match t {
            TypeTag::Unit => ValTy::Unit,
            TypeTag::Bool => ValTy::Bool,
            TypeTag::Int => ValTy::Int,
            TypeTag::Float => ValTy::Float,
            TypeTag::Str => ValTy::Str,
            TypeTag::Composite(idx) => ValTy::Composite(idx),
        }
    }
}

/// The call-arity contract of a native function. `print` is variadic (MILESTONE_0 §9.1), so the
/// contract must express "at least N", not only a fixed count.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NativeArity {
    /// Exactly `n` arguments.
    Fixed(u16),
    /// At least `min` arguments (variadic).
    AtLeast(u16),
}

/// The verifier-visible contract of one native function: its arity and its return type. Parameter
/// types are intentionally omitted for the M0 subset (the only native, `print`, accepts any
/// printable argument); argument-type checking for natives is therefore a VM obligation.
///
/// This is a **shared contract type owned by `pura-bytecode`**, populated by whoever runs the
/// verifier (the compiler's tests today, the VM's native registry at M0.4). It carries **no**
/// function name and triggers **no** per-name special-casing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NativeSig {
    pub arity: NativeArity,
    pub ret: ValTy,
}

/// The registry of native-function contracts, indexed by [`NativeIdx`](crate::NativeIdx). Injected
/// into [`verify`]; the verifier validates `CallNative` against it without knowing any native's
/// name or implementation.
/// `PartialEq`/`Eq` let a future VM assert that its execution registry is **identical** to the one a
/// module was verified against (same `NativeIdx` identity, ordering, arity, and return types) — the
/// single-source-of-native-contracts requirement (VP12).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NativeRegistry {
    sigs: Vec<NativeSig>,
}

impl NativeRegistry {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Builds a registry from an ordered list of signatures; index = `NativeIdx`.
    #[must_use]
    pub fn from_sigs(sigs: Vec<NativeSig>) -> Self {
        NativeRegistry { sigs }
    }

    /// Appends a native, returning its index.
    pub fn push(&mut self, sig: NativeSig) -> usize {
        self.sigs.push(sig);
        self.sigs.len() - 1
    }

    #[must_use]
    pub fn get(&self, idx: usize) -> Option<&NativeSig> {
        self.sigs.get(idx)
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.sigs.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.sigs.is_empty()
    }
}

// ---- Verifier errors --------------------------------------------------------------------

/// A controlled verification failure. Each variant names the function (`func`) and, where
/// applicable, the instruction (`pc`) it was found at. Verification never panics.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum VerifyError {
    /// A function has no instructions (cannot even start).
    EmptyFunctionCode { func: u32 },
    /// A `LoadConst` constant index is out of range.
    ConstIndexOutOfRange { func: u32, pc: u32 },
    /// A `Call` function index is out of range.
    FuncIndexOutOfRange { func: u32, pc: u32 },
    /// A `CallNative` native index is not in the registry.
    NativeIndexOutOfRange { func: u32, pc: u32 },
    /// A register operand lies outside `[0, num_registers)`.
    RegisterOutOfFrame {
        func: u32,
        pc: u32,
        reg: u32,
        num_registers: u32,
    },
    /// A call's argument window `[base, base + argc)` overflows or exceeds the frame.
    ArgRangeOutOfFrame { func: u32, pc: u32 },
    /// A call's argument count does not match the callee's arity.
    ArityMismatch {
        func: u32,
        pc: u32,
        expected: u32,
        found: u32,
    },
    /// A jump target is out of range.
    JumpTargetOutOfRange { func: u32, pc: u32, target: u32 },
    /// A reachable, non-terminator instruction would fall through past the end of the code.
    InvalidFallthrough { func: u32, pc: u32 },
    /// A reachable instruction reads a register not initialized on every path reaching it.
    UseOfUninitializedRegister { func: u32, pc: u32, reg: u32 },
    /// An operand has a statically known type incompatible with the instruction.
    TypeMismatch {
        func: u32,
        pc: u32,
        expected: &'static str,
        found: &'static str,
    },
    /// A verifier **resource budget** was exceeded (named by `what`) — a controlled rejection
    ///, distinct from decoder load limits and the VM's execution limits.
    ResourceLimitExceeded { what: &'static str },
    /// A function's declared parameter-signature length (v2) does not equal its `arity`. The two are
    /// independent fields in the format and must agree (ADR-0025, F05/F06).
    SignatureArityMismatch {
        func: u32,
        declared_params: u32,
        arity: u32,
    },
    /// A direct call passes an argument whose **statically known** type does not match the callee's
    /// declared parameter type (v2 signature). Types not statically known become a VM obligation
    /// instead; this variant is only the *provably wrong* case.
    CallArgTypeMismatch {
        func: u32,
        pc: u32,
        arg: u32,
        expected: &'static str,
        found: &'static str,
    },
    /// A `Return` yields a value whose **statically known** type does not match the function's
    /// declared return type (v2 signature). Includes returning a value from a `Unit` function.
    ReturnTypeMismatch {
        func: u32,
        pc: u32,
        expected: &'static str,
        found: &'static str,
    },
    /// A `Return` with no value (`src: None`) in a function whose declared return type is not `Unit`.
    MissingReturnValue { func: u32, pc: u32 },
    /// A composite-type instruction (v3) violated a bytecode contract: `what` names it (e.g. the operand
    /// is not a composite of the expected kind, a type-def/field/variant/payload index is out of range,
    /// a constructor arity differs from the definition, or a field/payload value's static type differs
    /// from the declared one). This is a **bytecode-level** check only — binding mutability (`let`/`var`)
    /// is a semantic-analysis concern and is **not** represented in the format, so the verifier never
    /// presumes it.
    CompositeContract {
        func: u32,
        pc: u32,
        what: &'static str,
    },
    /// The module's type-definition section is malformed (`what` names it): a composite field/payload
    /// references a type-def index out of range, or the type-def graph is **recursive** (direct or
    /// indirect) — recursive composite definitions are rejected in this batch (D-5).
    TypeDefMalformed { what: &'static str },
    /// The module **instance table** (format v4) is malformed (`what` names it): an instance base is out of
    /// range or the wrong kind, its argument count does not equal the base's type-parameter count, an
    /// `InstanceRef` is unresolved, or a construction/field type does not resolve to a frozen instance.
    InstanceMalformed { what: &'static str },
    /// **transitional (removed once generic verification is implemented).** A generic construct (`what` names it) is present but
    /// the generic-verification path (frozen-universe closure, growth check, universal entailment,
    /// shared-body verification) is not yet implemented. Fail-closed: a generic module is
    /// **rejected**, never mis-verified. This variant is retired once generic verification is implemented.
    UnsupportedGenerics { what: &'static str },
}

/// Configurable **verifier admissibility budget**: bounds the work the structural and
/// dataflow analyses may do on a module **from any source** (including a directly-constructed one),
/// so analysis cannot be driven into excessive time/memory. The verifier is `O(code)` with an
/// aggregate `O(I·W)` fixpoint cost (not linear); this budget bounds `I` (total instructions) and the
/// fixpoint work. Defaults are generous (they reject no realistic M0 module); tighter homologation
/// values are proposed for ratification, not hard-coded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyLimits {
    /// Maximum total instructions across all functions.
    pub max_total_instructions: u64,
    /// Maximum fixpoint work units (worklist node visits) across all functions.
    pub max_fixpoint_work: u64,
}

impl Default for VerifyLimits {
    fn default() -> Self {
        // Provisional (CTO proposal; awaiting final ratification). `max_fixpoint_work` is in
        // **effective-work units** (1 + entries×successors per visit), not raw iterations.
        VerifyLimits {
            max_total_instructions: 1 << 22, // 4,194,304
            max_fixpoint_work: 1 << 26,      // 67,108,864 effective-work units
        }
    }
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use VerifyError as E;
        match self {
            E::EmptyFunctionCode { func } => write!(f, "function {func} has no instructions"),
            E::ConstIndexOutOfRange { func, pc } => {
                write!(f, "function {func} instr {pc}: constant index out of range")
            }
            E::FuncIndexOutOfRange { func, pc } => {
                write!(f, "function {func} instr {pc}: function index out of range")
            }
            E::NativeIndexOutOfRange { func, pc } => {
                write!(f, "function {func} instr {pc}: native index out of range")
            }
            E::RegisterOutOfFrame {
                func,
                pc,
                reg,
                num_registers,
            } => write!(
                f,
                "function {func} instr {pc}: register r{reg} outside frame of {num_registers}"
            ),
            E::ArgRangeOutOfFrame { func, pc } => write!(
                f,
                "function {func} instr {pc}: call argument range outside the frame"
            ),
            E::ArityMismatch {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: arity mismatch (expected {expected}, found {found})"
            ),
            E::JumpTargetOutOfRange { func, pc, target } => write!(
                f,
                "function {func} instr {pc}: jump target {target} out of range"
            ),
            E::InvalidFallthrough { func, pc } => write!(
                f,
                "function {func} instr {pc}: reachable path falls through past the code"
            ),
            E::UseOfUninitializedRegister { func, pc, reg } => write!(
                f,
                "function {func} instr {pc}: read of uninitialized register r{reg}"
            ),
            E::TypeMismatch {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: type mismatch (expected {expected}, found {found})"
            ),
            E::ResourceLimitExceeded { what } => {
                write!(f, "verifier resource budget exceeded: {what}")
            }
            E::SignatureArityMismatch {
                func,
                declared_params,
                arity,
            } => write!(
                f,
                "function {func}: signature declares {declared_params} parameters but arity is {arity}"
            ),
            E::CallArgTypeMismatch {
                func,
                pc,
                arg,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: call argument {arg} type mismatch (expected {expected}, found {found})"
            ),
            E::ReturnTypeMismatch {
                func,
                pc,
                expected,
                found,
            } => write!(
                f,
                "function {func} instr {pc}: return type mismatch (expected {expected}, found {found})"
            ),
            E::MissingReturnValue { func, pc } => write!(
                f,
                "function {func} instr {pc}: missing return value for a non-Unit function"
            ),
            E::CompositeContract { func, pc, what } => {
                write!(f, "function {func} instr {pc}: composite contract violated ({what})")
            }
            E::TypeDefMalformed { what } => {
                write!(f, "malformed type-definition section ({what})")
            }
            E::InstanceMalformed { what } => {
                write!(f, "malformed instance table ({what})")
            }
            E::UnsupportedGenerics { what } => {
                write!(f, "generic construct not yet verifiable in this build ({what})")
            }
        }
    }
}

impl std::error::Error for VerifyError {}

// ---- VM obligations (not errors): checks the v1 format cannot settle statically ----------

/// A check the verifier could **not** establish statically and that the future VM (M0.4) **must**
/// perform at runtime. Recorded explicitly so no gap is left to silent assumption; it is never a
/// reason to interpret a value unsafely (definite initialization is still guaranteed).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VmObligation {
    /// A typed instruction (or a return) reads a register whose type is not statically known — under
    /// v2 (ADR-0025) this is a **join of two different concrete types**, not a parameter or call
    /// result (those are now typed from the signatures). The VM must check the runtime type.
    DynamicTypeCheck {
        func: u32,
        pc: u32,
        reg: u32,
        expected: ValTy,
    },
    /// A call has at least one argument whose type is not statically known, **or** it is a native
    /// call whose parameter types the registry does not pin down (e.g. variadic `print`, BC-05). The
    /// VM must check each argument in `[base, base + argc)` against the callee's/native's runtime
    /// contract before the call. One aggregate obligation per call (BC-04 bulk accounting).
    CallArgumentTypes {
        func: u32,
        pc: u32,
        base: u32,
        argc: u16,
    },
    /// **Reserved, no longer emitted under v2.** A call result type is now statically known from the
    /// callee's (or native's) declared return type, so no runtime obligation is recorded for it. Kept
    /// as a contract variant for stability; a future format change could reintroduce its use.
    CallReturnType { func: u32, pc: u32 },
}

// ---- Verification witness ---------------------------------------------------------------

/// Proof that a module passed verification **against a specific native registry**.
///
/// It borrows **both** the module and the registry **immutably** for `'a`, so neither can be mutated
/// or replaced while the witness exists — verification cannot be silently invalidated by a later
/// change to either (VP12/VP16). Its fields are private and there is no public constructor, so a
/// witness can only be produced by [`verify`]; it cannot be forged, and its obligations cannot be
/// removed or altered by a consumer (they are exposed only as a shared slice).
///
/// A future VM must (a) require a `Verified` to execute, (b) execute against a registry **equal** to
/// [`Verified::natives`] (compare with `==`), and (c) discharge every [`Verified::obligations`]
/// entry. An undischarged obligation is **not** a guarantee of safe execution (see the execution-boundary contract).
///
/// A witness cannot be forged — its fields are private, so this does not compile:
/// ```compile_fail
/// use pura_bytecode::Verified;
/// let _ = Verified { module: todo!(), natives: todo!(), obligations: Vec::new() };
/// ```
///
/// The module cannot be mutated while a witness borrows it, so this does not compile either:
/// ```compile_fail
/// use pura_bytecode::{verify, BytecodeModule, NativeRegistry};
/// let mut m = BytecodeModule::new();
/// let reg = NativeRegistry::new();
/// let v = verify(&m, &reg).unwrap();
/// m.functions.clear(); // cannot mutate: still borrowed by the witness
/// let _ = v.module();
/// ```
#[derive(Debug)]
pub struct Verified<'a> {
    module: &'a BytecodeModule,
    natives: &'a NativeRegistry,
    obligations: Vec<VmObligation>,
}

impl<'a> Verified<'a> {
    /// The verified module (shared, immutable).
    #[must_use]
    pub fn module(&self) -> &'a BytecodeModule {
        self.module
    }

    /// The native registry this module was verified against. The VM must execute against a registry
    /// equal to this one (`==`), so the native contracts at execution match those at verification.
    #[must_use]
    pub fn natives(&self) -> &'a NativeRegistry {
        self.natives
    }

    /// The runtime checks the VM must still perform (empty does **not** mean "no runtime checks" —
    /// it means none were *newly* required beyond the instruction contracts). Exposed as a shared
    /// slice: a consumer cannot remove or tamper with them.
    #[must_use]
    pub fn obligations(&self) -> &[VmObligation] {
        &self.obligations
    }
}

// ---- Abstract state ---------------------------------------------------------------------

/// The abstract type of an initialized register. Two-point lattice: a concrete `Ty(_)` ⊐ `Unknown`
/// (initialized but with a type the v1 format does not pin down — a parameter, a call result, or a
/// join of two different concrete types). "Not yet reached in the fixpoint" is represented outside
/// `AbsTy` (by a `None` frame — see [`FrameMap`]), so there is no `Top` variant to leak into a read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum AbsTy {
    Ty(ValTy),
    Unknown,
}

fn absty_meet(a: AbsTy, b: AbsTy) -> AbsTy {
    match (a, b) {
        (AbsTy::Ty(p), AbsTy::Ty(q)) if p == q => AbsTy::Ty(p),
        _ => AbsTy::Unknown,
    }
}

/// The abstract state of a frame as a **sparse** map: a register index is present iff it was written
/// in the function **body**. Function parameters are *not* stored here; they are an implicit baseline
/// (`r < arity` ⇒ initialized, type `Unknown`), resolved by [`classify`]. This keeps every analysis
/// structure proportional to the **code**, never to `num_registers` or a register index magnitude, so
/// a module declaring a huge `num_registers` (possible for a directly-constructed module) cannot make
/// the verifier allocate a huge frame (VP13).
type FrameMap = std::collections::HashMap<u32, AbsTy>;

/// Classifies register `r` in a frame: `Some(ty)` if definitely initialized, `None` if uninitialized.
/// A body-written register takes the type recorded in the map; otherwise the **parameter baseline**
/// applies — under v2 (ADR-0025) a parameter register `r < params.len()` is initialized with its
/// *declared* type `params[r]` (not `Unknown` as in v1). `params.len()` equals the function's arity
/// (checked up front), so the length is the authoritative parameter-count bound.
fn classify(map: &FrameMap, r: u32, params: &[ValTy]) -> Option<AbsTy> {
    if let Some(t) = map.get(&r) {
        Some(*t)
    } else if (r as usize) < params.len() {
        Some(AbsTy::Ty(params[r as usize]))
    } else {
        None
    }
}

/// Meets `incoming` into `slot` (intersection semantics over body-written registers), returning
/// whether `slot` changed. `None` is the top (unreached) element: the first meet adopts `incoming`.
/// A register present on only one side is dropped (uninitialized on the other path); the parameter
/// baseline is identical on all paths, so it never needs storing.
fn meet_into(slot: &mut Option<FrameMap>, incoming: &FrameMap) -> bool {
    match slot {
        None => {
            *slot = Some(incoming.clone());
            true
        }
        Some(cur) => {
            let mut changed = false;
            cur.retain(|k, cur_ty| match incoming.get(k) {
                None => {
                    changed = true;
                    false // present on only one path → uninitialized at the join
                }
                Some(&in_ty) => {
                    let m = absty_meet(*cur_ty, in_ty);
                    if m != *cur_ty {
                        *cur_ty = m;
                        changed = true;
                    }
                    true
                }
            });
            changed
        }
    }
}

// ---- Public entry point -----------------------------------------------------------------

/// Verifies a whole module against an injected [`NativeRegistry`].
///
/// # Errors
/// Returns the first [`VerifyError`] found. On success, returns a [`Verified`] witness plus any
/// [`VmObligation`]s the runtime must still discharge.
pub fn verify<'a>(
    module: &'a BytecodeModule,
    natives: &'a NativeRegistry,
) -> Result<Verified<'a>, VerifyError> {
    verify_with_limits(module, natives, &VerifyLimits::default())
}

/// Like [`verify`], but with an explicit [`VerifyLimits`] admissibility budget. The total
/// instruction count and the fixpoint work are bounded; exceeding either is a controlled
/// [`VerifyError::ResourceLimitExceeded`].
///
/// # Errors
/// Any [`VerifyError`], including `ResourceLimitExceeded` when the budget is reached.
pub fn verify_with_limits<'a>(
    module: &'a BytecodeModule,
    natives: &'a NativeRegistry,
    limits: &VerifyLimits,
) -> Result<Verified<'a>, VerifyError> {
    let n_consts = module.consts.len();
    let mut obligations = Vec::new();

    // Bound the total instruction count up front (before the analyses).
    let total_instructions: u64 = module.functions.iter().map(|f| f.code.len() as u64).sum();
    if total_instructions > limits.max_total_instructions {
        return Err(VerifyError::ResourceLimitExceeded {
            what: "total instructions",
        });
    }

    // transitional gate (removed once generic verification is implemented): fail-closed reject of any generic construct, before any
    // typing, so the non-generic typing path below only ever sees a non-generic module.
    reject_generics(module)?;

    // Type-definition section well-formedness: composite references in range, and the definition graph
    // is a DAG (no recursive composite types — D-5). Done once, before the per-function analyses.
    check_type_defs(&module.type_defs)?;
    // Equatable capability per type-def, derived once over the now-acyclic graph.
    let type_equatable = compute_type_equatable(&module.type_defs);
    // Frozen canonical universe (format v4): validate the instance table and precompute each instance's
    // resolved component types once. For the non-generic subset the serialized table is already the
    // complete closure (no generated instantiations), so no closure expansion is needed yet.
    let universe = build_universe(module, &type_equatable)?;

    // Function arities, for validating `Call` against its callee (independent of call order).
    let func_arities: Vec<u16> = module.functions.iter().map(|f| f.arity).collect();
    // The static type of each constant (used to type `LoadConst` results).
    let const_types: Vec<ValTy> = module.consts.entries().iter().map(const_ty).collect();

    // Authoritative signatures (v4): each function's declared parameter/return types, resolved once from
    // the open-`TypeExpr` signature (closed in the non-generic subset) so the per-function analyses can
    // (a) type the parameter baseline, (b) type call results from the callee's declared return, and
    // (c) reject a statically-wrong call argument or return. Signature/arity self-consistency is checked
    // here, before any dataflow, so the analyses may rely on `params_ty.len() == arity`.
    let mut func_params: Vec<Vec<ValTy>> = Vec::with_capacity(module.functions.len());
    let mut func_rets: Vec<ValTy> = Vec::with_capacity(module.functions.len());
    for (fi, func) in module.functions.iter().enumerate() {
        if func.params_ty.len() != func.arity as usize {
            return Err(VerifyError::SignatureArityMismatch {
                func: fi as u32,
                declared_params: func.params_ty.len() as u32,
                arity: u32::from(func.arity),
            });
        }
        let mut ps = Vec::with_capacity(func.params_ty.len());
        for t in &func.params_ty {
            ps.push(universe.resolve(t)?);
        }
        func_params.push(ps);
        func_rets.push(universe.resolve(&func.ret_ty)?);
    }

    let mut work: u64 = 0;
    for (fi, func) in module.functions.iter().enumerate() {
        let fi = fi as u32;
        verify_function(
            func,
            fi,
            n_consts,
            &func_arities,
            &func_params,
            &func_rets,
            &const_types,
            &universe,
            natives,
            limits,
            &mut work,
            &mut obligations,
        )?;
    }

    Ok(Verified {
        module,
        natives,
        obligations,
    })
}

/// Validates the type-definition section: every composite field/payload reference is in range, and the
/// definition graph is a **DAG** (no direct or indirect recursion — D-5). Iterative DFS (3-color) so a
/// deep but acyclic chain cannot overflow the stack.
fn check_type_defs(type_defs: &[TypeDef]) -> Result<(), VerifyError> {
    let n = type_defs.len();
    // Adjacency: def i → the type-def indices it references through composite field/payload slots
    // (closed `App(base, [])` references, v4 non-generic subset). The gate guarantees no open slots here.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, d) in type_defs.iter().enumerate() {
        for j in typedef_composite_refs(d) {
            if j >= n {
                return Err(VerifyError::TypeDefMalformed {
                    what: "composite reference index out of range",
                });
            }
            adj[i].push(j);
        }
    }
    // 0 = white (unvisited), 1 = gray (on the current path), 2 = black (finished).
    let mut color = vec![0u8; n];
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        color[start] = 1;
        while let Some(&(node, idx)) = stack.last() {
            if idx < adj[node].len() {
                stack.last_mut().unwrap().1 += 1;
                let c = adj[node][idx];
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

/// The **composite base** type-def indices a type-def references through its field/payload slots
/// (closed `App(base, [])`, v4 non-generic subset). Primitives contribute no reference. The gate
/// guarantees slots are closed (`Prim` or zero-arg `App`), so an `App`'s `base` is the full reference.
fn typedef_composite_refs(def: &TypeDef) -> Vec<usize> {
    let slots: Vec<&TypeExpr> = match def {
        TypeDef::Record { fields, .. } => fields.iter().map(|(_, t)| t).collect(),
        TypeDef::Enum { variants, .. } => variants.iter().flat_map(|v| v.payloads.iter()).collect(),
    };
    slots
        .iter()
        .filter_map(|t| match t {
            TypeExpr::App { base, .. } => Some(*base as usize),
            _ => None,
        })
        .collect()
}

/// Derives, **once**, whether each type-def is `Equatable`: every field / variant-payload component type is
/// Equatable (all primitives are Equatable; a composite recurses). Memoized per index via an **explicit-stack
/// post-order** walk — no native recursion — over the graph already proven **acyclic** and in-range by
/// [`check_type_defs`], so it is O(N + components) and cannot overflow (R3). Called once per module verify.
fn compute_type_equatable(type_defs: &[TypeDef]) -> Vec<bool> {
    let n = type_defs.len();
    let mut eq: Vec<Option<bool>> = vec![None; n];
    for start in 0..n {
        if eq[start].is_some() {
            continue;
        }
        let mut stack = vec![start];
        while let Some(&i) = stack.last() {
            if eq[i].is_some() {
                stack.pop();
                continue;
            }
            let refs = typedef_composite_refs(&type_defs[i]);
            // Resolve any not-yet-computed composite child first (post-order); the acyclic guarantee means
            // this terminates without a visiting/cycle guard.
            let pending = refs.iter().copied().find(|&j| eq[j].is_none());
            if let Some(child) = pending {
                stack.push(child);
                continue;
            }
            // All composite children resolved: Equatable iff every composite component is Equatable
            // (primitives are Equatable, so they impose no constraint).
            let result = refs.iter().all(|&j| eq[j] == Some(true));
            eq[i] = Some(result);
            stack.pop();
        }
    }
    eq.into_iter().map(|o| o.unwrap_or(false)).collect()
}

// ---- v4 generics: frozen universe + closed resolution (non-generic subset) --------------

/// The `ValTy` of a primitive leaf.
fn val_ty_of_prim(p: PrimTy) -> ValTy {
    match p {
        PrimTy::Unit => ValTy::Unit,
        PrimTy::Bool => ValTy::Bool,
        PrimTy::Int => ValTy::Int,
        PrimTy::Float => ValTy::Float,
        PrimTy::Str => ValTy::Str,
    }
}

/// **transitional fail-closed generic gate (removed once generic verification is implemented).** Rejects any module that uses a generic
/// construct, because the generic-verification path (frozen-universe closure, growth check, universal
/// entailment, shared-body verification) is not implemented yet. **Comprehensive by design
/// (defense in depth):** every generic entry point is covered, so a generic module is always rejected here
/// and can never fall through to the non-generic typing path (which would mis-handle it). When generic verification
/// lands, this gate is deleted and replaced by real generic verification.
fn reject_generics(module: &BytecodeModule) -> Result<(), VerifyError> {
    for d in &module.type_defs {
        if !d.params().is_empty() {
            return Err(VerifyError::UnsupportedGenerics {
                what: "generic type definition",
            });
        }
        let slots: Vec<&TypeExpr> = match d {
            TypeDef::Record { fields, .. } => fields.iter().map(|(_, t)| t).collect(),
            TypeDef::Enum { variants, .. } => {
                variants.iter().flat_map(|v| v.payloads.iter()).collect()
            }
        };
        for s in slots {
            reject_open_type_expr(s)?;
        }
    }
    for f in &module.functions {
        if !f.generic_params.is_empty() {
            return Err(VerifyError::UnsupportedGenerics {
                what: "generic function",
            });
        }
        if !f.type_exprs.is_empty() {
            return Err(VerifyError::UnsupportedGenerics {
                what: "function open-type-expr table",
            });
        }
        for t in f.params_ty.iter().chain(std::iter::once(&f.ret_ty)) {
            reject_open_type_expr(t)?;
        }
        for instr in &f.code {
            match instr {
                Instr::Call { targs, .. } if !targs.is_empty() => {
                    return Err(VerifyError::UnsupportedGenerics {
                        what: "generic call type arguments",
                    });
                }
                Instr::ValueEq { .. } => {
                    return Err(VerifyError::UnsupportedGenerics { what: "ValueEq" });
                }
                Instr::ValueCmp { .. } => {
                    return Err(VerifyError::UnsupportedGenerics { what: "ValueCmp" });
                }
                Instr::NewRecord {
                    ty: TypeRef::Open(_),
                    ..
                }
                | Instr::NewEnum {
                    ty: TypeRef::Open(_),
                    ..
                } => {
                    return Err(VerifyError::UnsupportedGenerics {
                        what: "open-TypeRef construction",
                    });
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// Reject a `TypeExpr` that is open (mentions a `Param`) or is a parameterized application (an `App`
/// with arguments). In the non-generic subset every slot/signature is `Prim` or a zero-arg `App(base, [])`.
fn reject_open_type_expr(te: &TypeExpr) -> Result<(), VerifyError> {
    match te {
        TypeExpr::Prim(_) => Ok(()),
        TypeExpr::App { args, .. } if args.is_empty() => Ok(()),
        TypeExpr::Param(_) => Err(VerifyError::UnsupportedGenerics {
            what: "open type parameter",
        }),
        TypeExpr::App { .. } => Err(VerifyError::UnsupportedGenerics {
            what: "parameterized type application",
        }),
    }
}

/// The resolved, per-instance component types of the frozen universe (non-generic subset). Each
/// vector is indexed by `TypeInstanceId` (= the module instance-table index). Built once per verify.
struct Universe {
    is_record: Vec<bool>,
    is_enum: Vec<bool>,
    /// Record instances: the resolved `ValTy` of each field, in declaration order (empty for enums).
    fields: Vec<Vec<ValTy>>,
    /// Enum instances: per-variant resolved payload `ValTy`s (empty for records).
    variants: Vec<Vec<Vec<ValTy>>>,
    /// Whether each instance's type is `Equatable`.
    equatable: Vec<bool>,
    /// Canonical `InstanceEntry` → `TypeInstanceId`, for resolving closed signature/construction types.
    frozen: HashMap<InstanceEntry, u32>,
}

impl Universe {
    /// Resolve a closed signature/operand `TypeExpr` to a `ValTy` against this frozen universe.
    fn resolve(&self, te: &TypeExpr) -> Result<ValTy, VerifyError> {
        resolve_closed(te, &self.frozen)
    }
}

/// Validate the instance table and precompute each instance's resolved component types (non-generic
/// subset: every instance is `App(non_generic_base, [])`, so substitution is the identity).
/// Fails closed on a malformed instance or an unresolved component type.
fn build_universe(
    module: &BytecodeModule,
    type_equatable: &[bool],
) -> Result<Universe, VerifyError> {
    let typedefs = &module.type_defs;
    let n_typedefs = typedefs.len();
    // Frozen map: canonical `InstanceEntry` → `TypeInstanceId`. The decoder already deduplicated the
    // table and enforced `InstanceRef < self`, so structural equality is canonical equality.
    let mut frozen: HashMap<InstanceEntry, u32> = HashMap::new();
    for (i, e) in module.instances.iter().enumerate() {
        if (e.base as usize) >= n_typedefs {
            return Err(VerifyError::InstanceMalformed {
                what: "instance base out of range",
            });
        }
        if e.args.len() != typedefs[e.base as usize].n_params() {
            return Err(VerifyError::InstanceMalformed {
                what: "instance argument count does not match the base's parameter count",
            });
        }
        frozen.insert(e.clone(), i as u32);
    }
    let mut is_record = Vec::with_capacity(module.instances.len());
    let mut is_enum = Vec::with_capacity(module.instances.len());
    let mut fields = Vec::with_capacity(module.instances.len());
    let mut variants = Vec::with_capacity(module.instances.len());
    let mut equatable = Vec::with_capacity(module.instances.len());
    for e in &module.instances {
        let g = e.base as usize;
        equatable.push(type_equatable[g]);
        match &typedefs[g] {
            TypeDef::Record { fields: fs, .. } => {
                is_record.push(true);
                is_enum.push(false);
                let mut rf = Vec::with_capacity(fs.len());
                for (_, te) in fs {
                    rf.push(resolve_closed(te, &frozen)?);
                }
                fields.push(rf);
                variants.push(Vec::new());
            }
            TypeDef::Enum { variants: vs, .. } => {
                is_record.push(false);
                is_enum.push(true);
                fields.push(Vec::new());
                let mut ev = Vec::with_capacity(vs.len());
                for v in vs {
                    let mut pv = Vec::with_capacity(v.payloads.len());
                    for te in &v.payloads {
                        pv.push(resolve_closed(te, &frozen)?);
                    }
                    ev.push(pv);
                }
                variants.push(ev);
            }
        }
    }
    Ok(Universe {
        is_record,
        is_enum,
        fields,
        variants,
        equatable,
        frozen,
    })
}

/// Resolve a **closed** `TypeExpr` (non-generic subset: `Prim` or `App(base, [])`) to a `ValTy`,
/// canonicalizing a composite and **looking it up** in the frozen table. An absent instance is a
/// fail-closed `InstanceMalformed` (the verify-time analogue of the runtime `InstanceNotFound`);
/// an open `Param` is unreachable after the gate but is rejected rather than assumed.
fn resolve_closed(
    te: &TypeExpr,
    frozen: &HashMap<InstanceEntry, u32>,
) -> Result<ValTy, VerifyError> {
    match te {
        TypeExpr::Prim(p) => Ok(val_ty_of_prim(*p)),
        TypeExpr::App { base, args } => {
            let mut ia = Vec::with_capacity(args.len());
            for a in args {
                ia.push(closed_arg(a, frozen)?);
            }
            let key = InstanceEntry {
                base: *base,
                args: ia,
            };
            frozen
                .get(&key)
                .map(|id| ValTy::Composite(*id))
                .ok_or(VerifyError::InstanceMalformed {
                    what: "type not present in the frozen instance universe",
                })
        }
        TypeExpr::Param(_) => Err(VerifyError::UnsupportedGenerics {
            what: "open type parameter in resolution",
        }),
    }
}

/// A reusable resolver from a module's frozen instance table (the single closed-`TypeExpr`→`ValTy`
/// resolution used by **both** the verifier and the VM, so the two never diverge). Construct it from a
/// module whose instance table is already valid (e.g. a `Verified` module), then resolve closed
/// signature/operand types. A composite resolves to `ValTy::Composite(TypeInstanceId)`; an unresolvable
/// or open expression yields `None`.
pub struct TypeResolver {
    frozen: HashMap<InstanceEntry, u32>,
}

impl TypeResolver {
    /// Build the resolver from a module's instance table. (No validation — intended for an
    /// already-verified module; `build_universe` performs the validation during verification.)
    #[must_use]
    pub fn new(module: &BytecodeModule) -> Self {
        let frozen = module
            .instances
            .iter()
            .enumerate()
            .map(|(i, e)| (e.clone(), i as u32))
            .collect();
        TypeResolver { frozen }
    }

    /// Resolve a closed `TypeExpr` to its `ValTy`, or `None` if it is open or references an instance not
    /// in the frozen table.
    #[must_use]
    pub fn resolve(&self, te: &TypeExpr) -> Option<ValTy> {
        resolve_closed(te, &self.frozen).ok()
    }
}

/// Canonicalize a closed `TypeExpr` argument into an `InstanceArg` (for the frozen-table key).
fn closed_arg(
    te: &TypeExpr,
    frozen: &HashMap<InstanceEntry, u32>,
) -> Result<InstanceArg, VerifyError> {
    match te {
        TypeExpr::Prim(p) => Ok(InstanceArg::Prim(*p)),
        TypeExpr::App { .. } => match resolve_closed(te, frozen)? {
            ValTy::Composite(id) => Ok(InstanceArg::InstanceRef(id)),
            _ => Err(VerifyError::InstanceMalformed {
                what: "non-composite instance argument",
            }),
        },
        TypeExpr::Param(_) => Err(VerifyError::UnsupportedGenerics {
            what: "open type parameter argument",
        }),
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_function(
    func: &FunctionChunk,
    fi: u32,
    n_consts: usize,
    func_arities: &[u16],
    func_params: &[Vec<ValTy>],
    func_rets: &[ValTy],
    const_types: &[ValTy],
    universe: &Universe,
    natives: &NativeRegistry,
    limits: &VerifyLimits,
    work: &mut u64,
    obligations: &mut Vec<VmObligation>,
) -> Result<(), VerifyError> {
    let n = func.code.len();
    if n == 0 {
        return Err(VerifyError::EmptyFunctionCode { func: fi });
    }
    let nreg = func.num_registers;
    // This function's own parameter types (the typed baseline) and declared return type.
    let params = &func_params[fi as usize];
    let ret = func_rets[fi as usize];

    // (1) Structural validity of every instruction, including unreachable ones.
    for (pc, instr) in func.code.iter().enumerate() {
        check_structural(
            instr,
            fi,
            pc as u32,
            n,
            nreg,
            n_consts,
            func_arities,
            natives,
        )?;
    }

    // (2) Control flow: reachability + no invalid fallthrough past the code.
    let reachable = analyze_reachability(func, fi)?;

    // (3)+(4) Definite initialization (fixpoint, budgeted) and static type checks. The parameter
    // baseline and call-result types come from the v2 signatures.
    let in_states = init_fixpoint(
        func,
        &reachable,
        params,
        const_types,
        func_rets,
        universe,
        natives,
        limits,
        work,
    )?;
    check_reads_and_types(
        func,
        fi,
        ret,
        &reachable,
        &in_states,
        params,
        func_params,
        universe,
        limits,
        work,
        obligations,
    )?;

    Ok(())
}

/// The static type of a constant.
fn const_ty(c: &crate::Const) -> ValTy {
    match c {
        crate::Const::Int(_) => ValTy::Int,
        crate::Const::Float(_) => ValTy::Float,
        crate::Const::Str(_) => ValTy::Str,
        crate::Const::Bool(_) => ValTy::Bool,
        crate::Const::Unit => ValTy::Unit,
    }
}

// ---- (1) Structural validity ------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn check_structural(
    instr: &Instr,
    fi: u32,
    pc: u32,
    code_len: usize,
    nreg: u32,
    n_consts: usize,
    func_arities: &[u16],
    natives: &NativeRegistry,
) -> Result<(), VerifyError> {
    // Every register operand must lie within the frame.
    for &r in &registers_of(instr) {
        if r >= nreg {
            return Err(VerifyError::RegisterOutOfFrame {
                func: fi,
                pc,
                reg: r,
                num_registers: nreg,
            });
        }
    }
    match *instr {
        Instr::LoadConst { k, .. } if !const_in_range(k, n_consts) => {
            return Err(VerifyError::ConstIndexOutOfRange { func: fi, pc });
        }
        Instr::Jump { target } if !offset_in_range(target, code_len) => {
            return Err(VerifyError::JumpTargetOutOfRange {
                func: fi,
                pc,
                target: target.0,
            });
        }
        Instr::JumpIfFalse { target, .. } if !offset_in_range(target, code_len) => {
            return Err(VerifyError::JumpTargetOutOfRange {
                func: fi,
                pc,
                target: target.0,
            });
        }
        Instr::Call {
            func: callee,
            base,
            argc,
            ..
        } => {
            if !func_in_range(callee, func_arities.len()) {
                return Err(VerifyError::FuncIndexOutOfRange { func: fi, pc });
            }
            let expected = func_arities[callee.0 as usize];
            if argc != expected {
                return Err(VerifyError::ArityMismatch {
                    func: fi,
                    pc,
                    expected: u32::from(expected),
                    found: u32::from(argc),
                });
            }
            check_arg_range(base.0, argc, nreg, fi, pc)?;
        }
        Instr::CallNative {
            native, base, argc, ..
        } => {
            match natives.get(native.0 as usize) {
                None => return Err(VerifyError::NativeIndexOutOfRange { func: fi, pc }),
                Some(sig) => check_native_arity(sig, argc, fi, pc)?,
            }
            check_arg_range(base.0, argc, nreg, fi, pc)?;
        }
        _ => {}
    }
    Ok(())
}

/// Validates a call's argument window `[base, base + argc)` with 64-bit arithmetic so the sum
/// cannot wrap, and requires it to fit within the frame.
fn check_arg_range(base: u32, argc: u16, nreg: u32, fi: u32, pc: u32) -> Result<(), VerifyError> {
    let end = u64::from(base) + u64::from(argc);
    if end > u64::from(nreg) {
        return Err(VerifyError::ArgRangeOutOfFrame { func: fi, pc });
    }
    Ok(())
}

fn check_native_arity(sig: &NativeSig, argc: u16, fi: u32, pc: u32) -> Result<(), VerifyError> {
    let ok = match sig.arity {
        NativeArity::Fixed(n) => argc == n,
        NativeArity::AtLeast(min) => argc >= min,
    };
    if ok {
        Ok(())
    } else {
        let expected = match sig.arity {
            NativeArity::Fixed(n) => u32::from(n),
            NativeArity::AtLeast(min) => u32::from(min),
        };
        Err(VerifyError::ArityMismatch {
            func: fi,
            pc,
            expected,
            found: u32::from(argc),
        })
    }
}

// ---- (2) Control-flow analysis ----------------------------------------------------------

/// Successor instruction indices of `pc`. `Return` terminates (no successors); `Jump` goes to its
/// target; `JumpIfFalse` branches to the fallthrough and the target; everything else falls through.
/// A successor equal to `code_len` denotes an (invalid) fallthrough past the end.
fn successors(instr: &Instr, pc: usize) -> Vec<usize> {
    match instr {
        Instr::Return { .. } => vec![],
        Instr::Jump { target } => vec![target.0 as usize],
        Instr::JumpIfFalse { target, .. } => vec![pc + 1, target.0 as usize],
        // A match dispatch always branches: every arm target plus the mandatory default. It never
        // falls through, so `pc + 1` is NOT a successor.
        Instr::MatchDispatch { arms, default, .. } => {
            let mut s: Vec<usize> = arms.iter().map(|(_, t)| t.0 as usize).collect();
            s.push(default.0 as usize);
            s
        }
        _ => vec![pc + 1],
    }
}

/// BFS reachability from the entry (instruction 0). Rejects any reachable fallthrough past the end
/// of the code. Jump targets are already range-checked structurally, so a successor `>= code_len`
/// can only be a fallthrough.
fn analyze_reachability(func: &FunctionChunk, fi: u32) -> Result<Vec<bool>, VerifyError> {
    let n = func.code.len();
    let mut reachable = vec![false; n];
    let mut queue = VecDeque::new();
    reachable[0] = true;
    queue.push_back(0usize);
    while let Some(pc) = queue.pop_front() {
        for s in successors(&func.code[pc], pc) {
            if s >= n {
                return Err(VerifyError::InvalidFallthrough {
                    func: fi,
                    pc: pc as u32,
                });
            }
            if !reachable[s] {
                reachable[s] = true;
                queue.push_back(s);
            }
        }
    }
    Ok(reachable)
}

// ---- (3) Definite-initialization fixpoint -----------------------------------------------

/// Computes, for every reachable instruction, the frame on entry: the body-written registers
/// definitely initialized on all reachable paths reaching it, with their abstract types (parameters
/// are the implicit baseline, not stored). This is a monotone "must" analysis (meet = intersection),
/// so the worklist converges regardless of processing order; backedges/loops — **including a backedge
/// to the entry instruction** — are handled by iterating to a fixpoint. The entry's in-state is
/// seeded empty and is itself meet-updated if a backedge targets it, which correctly requires a
/// register read at the header to be initialized on the entry path **and** every backedge.
#[allow(clippy::too_many_arguments)]
fn init_fixpoint(
    func: &FunctionChunk,
    reachable: &[bool],
    params: &[ValTy],
    const_types: &[ValTy],
    func_rets: &[ValTy],
    universe: &Universe,
    natives: &NativeRegistry,
    limits: &VerifyLimits,
    work: &mut u64,
) -> Result<Vec<Option<FrameMap>>, VerifyError> {
    let n = func.code.len();

    // in_states[0] = entry (empty: only the parameter baseline, which is implicit). Other reachable
    // nodes start at `None` (top/unreached) so their first meet adopts a predecessor's out-state.
    let mut in_states: Vec<Option<FrameMap>> = vec![None; n];
    in_states[0] = Some(FrameMap::new());

    let mut queue: VecDeque<usize> = VecDeque::new();
    queue.push_back(0);
    let mut in_queue = vec![false; n];
    in_queue[0] = true;

    while let Some(pc) = queue.pop_front() {
        in_queue[pc] = false;
        let in_map = match &in_states[pc] {
            Some(m) => m.clone(),
            None => continue, // not yet reached in the fixpoint
        };
        // Budget **effective work**, not just iterations (R14): a visit's cost is the transfer plus a
        // meet over each successor, each proportional to the frame-map size. Charge `1 + entries`
        // per successor meet so the budget tracks real analysis work (clones/intersections), not the
        // visit count alone.
        let out = transfer(
            &func.code[pc],
            &in_map,
            params,
            const_types,
            func_rets,
            universe,
            natives,
        );
        let visit_cost = 1 + (out.len() as u64) * (successors(&func.code[pc], pc).len() as u64);
        *work = work.saturating_add(visit_cost.max(1));
        if *work > limits.max_fixpoint_work {
            return Err(VerifyError::ResourceLimitExceeded {
                what: "fixpoint work",
            });
        }
        for s in successors(&func.code[pc], pc) {
            if s >= n || !reachable[s] {
                continue;
            }
            let changed = meet_into(&mut in_states[s], &out);
            if changed && !in_queue[s] {
                in_queue[s] = true;
                queue.push_back(s);
            }
        }
    }
    Ok(in_states)
}

/// The out-state of an instruction: its in-state with the destination register (if any) recorded as
/// initialized with the instruction's result type. (Read legality is checked separately, after the
/// fixpoint.) `params` lets `Move` propagate a parameter's declared type; `func_rets`/`natives` let a
/// call result take its callee's declared return type (v2, ADR-0025) — never `Unknown` now.
fn transfer(
    instr: &Instr,
    in_map: &FrameMap,
    params: &[ValTy],
    const_types: &[ValTy],
    func_rets: &[ValTy],
    universe: &Universe,
    natives: &NativeRegistry,
) -> FrameMap {
    let mut out = in_map.clone();
    match *instr {
        Instr::LoadConst { dst, k } => {
            // The constant index was validated structurally, so this lookup is in range; the result
            // register takes the constant's static type.
            let ty = const_types
                .get(k.0 as usize)
                .map_or(AbsTy::Unknown, |t| AbsTy::Ty(*t));
            out.insert(dst.0, ty);
        }
        Instr::Move { dst, src } => {
            // Propagate the source's type: a body write (in the map) or the typed parameter baseline;
            // an uninitialized source yields `Unknown` here but is rejected in the read pass.
            let ty = classify(&out, src.0, params).unwrap_or(AbsTy::Unknown);
            out.insert(dst.0, ty);
        }
        Instr::IntArith { dst, .. } | Instr::NegInt { dst, .. } => {
            out.insert(dst.0, AbsTy::Ty(ValTy::Int));
        }
        Instr::FloatArith { dst, .. } | Instr::NegFloat { dst, .. } => {
            out.insert(dst.0, AbsTy::Ty(ValTy::Float));
        }
        Instr::Not { dst, .. }
        | Instr::IntCmp { dst, .. }
        | Instr::FloatCmp { dst, .. }
        | Instr::BoolEq { dst, .. }
        | Instr::StrEq { dst, .. }
        | Instr::CompositeEq { dst, .. }
        | Instr::ValueEq { dst, .. }
        | Instr::ValueCmp { dst, .. } => {
            // All comparison/equality ops produce a `Bool`. `ValueEq`/`ValueCmp` are rejected by the
            // transitional generic gate before verification reaches here; their dataflow result is still well-defined.
            out.insert(dst.0, AbsTy::Ty(ValTy::Bool));
        }
        Instr::Call { dst, func, .. } => {
            // v2: the callee's declared return type is authoritative. The callee index was validated
            // structurally, so the lookup is in range. The VM enforces the callee actually returns
            // this type (return-boundary check), so trusting it here is sound.
            let ty = func_rets
                .get(func.0 as usize)
                .map_or(AbsTy::Unknown, |t| AbsTy::Ty(*t));
            out.insert(dst.0, ty);
        }
        Instr::CallNative { dst, native, .. } => {
            // The native's declared return type (from the injected registry) is authoritative; the VM
            // enforces the implementation's return contract. Index validated structurally.
            let ty = natives
                .get(native.0 as usize)
                .map_or(AbsTy::Unknown, |s| AbsTy::Ty(s.ret));
            out.insert(dst.0, ty);
        }
        Instr::Jump { .. } | Instr::JumpIfFalse { .. } | Instr::Return { .. } => {}
        // Composite ops (v4): record the destination's result type for the dataflow fixpoint.
        // (Full operand/field-type verification is enforced in `check_reads_and_types`.) A runtime
        // composite's `type_idx` is its `TypeInstanceId`, so `ValTy::Composite` carries the instance id.
        Instr::NewRecord { dst, ty, .. } | Instr::NewEnum { dst, ty, .. } => {
            // The transitional generic gate guarantees `ty` is `TypeRef::Instance`; `Open` yields `Unknown` (unreachable).
            let abs = match ty {
                TypeRef::Instance(i) => AbsTy::Ty(ValTy::Composite(i)),
                TypeRef::Open(_) => AbsTy::Unknown,
            };
            out.insert(dst.0, abs);
        }
        Instr::GetTag { dst, .. } => {
            out.insert(dst.0, AbsTy::Ty(ValTy::Int));
        }
        Instr::GetField {
            dst,
            src,
            field_idx,
        } => {
            // Result type = the resolved field type of the source instance, when `src` is a record
            // instance and the field index is in range; otherwise `Unknown` (the read/type pass reports it).
            let ty = match classify(&out, src.0, params) {
                Some(AbsTy::Ty(ValTy::Composite(ti))) => universe
                    .fields
                    .get(ti as usize)
                    .and_then(|fs| fs.get(field_idx as usize))
                    .map_or(AbsTy::Unknown, |t| AbsTy::Ty(*t)),
                _ => AbsTy::Unknown,
            };
            out.insert(dst.0, ty);
        }
        Instr::GetPayload {
            dst,
            src,
            variant,
            slot,
        } => {
            let ty = match classify(&out, src.0, params) {
                Some(AbsTy::Ty(ValTy::Composite(ti))) => universe
                    .variants
                    .get(ti as usize)
                    .and_then(|vs| vs.get(variant as usize))
                    .and_then(|p| p.get(slot as usize))
                    .map_or(AbsTy::Unknown, |t| AbsTy::Ty(*t)),
                _ => AbsTy::Unknown,
            };
            out.insert(dst.0, ty);
        }
        Instr::SetField { .. } | Instr::MatchDispatch { .. } => {}
    }
    out
}

// ---- (3)+(4) Read legality and static type checks ---------------------------------------

/// Verifies one composite-type instruction against the **bytecode** contract: the operand is a composite
/// of the expected kind, every type-def/field/variant/payload index is in range, a constructor's arity
/// matches its definition, and each field/payload value's static type matches the declared one. It does
/// **not** check binding mutability (`let`/`var`) — that is a semantic-analysis concern and is not
/// represented in the bytecode, so the verifier never presumes it (CTO note). `GetPayload`'s actual
/// variant-tag match is a runtime guard (the value may hold any variant); the verifier checks only that
/// the named variant/slot exist.
fn check_composite_op(
    instr: &Instr,
    state: &FrameMap,
    params: &[ValTy],
    universe: &Universe,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    let err = |what: &'static str| VerifyError::CompositeContract { func: fi, pc, what };
    // The `TypeInstanceId` of an initialized composite register, or a contract error.
    let composite_idx = |reg: u32| -> Result<u32, VerifyError> {
        require_init(state, params, reg, fi, pc)?;
        match classify(state, reg, params) {
            Some(AbsTy::Ty(ValTy::Composite(ti))) => Ok(ti),
            Some(AbsTy::Ty(_)) => Err(err("operand is not a composite")),
            _ => Err(err("operand type is unknown")),
        }
    };
    let check_value_ty = |reg: u32, declared: ValTy| -> Result<(), VerifyError> {
        require_init(state, params, reg, fi, pc)?;
        if classify(state, reg, params) == Some(AbsTy::Ty(declared)) {
            Ok(())
        } else {
            Err(err("field/payload value has the wrong type"))
        }
    };
    // The construction instance id of a `NewRecord`/`NewEnum` `TypeRef` (the gate guarantees `Instance`).
    let construct_idx = |ty: &TypeRef| -> Result<usize, VerifyError> {
        match ty {
            TypeRef::Instance(i) => {
                let i = *i as usize;
                if i >= universe.fields.len() {
                    return Err(err("construction instance index out of range"));
                }
                Ok(i)
            }
            TypeRef::Open(_) => Err(err(
                "open-TypeRef construction is not supported in this build",
            )),
        }
    };
    match instr {
        Instr::NewRecord { ty, field_regs, .. } => {
            let i = construct_idx(ty)?;
            if !universe.is_record[i] {
                return Err(err("NewRecord on a non-record type"));
            }
            let fields = &universe.fields[i];
            if field_regs.len() != fields.len() {
                return Err(err("record constructor arity mismatch"));
            }
            for (reg, declared) in field_regs.iter().zip(fields.iter()) {
                check_value_ty(reg.0, *declared)?;
            }
        }
        Instr::GetField { src, field_idx, .. } => {
            let ti = composite_idx(src.0)? as usize;
            if !universe.is_record[ti] {
                return Err(err("GetField on a non-record"));
            }
            if (*field_idx as usize) >= universe.fields[ti].len() {
                return Err(err("field index out of range"));
            }
        }
        Instr::SetField {
            target,
            field_idx,
            value,
        } => {
            let ti = composite_idx(target.0)? as usize;
            if !universe.is_record[ti] {
                return Err(err("SetField on a non-record"));
            }
            let declared = *universe.fields[ti]
                .get(*field_idx as usize)
                .ok_or_else(|| err("field index out of range"))?;
            check_value_ty(value.0, declared)?;
        }
        Instr::NewEnum {
            ty,
            variant,
            arg_regs,
            ..
        } => {
            let i = construct_idx(ty)?;
            if !universe.is_enum[i] {
                return Err(err("NewEnum on a non-enum type"));
            }
            let payloads = universe.variants[i]
                .get(*variant as usize)
                .ok_or_else(|| err("variant index out of range"))?;
            if arg_regs.len() != payloads.len() {
                return Err(err("enum constructor arity mismatch"));
            }
            for (reg, declared) in arg_regs.iter().zip(payloads.iter()) {
                check_value_ty(reg.0, *declared)?;
            }
        }
        Instr::GetTag { src, .. } => {
            let ti = composite_idx(src.0)? as usize;
            if !universe.is_enum[ti] {
                return Err(err("GetTag on a non-enum"));
            }
        }
        Instr::GetPayload {
            src, variant, slot, ..
        } => {
            let ti = composite_idx(src.0)? as usize;
            if !universe.is_enum[ti] {
                return Err(err("GetPayload on a non-enum"));
            }
            let payloads = universe.variants[ti]
                .get(*variant as usize)
                .ok_or_else(|| err("variant index out of range"))?;
            if (*slot as usize) >= payloads.len() {
                return Err(err("payload slot out of range"));
            }
        }
        Instr::MatchDispatch {
            scrutinee, arms, ..
        } => {
            let ti = composite_idx(scrutinee.0)? as usize;
            if !universe.is_enum[ti] {
                return Err(err("match on a non-enum"));
            }
            let n_variants = universe.variants[ti].len();
            for (tag, _) in arms {
                if (*tag as usize) >= n_variants {
                    return Err(err("match arm tag out of range"));
                }
            }
        }
        Instr::CompositeEq { a, b, .. } => {
            // Both operands must be composites of the SAME canonical instance type (nominal
            // compatibility, consistent with sema `lt == rt`), and that type must be Equatable.
            let ta = composite_idx(a.0)?;
            let tb = composite_idx(b.0)?;
            if ta != tb {
                return Err(err("CompositeEq operands are different composite types"));
            }
            if !universe.equatable[ta as usize] {
                return Err(err("CompositeEq on a non-Equatable composite type"));
            }
        }
        _ => {}
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn check_reads_and_types(
    func: &FunctionChunk,
    fi: u32,
    ret: ValTy,
    reachable: &[bool],
    in_states: &[Option<FrameMap>],
    params: &[ValTy],
    func_params: &[Vec<ValTy>],
    universe: &Universe,
    limits: &VerifyLimits,
    work: &mut u64,
    obligations: &mut Vec<VmObligation>,
) -> Result<(), VerifyError> {
    let empty = FrameMap::new();
    for (pc, instr) in func.code.iter().enumerate() {
        if !reachable[pc] {
            continue; // unreachable code: structurally valid already, no dataflow meaning
        }
        // BC-04: charge this pass against the same verifier work budget as the fixpoint. Each reachable
        // instruction costs 1; a direct/native call additionally costs its argument count twice — the
        // call-site validation scans the argument window once for initialization and once for argument
        // types, so a call with many arguments is accounted for, not free.
        let instr_cost = 1 + match *instr {
            Instr::Call { argc, .. } | Instr::CallNative { argc, .. } => 2 * u64::from(argc),
            _ => 0,
        };
        *work = work.saturating_add(instr_cost);
        if *work > limits.max_fixpoint_work {
            return Err(VerifyError::ResourceLimitExceeded {
                what: "read/type analysis work",
            });
        }
        // A reachable node always has a computed in-state; fall back conservatively otherwise.
        let state = in_states[pc].as_ref().unwrap_or(&empty);
        let pcu = pc as u32;
        // Composite ops (v3) carry operand vectors → checked by a dedicated helper (by reference).
        if matches!(
            instr,
            Instr::NewRecord { .. }
                | Instr::GetField { .. }
                | Instr::SetField { .. }
                | Instr::NewEnum { .. }
                | Instr::GetTag { .. }
                | Instr::GetPayload { .. }
                | Instr::MatchDispatch { .. }
                | Instr::CompositeEq { .. }
        ) {
            check_composite_op(instr, state, params, universe, fi, pcu)?;
            continue;
        }
        match *instr {
            Instr::LoadConst { .. } | Instr::Jump { .. } => {}
            Instr::Return { src } => {
                check_return(state, params, ret, src.map(|r| r.0), fi, pcu, obligations)?;
            }
            Instr::Move { src, .. } => {
                require_init(state, params, src.0, fi, pcu)?;
            }
            Instr::IntArith { a, b, .. } => {
                require_ty(state, params, a.0, ValTy::Int, fi, pcu, obligations)?;
                require_ty(state, params, b.0, ValTy::Int, fi, pcu, obligations)?;
            }
            Instr::FloatArith { a, b, .. } => {
                require_ty(state, params, a.0, ValTy::Float, fi, pcu, obligations)?;
                require_ty(state, params, b.0, ValTy::Float, fi, pcu, obligations)?;
            }
            Instr::NegInt { a, .. } => {
                require_ty(state, params, a.0, ValTy::Int, fi, pcu, obligations)?
            }
            Instr::NegFloat { a, .. } => {
                require_ty(state, params, a.0, ValTy::Float, fi, pcu, obligations)?;
            }
            Instr::Not { a, .. } => {
                require_ty(state, params, a.0, ValTy::Bool, fi, pcu, obligations)?
            }
            Instr::IntCmp { a, b, .. } => {
                require_ty(state, params, a.0, ValTy::Int, fi, pcu, obligations)?;
                require_ty(state, params, b.0, ValTy::Int, fi, pcu, obligations)?;
            }
            Instr::FloatCmp { a, b, .. } => {
                require_ty(state, params, a.0, ValTy::Float, fi, pcu, obligations)?;
                require_ty(state, params, b.0, ValTy::Float, fi, pcu, obligations)?;
            }
            Instr::BoolEq { a, b, .. } => {
                require_ty(state, params, a.0, ValTy::Bool, fi, pcu, obligations)?;
                require_ty(state, params, b.0, ValTy::Bool, fi, pcu, obligations)?;
            }
            Instr::StrEq { a, b, .. } => {
                require_ty(state, params, a.0, ValTy::Str, fi, pcu, obligations)?;
                require_ty(state, params, b.0, ValTy::Str, fi, pcu, obligations)?;
            }
            Instr::JumpIfFalse { cond, .. } => {
                require_ty(state, params, cond.0, ValTy::Bool, fi, pcu, obligations)?;
            }
            Instr::Call {
                base,
                argc,
                func: callee,
                ..
            } => {
                // Index/arity/arg-range validated structurally; here, args must be initialized and —
                // v2 (ADR-0025) — their types reconciled against the callee's declared parameters.
                require_args_init(state, params, base.0, argc, fi, pcu)?;
                let callee_params = &func_params[callee.0 as usize];
                check_call_arg_types(
                    state,
                    params,
                    base.0,
                    argc,
                    callee_params,
                    fi,
                    pcu,
                    obligations,
                )?;
                // The result type is statically known (callee's declared return) → no obligation.
            }
            Instr::CallNative { base, argc, .. } => {
                require_args_init(state, params, base.0, argc, fi, pcu)?;
                // Native parameter types are not in the signature (e.g. variadic `print` accepts any
                // printable argument, BC-05); the VM checks each argument against the native's runtime
                // contract. Recorded as one aggregate obligation per call (BC-04 bulk accounting).
                if argc > 0 {
                    obligations.push(VmObligation::CallArgumentTypes {
                        func: fi,
                        pc: pcu,
                        base: base.0,
                        argc,
                    });
                }
                // The native result type is known from the registry → no obligation.
            }
            // v4 value-polymorphic ops are rejected up-front by the transitional generic gate (generic verification is
            // generic verification). This arm is defense-in-depth (defense in depth): if the gate were ever bypassed, these
            // fail closed here rather than being silently accepted without same-type/Equatable/Comparable
            // verification. Replaced by real verification once generic verification is implemented.
            Instr::ValueEq { .. } => {
                return Err(VerifyError::UnsupportedGenerics { what: "ValueEq" });
            }
            Instr::ValueCmp { .. } => {
                return Err(VerifyError::UnsupportedGenerics { what: "ValueCmp" });
            }
            // Composite ops (v4) carry operand vectors and are checked by `check_composite_op` before
            // this match; they never reach here.
            Instr::NewRecord { .. }
            | Instr::GetField { .. }
            | Instr::SetField { .. }
            | Instr::NewEnum { .. }
            | Instr::GetTag { .. }
            | Instr::GetPayload { .. }
            | Instr::MatchDispatch { .. }
            | Instr::CompositeEq { .. } => unreachable!("composite ops checked above"),
        }
    }
    Ok(())
}

/// Validates a `Return` against the function's declared return type (BC-02, all forms). `src` is the
/// returned register index, or `None` for a value-less return (which yields `Unit` at runtime).
fn check_return(
    state: &FrameMap,
    params: &[ValTy],
    ret: ValTy,
    src: Option<u32>,
    fi: u32,
    pc: u32,
    obligations: &mut Vec<VmObligation>,
) -> Result<(), VerifyError> {
    match src {
        // A value-less return produces `Unit`. Valid iff the function's declared return is `Unit`
        // (the compiler emits this as the implicit/explicit Unit return); otherwise a value is
        // missing for a non-Unit function.
        None => {
            if ret == ValTy::Unit {
                Ok(())
            } else {
                Err(VerifyError::MissingReturnValue { func: fi, pc })
            }
        }
        Some(r) => match classify(state, r, params) {
            Some(AbsTy::Ty(t)) => {
                if t == ret {
                    Ok(())
                } else {
                    Err(VerifyError::ReturnTypeMismatch {
                        func: fi,
                        pc,
                        expected: ret.name(),
                        found: t.name(),
                    })
                }
            }
            // Returned value's type not statically known (a join conflict) → the VM checks it against
            // the declared return at runtime.
            Some(AbsTy::Unknown) => {
                obligations.push(VmObligation::DynamicTypeCheck {
                    func: fi,
                    pc,
                    reg: r,
                    expected: ret,
                });
                Ok(())
            }
            None => Err(VerifyError::UseOfUninitializedRegister {
                func: fi,
                pc,
                reg: r,
            }),
        },
    }
}

/// Reconciles each direct-call argument register against the callee's declared parameter type (v2).
/// A statically-known mismatch is a hard error; an argument whose type is not statically known is
/// recorded once as an aggregate [`VmObligation::CallArgumentTypes`] for the VM to check at runtime.
#[allow(clippy::too_many_arguments)]
fn check_call_arg_types(
    state: &FrameMap,
    params: &[ValTy],
    base: u32,
    argc: u16,
    callee_params: &[ValTy],
    fi: u32,
    pc: u32,
    obligations: &mut Vec<VmObligation>,
) -> Result<(), VerifyError> {
    let mut any_unknown = false;
    for i in 0..u32::from(argc) {
        // `base + argc <= num_registers <= u32::MAX` was established structurally, so `base + i`
        // cannot overflow. `callee_params.len() == argc` (arity checked structurally; signature/arity
        // consistency checked up front), so the index is in range; fall back defensively otherwise.
        let Some(&expected) = callee_params.get(i as usize) else {
            any_unknown = true;
            continue;
        };
        match classify(state, base + i, params) {
            Some(AbsTy::Ty(t)) => {
                if t != expected {
                    return Err(VerifyError::CallArgTypeMismatch {
                        func: fi,
                        pc,
                        arg: i,
                        expected: expected.name(),
                        found: t.name(),
                    });
                }
            }
            Some(AbsTy::Unknown) => any_unknown = true,
            None => {
                // Already reported by require_args_init; keep the invariant explicit.
                return Err(VerifyError::UseOfUninitializedRegister {
                    func: fi,
                    pc,
                    reg: base + i,
                });
            }
        }
    }
    if any_unknown {
        obligations.push(VmObligation::CallArgumentTypes {
            func: fi,
            pc,
            base,
            argc,
        });
    }
    Ok(())
}

fn require_init(
    state: &FrameMap,
    params: &[ValTy],
    r: u32,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    match classify(state, r, params) {
        Some(_) => Ok(()),
        None => Err(VerifyError::UseOfUninitializedRegister {
            func: fi,
            pc,
            reg: r,
        }),
    }
}

fn require_args_init(
    state: &FrameMap,
    params: &[ValTy],
    base: u32,
    argc: u16,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    for off in 0..u32::from(argc) {
        require_init(state, params, base + off, fi, pc)?;
    }
    Ok(())
}

/// Requires register `r` to be initialized, and — when its type is statically known — to equal
/// `want`. An `Unknown` type (a join conflict) is recorded as a VM obligation, never assumed. A
/// known-but-wrong type is a hard error.
fn require_ty(
    state: &FrameMap,
    params: &[ValTy],
    r: u32,
    want: ValTy,
    fi: u32,
    pc: u32,
    obligations: &mut Vec<VmObligation>,
) -> Result<(), VerifyError> {
    match classify(state, r, params) {
        Some(AbsTy::Ty(t)) => {
            if t == want {
                Ok(())
            } else {
                Err(VerifyError::TypeMismatch {
                    func: fi,
                    pc,
                    expected: want.name(),
                    found: t.name(),
                })
            }
        }
        // Initialized but type not statically known (a join conflict).
        Some(AbsTy::Unknown) => {
            obligations.push(VmObligation::DynamicTypeCheck {
                func: fi,
                pc,
                reg: r,
                expected: want,
            });
            Ok(())
        }
        None => Err(VerifyError::UseOfUninitializedRegister {
            func: fi,
            pc,
            reg: r,
        }),
    }
}

// ---- helpers ----------------------------------------------------------------------------

/// All register operands of an instruction (for frame-bounds checking). Call argument windows are
/// bounds-checked separately via `base + argc`.
fn registers_of(instr: &Instr) -> Vec<u32> {
    match instr {
        Instr::LoadConst { dst, .. } => vec![dst.0],
        Instr::Move { dst, src } => vec![dst.0, src.0],
        Instr::IntArith { dst, a, b, .. } | Instr::FloatArith { dst, a, b, .. } => {
            vec![dst.0, a.0, b.0]
        }
        Instr::NegInt { dst, a } | Instr::NegFloat { dst, a } | Instr::Not { dst, a } => {
            vec![dst.0, a.0]
        }
        Instr::IntCmp { dst, a, b, .. }
        | Instr::FloatCmp { dst, a, b, .. }
        | Instr::BoolEq { dst, a, b, .. }
        | Instr::StrEq { dst, a, b, .. }
        | Instr::CompositeEq { dst, a, b, .. }
        | Instr::ValueEq { dst, a, b, .. }
        | Instr::ValueCmp { dst, a, b, .. } => vec![dst.0, a.0, b.0],
        Instr::Jump { .. } => vec![],
        Instr::JumpIfFalse { cond, .. } => vec![cond.0],
        Instr::Call { base, dst, .. } | Instr::CallNative { base, dst, .. } => vec![base.0, dst.0],
        Instr::Return { src } => src.map(|r| vec![r.0]).unwrap_or_default(),
        // Composite ops (v3): include every register operand for frame-bounds checking.
        Instr::NewRecord {
            dst, field_regs, ..
        } => {
            let mut v = vec![dst.0];
            v.extend(field_regs.iter().map(|r| r.0));
            v
        }
        Instr::GetField { dst, src, .. } => vec![dst.0, src.0],
        Instr::SetField { target, value, .. } => vec![target.0, value.0],
        Instr::NewEnum { dst, arg_regs, .. } => {
            let mut v = vec![dst.0];
            v.extend(arg_regs.iter().map(|r| r.0));
            v
        }
        Instr::GetTag { dst, src } => vec![dst.0, src.0],
        Instr::GetPayload { dst, src, .. } => vec![dst.0, src.0],
        Instr::MatchDispatch { scrutinee, .. } => vec![scrutinee.0],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CodeOffset, Const, ConstIdx, FuncIdx, Instr, NativeIdx, NumBinOp, Reg};

    // ---- builders ----------------------------------------------------------------------

    /// A registry with a single `print`-like native at index 0 (variadic, returns Unit).
    fn print_registry() -> NativeRegistry {
        NativeRegistry::from_sigs(vec![NativeSig {
            arity: NativeArity::AtLeast(0),
            ret: ValTy::Unit,
        }])
    }

    fn empty_registry() -> NativeRegistry {
        NativeRegistry::new()
    }

    fn one_fn(arity: u16, num_registers: u32, code: Vec<Instr>) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("f", arity);
        f.num_registers = num_registers;
        f.code = code;
        seed_instances(&mut m);
        m.functions.push(f);
        m
    }

    fn int_const_module(code: Vec<Instr>, num_registers: u32) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // ConstIdx(0)
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = num_registers;
        f.code = code;
        seed_instances(&mut m);
        m.functions.push(f);
        m
    }

    /// Seeds the v4 module instance table: one canonical `App(i, [])` per (non-generic) type def, so a
    /// `TypeRef::Instance(i)` construction resolves to the instance of type-def `i` (instance id ==
    /// type-def index). A no-op for a module with no type defs. Call it after the type defs are pushed
    /// and before `verify` (these tests verify the in-memory module directly, not via decode).
    fn seed_instances(m: &mut BytecodeModule) {
        if !m.instances.is_empty() {
            return; // idempotent: already seeded
        }
        for i in 0..m.type_defs.len() as u32 {
            m.instances.push(InstanceEntry {
                base: i,
                args: vec![],
            });
        }
    }

    #[test]
    fn cyclic_type_def_is_rejected() {
        use crate::TypeDef;
        // record Node { next: Node } — direct self-reference is rejected (D-5).
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Node".to_string(),
            params: vec![],
            fields: vec![(
                "next".to_string(),
                TypeExpr::App {
                    base: 0,
                    args: vec![],
                },
            )],
        });
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::TypeDefMalformed { .. }
        ));
    }

    #[test]
    fn indirect_cyclic_type_def_is_rejected() {
        use crate::TypeDef;
        // A → B → A (indirect recursion) is rejected (D-5).
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "A".to_string(),
            params: vec![],
            fields: vec![(
                "b".to_string(),
                TypeExpr::App {
                    base: 1,
                    args: vec![],
                },
            )],
        });
        m.type_defs.push(TypeDef::Record {
            name: "B".to_string(),
            params: vec![],
            fields: vec![(
                "a".to_string(),
                TypeExpr::App {
                    base: 0,
                    args: vec![],
                },
            )],
        });
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::TypeDefMalformed { .. }
        ));
    }

    #[test]
    fn new_record_wrong_field_type_is_rejected() {
        use crate::TypeDef;
        // record P { x: Int } but the constructor supplies a Bool ⇒ composite contract violation.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "P".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
        });
        let kb = m.consts.intern(Const::Bool(true));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 2;
        f.code = vec![
            Instr::LoadConst { dst: Reg(1), k: kb },
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1)], // Bool, but field x is Int
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn wrong_nominal_type_in_field_is_rejected() {
        use crate::TypeDef;
        // Two distinct record types with identical structure. Constructing `Holder { p: Point }` with a
        // `Thing` value (a different nominal type, even structurally identical) is rejected — nominal
        // identity, not structure, governs (I2). This is the composite-vs-composite mismatch case.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
        }); // index 0
        m.type_defs.push(TypeDef::Record {
            name: "Thing".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
        }); // index 1 — same shape, different nominal type
        m.type_defs.push(TypeDef::Record {
            name: "Holder".to_string(),
            params: vec![],
            fields: vec![(
                "p".to_string(),
                TypeExpr::App {
                    base: 0,
                    args: vec![],
                },
            )],
        }); // index 2: p: Point
        let ki = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 3;
        f.code = vec![
            Instr::LoadConst { dst: Reg(1), k: ki },
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(1),
                field_regs: vec![Reg(1)],
            }, // a Thing (Composite(1))
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(2),
                field_regs: vec![Reg(0)], // Holder.p expects Point(0), given Thing(1)
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn composite_eq_same_type_verifies() {
        use crate::TypeDef;
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
        });
        let ki = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 4;
        f.code = vec![
            Instr::LoadConst { dst: Reg(0), k: ki },
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(0)],
            },
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(0)],
            },
            Instr::CompositeEq {
                ne: false,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    #[test]
    fn composite_eq_different_types_is_rejected() {
        use crate::TypeDef;
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "A".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
        }); // 0
        m.type_defs.push(TypeDef::Record {
            name: "B".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
        }); // 1 — different nominal type
        let ki = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 4;
        f.code = vec![
            Instr::LoadConst { dst: Reg(0), k: ki },
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(0)],
            },
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(1),
                field_regs: vec![Reg(0)],
            },
            Instr::CompositeEq {
                ne: false,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            }, // A vs B
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn composite_eq_on_non_composite_is_rejected() {
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: crate::ConstIdx(0),
                },
                Instr::CompositeEq {
                    ne: false,
                    dst: Reg(1),
                    a: Reg(0),
                    b: Reg(0),
                },
                Instr::Return { src: None },
            ],
            2,
        );
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn get_field_on_non_record_is_rejected() {
        // GetField on an Int operand ⇒ composite contract violation (operand is not a composite).
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: crate::ConstIdx(0),
                },
                Instr::GetField {
                    dst: Reg(1),
                    src: Reg(0),
                    field_idx: 0,
                },
                Instr::Return { src: None },
            ],
            2,
        );
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    #[test]
    fn new_record_bad_typedef_index_is_rejected() {
        // NewRecord referencing a non-existent type-def ⇒ rejected (opacity: no forged nominal id).
        // (The decoder also rejects this; here it is built directly to exercise the verifier path.)
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(5), // no type-defs exist
                field_regs: vec![],
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::CompositeContract { .. }
        ));
    }

    /// Sets the v4 signature of the module's first function, keeping `arity` consistent with the
    /// declared parameter-type count. Hand-built fixtures must declare authoritative signatures.
    fn sig0(m: &mut BytecodeModule, params: Vec<TypeExpr>, ret: TypeExpr) {
        let f = &mut m.functions[0];
        f.arity = params.len() as u16;
        f.params_ty = params;
        f.ret_ty = ret;
    }

    // ---- valid modules (directly constructed, without the decoder) ----------------------

    #[test]
    fn minimal_function_verifies() {
        let m = one_fn(0, 0, vec![Instr::Return { src: None }]);
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    #[test]
    fn init_on_all_paths_verifies_and_exposes_module() {
        // if r0 { r1 := k } else { r1 := k }; return r1  — r1 initialized on both paths.
        let m = int_const_module(
            vec![
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(3),
                },
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::Jump {
                    target: CodeOffset(4),
                },
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::Return { src: Some(Reg(1)) },
            ],
            2,
        );
        // r0 is read as a Bool condition → make it a Bool parameter (v2 typed baseline); the function
        // returns an Int (r1), so its declared return type is Int.
        let mut m = m;
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Bool)],
            TypeExpr::Prim(PrimTy::Int),
        );
        let reg = empty_registry();
        let v = verify(&m, &reg).expect("verifies");
        assert!(std::ptr::eq(v.module(), &m));
        assert!(
            std::ptr::eq(v.natives(), &reg),
            "witness binds the registry"
        );
    }

    #[test]
    fn valid_infinite_loop_with_backedge_verifies() {
        // r0 := true; while r0 { } ; return   — a structurally valid (non-terminating) loop.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Bool(true)); // ConstIdx(0)
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            Instr::Jump {
                target: CodeOffset(1),
            }, // backedge → infinite loop while r0
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    #[test]
    fn valid_recursion_verifies() {
        // fn f(a: Int) -> Int { return f(a) }  — direct recursion; the argument (a copy of the Int
        // parameter) matches the callee's declared Int parameter, and the call result matches Int.
        let mut m = one_fn(
            1,
            2,
            vec![
                Instr::Move {
                    dst: Reg(1),
                    src: Reg(0),
                }, // copy param into the arg slot
                Instr::Call {
                    func: FuncIdx(0),
                    base: Reg(1),
                    argc: 1,
                    dst: Reg(1),

                    targs: Vec::new(),
                },
                Instr::Return { src: Some(Reg(1)) },
            ],
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Int)],
            TypeExpr::Prim(PrimTy::Int),
        );
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    #[test]
    fn param_typed_use_is_statically_resolved_under_v2() {
        // fn add(a: Int, b: Int) -> Int { return a + b }  — under v2 (ADR-0025) the parameters are
        // typed from the signature, so IntArith on them is proven statically and the return matches
        // Int. No dynamic-type-check obligation remains (this is the C13 / KL-0014 closure at the
        // static level: what the v1 format left as a runtime obligation is now statically settled).
        let mut m = one_fn(
            2,
            3,
            vec![
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instr::Return { src: Some(Reg(2)) },
            ],
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Int), TypeExpr::Prim(PrimTy::Int)],
            TypeExpr::Prim(PrimTy::Int),
        );
        let reg = empty_registry();
        let v = verify(&m, &reg).expect("verifies");
        assert!(
            v.obligations().is_empty(),
            "typed parameters need no runtime obligation under v2, got {:?}",
            v.obligations()
        );
    }

    #[test]
    fn param_used_at_wrong_type_is_statically_rejected() {
        // fn f(a: Str) -> Str { return a + a }  — a is declared Str but IntArith requires Int; under
        // v2 the parameter baseline is typed, so this is a *statically known-wrong* use → hard error,
        // not a deferred obligation.
        let mut m = one_fn(
            1,
            2,
            vec![
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: Reg(1),
                    a: Reg(0),
                    b: Reg(0),
                },
                Instr::Return { src: Some(Reg(1)) },
            ],
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Str)],
            TypeExpr::Prim(PrimTy::Str),
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::TypeMismatch {
                func: 0,
                pc: 0,
                expected: "Int",
                found: "Str",
            }
        );
    }

    #[test]
    fn signature_arity_inconsistency_is_rejected() {
        // Declared parameter count (2) disagrees with arity (1): rejected before any dataflow.
        let mut m = one_fn(0, 1, vec![Instr::Return { src: None }]);
        m.functions[0].arity = 1;
        m.functions[0].params_ty = vec![TypeExpr::Prim(PrimTy::Int), TypeExpr::Prim(PrimTy::Int)];
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::SignatureArityMismatch {
                func: 0,
                declared_params: 2,
                arity: 1,
            }
        );
    }

    #[test]
    fn call_argument_wrong_type_is_statically_rejected() {
        // f0 calls f1(x: Str) with an Int argument (a loaded Int constant): the argument's static type
        // disagrees with the callee's declared parameter → hard error (v2 direct-call reconciliation).
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // ConstIdx(0)
        let mut f0 = FunctionChunk::new("f0", 0);
        f0.num_registers = 1;
        f0.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f0.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: 1,
                dst: Reg(0),

                targs: Vec::new(),
            },
            Instr::Return { src: None },
        ];
        let mut f1 = FunctionChunk::new("f1", 1);
        f1.num_registers = 1;
        f1.params_ty = vec![TypeExpr::Prim(PrimTy::Str)];
        f1.ret_ty = TypeExpr::Prim(PrimTy::Str);
        f1.code = vec![Instr::Return { src: Some(Reg(0)) }];
        m.functions.push(f0);
        m.functions.push(f1);
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::CallArgTypeMismatch {
                func: 0,
                pc: 1,
                arg: 0,
                expected: "Str",
                found: "Int",
            }
        );
    }

    #[test]
    fn return_wrong_type_is_statically_rejected() {
        // fn f() -> Int { return <Int const as Str?> }  — declare ret Str but return an Int const.
        let mut m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::Return { src: Some(Reg(0)) },
            ],
            1,
        );
        sig0(&mut m, vec![], TypeExpr::Prim(PrimTy::Str)); // declared return Str, but r0 is an Int constant
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::ReturnTypeMismatch {
                func: 0,
                pc: 1,
                expected: "Str",
                found: "Int",
            }
        );
    }

    #[test]
    fn missing_return_value_in_non_unit_function_is_rejected() {
        // fn f() -> Int { return }  — a value-less return in a non-Unit function.
        let mut m = one_fn(0, 0, vec![Instr::Return { src: None }]);
        sig0(&mut m, vec![], TypeExpr::Prim(PrimTy::Int));
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::MissingReturnValue { func: 0, pc: 0 }
        );
    }

    #[test]
    fn native_call_verifies() {
        // print(r0) where r0 is a loaded constant.
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: Reg(0),
                    argc: 1,
                    dst: Reg(1),
                },
                Instr::Return { src: None },
            ],
            2,
        );
        assert!(verify(&m, &print_registry()).is_ok());
    }

    // ---- invalid modules ----------------------------------------------------------------

    #[test]
    fn read_of_uninitialized_register_rejected() {
        let m = one_fn(0, 1, vec![Instr::Return { src: Some(Reg(0)) }]);
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 0,
                reg: 0
            }
        );
    }

    #[test]
    fn init_on_only_one_path_rejected() {
        // if r0 { r1 := k } else { } ; return r1  — r1 initialized on only one path.
        let mut m = int_const_module(
            vec![
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(3),
                },
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::Jump {
                    target: CodeOffset(4),
                },
                Instr::Move {
                    dst: Reg(0),
                    src: Reg(0),
                }, // else branch: does not initialize r1
                Instr::Return { src: Some(Reg(1)) },
            ],
            2,
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Bool)],
            TypeExpr::Prim(PrimTy::Int),
        ); // r0 is a Bool parameter (initialized)
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 4,
                reg: 1
            }
        );
    }

    #[test]
    fn register_out_of_frame_rejected() {
        let m = one_fn(0, 1, vec![Instr::Return { src: Some(Reg(5)) }]);
        assert!(matches!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::RegisterOutOfFrame { reg: 5, .. }
        ));
    }

    #[test]
    fn const_index_out_of_range_rejected() {
        // Empty pool, LoadConst references ConstIdx(9).
        let m = one_fn(
            0,
            1,
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(9),
                },
                Instr::Return { src: None },
            ],
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::ConstIndexOutOfRange { func: 0, pc: 0 }
        );
    }

    #[test]
    fn invalid_arg_range_rejected() {
        // base + argc overflows the frame (1 + 5 > 2).
        let m = one_fn(
            0,
            2,
            vec![
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: Reg(1),
                    argc: 5,
                    dst: Reg(0),
                },
                Instr::Return { src: None },
            ],
        );
        assert_eq!(
            verify(&m, &print_registry()).unwrap_err(),
            VerifyError::ArgRangeOutOfFrame { func: 0, pc: 0 }
        );
    }

    #[test]
    fn call_arity_mismatch_rejected() {
        // f0 calls f1 (arity 1) with 0 arguments.
        let mut m = BytecodeModule::new();
        let mut f0 = FunctionChunk::new("f0", 0);
        f0.num_registers = 1;
        f0.code = vec![
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: 0,
                dst: Reg(0),

                targs: Vec::new(),
            },
            Instr::Return { src: None },
        ];
        let mut f1 = FunctionChunk::new("f1", 1);
        f1.params_ty = vec![TypeExpr::Prim(PrimTy::Int)];
        f1.num_registers = 1;
        f1.code = vec![Instr::Return { src: None }];
        m.functions.push(f0);
        m.functions.push(f1);
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::ArityMismatch {
                func: 0,
                pc: 0,
                expected: 1,
                found: 0
            }
        );
    }

    #[test]
    fn native_arity_mismatch_rejected() {
        // A fixed-arity-2 native called with 1 argument.
        let nat = NativeRegistry::from_sigs(vec![NativeSig {
            arity: NativeArity::Fixed(2),
            ret: ValTy::Unit,
        }]);
        let m = one_fn(
            0,
            2,
            vec![
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: Reg(0),
                    argc: 1,
                    dst: Reg(1),
                },
                Instr::Return { src: None },
            ],
        );
        assert_eq!(
            verify(&m, &nat).unwrap_err(),
            VerifyError::ArityMismatch {
                func: 0,
                pc: 0,
                expected: 2,
                found: 1
            }
        );
    }

    #[test]
    fn invalid_native_index_rejected() {
        let m = one_fn(
            0,
            1,
            vec![
                Instr::CallNative {
                    native: NativeIdx(3),
                    base: Reg(0),
                    argc: 0,
                    dst: Reg(0),
                },
                Instr::Return { src: None },
            ],
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::NativeIndexOutOfRange { func: 0, pc: 0 }
        );
    }

    #[test]
    fn invalid_jump_target_rejected() {
        let m = one_fn(
            0,
            0,
            vec![Instr::Jump {
                target: CodeOffset(9),
            }],
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::JumpTargetOutOfRange {
                func: 0,
                pc: 0,
                target: 9
            }
        );
    }

    #[test]
    fn invalid_fallthrough_rejected() {
        // A non-terminator at the end: execution would fall off the code.
        let m = int_const_module(
            vec![Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            }],
            1,
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::InvalidFallthrough { func: 0, pc: 0 }
        );
    }

    #[test]
    fn unreachable_but_structurally_invalid_is_rejected() {
        // Instruction 1 is unreachable (after Return) yet structurally invalid (bad const index):
        // structural validity applies to every instruction.
        let m = one_fn(
            0,
            1,
            vec![
                Instr::Return { src: None },
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(9),
                },
            ],
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::ConstIndexOutOfRange { func: 0, pc: 1 }
        );
    }

    #[test]
    fn verifiable_type_mismatch_rejected() {
        // Two Int constants compared with StrEq → statically known wrong type.
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::StrEq {
                    ne: false,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instr::Return { src: None },
            ],
            3,
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::TypeMismatch {
                func: 0,
                pc: 2,
                expected: "Str",
                found: "Int"
            }
        );
    }

    #[test]
    fn verifier_budget_rejects_excessive_instructions() {
        // A module whose total instruction count exceeds the budget is rejected before the analysis.
        let m = one_fn(
            0,
            1,
            vec![
                Instr::Return { src: None },
                Instr::Return { src: None },
                Instr::Return { src: None },
            ],
        );
        let limits = VerifyLimits {
            max_total_instructions: 2,
            ..VerifyLimits::default()
        };
        assert_eq!(
            verify_with_limits(&m, &empty_registry(), &limits).unwrap_err(),
            VerifyError::ResourceLimitExceeded {
                what: "total instructions"
            }
        );
    }

    #[test]
    fn verifier_budget_accounts_for_call_site_argument_work() {
        // BC-04 / A1-R04: the read/type pass scans each call's argument window (initialization +
        // types), so a call with many arguments is charged against the verifier work budget. The
        // fixpoint for this module is tiny, so a budget that admits the fixpoint but not the call-site
        // scan is rejected specifically as "read/type analysis work".
        const N: u16 = 50;
        let mut m = BytecodeModule::new();
        // Caller f0(a0..a49: Int) -> Unit { f1(a0..a49); return }  — passes its own parameters.
        let mut f0 = FunctionChunk::new("f0", N);
        f0.params_ty = vec![TypeExpr::Prim(PrimTy::Int); N as usize];
        f0.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f0.num_registers = u32::from(N) + 1;
        f0.code = vec![
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
                argc: N,
                dst: Reg(u32::from(N)),
                targs: Vec::new(),
            },
            Instr::Return { src: None },
        ];
        // Callee f1(p0..p49: Int) -> Int { return p0 }
        let mut f1 = FunctionChunk::new("f1", N);
        f1.params_ty = vec![TypeExpr::Prim(PrimTy::Int); N as usize];
        f1.ret_ty = TypeExpr::Prim(PrimTy::Int);
        f1.num_registers = u32::from(N);
        f1.code = vec![Instr::Return { src: Some(Reg(0)) }];
        m.functions.push(f0);
        m.functions.push(f1);

        // Generous budget: verifies.
        assert!(verify(&m, &empty_registry()).is_ok());
        // A budget that admits the (tiny) fixpoint but not the call-site argument scan is rejected.
        let limits = VerifyLimits {
            max_fixpoint_work: 60,
            ..VerifyLimits::default()
        };
        assert_eq!(
            verify_with_limits(&m, &empty_registry(), &limits).unwrap_err(),
            VerifyError::ResourceLimitExceeded {
                what: "read/type analysis work"
            }
        );
    }

    #[test]
    fn verifier_budget_rejects_excessive_fixpoint_work() {
        // A loop makes the fixpoint iterate; a tiny work budget stops it with a controlled error.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Bool(true));
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            Instr::Jump {
                target: CodeOffset(0),
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        let limits = VerifyLimits {
            max_fixpoint_work: 1,
            ..VerifyLimits::default()
        };
        assert_eq!(
            verify_with_limits(&m, &empty_registry(), &limits).unwrap_err(),
            VerifyError::ResourceLimitExceeded {
                what: "fixpoint work"
            }
        );
    }

    #[test]
    fn empty_function_rejected() {
        let m = one_fn(0, 0, vec![]);
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::EmptyFunctionCode { func: 0 }
        );
    }

    #[test]
    fn error_displays_human_readable() {
        let e = VerifyError::UseOfUninitializedRegister {
            func: 1,
            pc: 2,
            reg: 3,
        };
        assert!(e.to_string().contains("uninitialized register r3"));
    }

    // ---- VP13: resource safety — no allocation proportional to num_registers ------------

    #[test]
    fn huge_num_registers_with_uninit_read_is_rejected_cheaply() {
        // A directly-constructed module declaring the maximum frame and reading a never-written
        // high register. The sparse analysis must reject it with a controlled error and WITHOUT
        // allocating a frame of u32::MAX registers (this test would OOM under a dense frame).
        let m = one_fn(
            0,
            u32::MAX,
            vec![Instr::Return {
                src: Some(Reg(u32::MAX - 1)),
            }],
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 0,
                reg: u32::MAX - 1
            }
        );
    }

    #[test]
    fn huge_num_registers_with_valid_high_register_is_cheap() {
        // Writing then reading a very high register index is fine and allocates O(1) map entries,
        // not O(num_registers).
        let r = 3_000_000_000u32;
        let mut m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(r),
                    k: ConstIdx(0),
                },
                Instr::Return { src: Some(Reg(r)) },
            ],
            u32::MAX,
        );
        sig0(&mut m, vec![], TypeExpr::Prim(PrimTy::Int)); // returns an Int constant
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    // ---- VP14: dataflow / fixed-point correctness ---------------------------------------

    #[test]
    fn loop_body_write_does_not_justify_first_iteration_read() {
        // while cond { use r1 (uninitialized on the first iteration); r1 := k }
        // The later write must NOT justify the earlier read on the first iteration.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Bool(true)); // 0
        m.consts.intern(Const::Int(1)); // 1
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = 3;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            }, // 0: cond := true
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(5),
            }, // 1: exit
            Instr::Move {
                dst: Reg(2),
                src: Reg(1),
            }, // 2: read r1 (uninit on 1st iter)
            Instr::LoadConst {
                dst: Reg(1),
                k: ConstIdx(1),
            }, // 3: r1 := k (too late)
            Instr::Jump {
                target: CodeOffset(1),
            }, // 4: backedge
            Instr::Return { src: None }, // 5
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 2,
                reg: 1
            }
        );
    }

    #[test]
    fn backedge_to_entry_preserves_parameter_init() {
        // fn f(p: Bool) { while p { } }  — the entry instruction is the loop header; the backedge to
        // instruction 0 must keep the parameter initialized.
        let mut m = one_fn(
            1,
            1,
            vec![
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(2),
                }, // 0: header reads param p
                Instr::Jump {
                    target: CodeOffset(0),
                }, // 1: backedge to entry
                Instr::Return { src: None }, // 2
            ],
        );
        sig0(
            &mut m,
            vec![TypeExpr::Prim(PrimTy::Bool)],
            TypeExpr::Prim(PrimTy::Unit),
        );
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    #[test]
    fn backedge_to_entry_does_not_justify_header_read() {
        // Infinite loop whose header reads r0 (not a parameter), written only by the header itself.
        // On the first iteration r0 is uninitialized → rejected; the backedge must not corrupt the
        // entry state into appearing initialized.
        let m = one_fn(
            0,
            1,
            vec![
                Instr::NegInt {
                    dst: Reg(0),
                    a: Reg(0),
                }, // 0: reads r0 (uninit 1st iter)
                Instr::Jump {
                    target: CodeOffset(0),
                }, // 1: backedge
            ],
        );
        assert_eq!(
            verify(&m, &empty_registry()).unwrap_err(),
            VerifyError::UseOfUninitializedRegister {
                func: 0,
                pc: 0,
                reg: 0
            }
        );
    }

    #[test]
    fn nested_joins_with_multiple_predecessors_verify() {
        // Two sequential diamonds; r1 is initialized on every path, and several instructions have
        // multiple predecessors (joins at 4 and 7).
        let m = {
            let mut m = BytecodeModule::new();
            m.consts.intern(Const::Int(1)); // 0
            let mut f = FunctionChunk::new("f", 1); // r0 = Bool param (condition)
            f.params_ty = vec![TypeExpr::Prim(PrimTy::Bool)];
            f.ret_ty = TypeExpr::Prim(PrimTy::Int); // returns r1 (an Int constant)
            f.num_registers = 2;
            f.code = vec![
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(3),
                }, // 0
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                }, // 1
                Instr::Jump {
                    target: CodeOffset(4),
                }, // 2
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                }, // 3
                Instr::JumpIfFalse {
                    cond: Reg(0),
                    target: CodeOffset(6),
                }, // 4 (join of 2,3)
                Instr::Jump {
                    target: CodeOffset(7),
                }, // 5
                Instr::Move {
                    dst: Reg(1),
                    src: Reg(1),
                }, // 6 (reads r1, init on all paths)
                Instr::Return { src: Some(Reg(1)) }, // 7 (join of 5,6)
            ];
            seed_instances(&mut m);
            m.functions.push(f);
            m
        };
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    // ---- VP15: dynamic type obligations -------------------------------------------------

    #[test]
    fn native_call_records_argument_obligation_but_not_return() {
        // A native call records a CallArgumentTypes obligation (the native's parameter types are not
        // in the signature — `print` is variadic/any, BC-05 — so the VM checks arguments at runtime).
        // Under v2 the result type is known from the registry, so **no** CallReturnType is emitted.
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: Reg(0),
                    argc: 1,
                    dst: Reg(1),
                },
                Instr::Return { src: None },
            ],
            2,
        );
        let reg = print_registry();
        let v = verify(&m, &reg).expect("verifies");
        assert!(v.obligations().iter().any(|o| matches!(
            o,
            VmObligation::CallArgumentTypes {
                func: 0,
                pc: 1,
                base: 0,
                argc: 1
            }
        )));
        assert!(
            !v.obligations()
                .iter()
                .any(|o| matches!(o, VmObligation::CallReturnType { .. })),
            "v2 does not emit CallReturnType (result type is statically known)"
        );
    }

    #[test]
    fn dynamic_type_check_obligation_identifies_operand() {
        // Under v2, parameters and call results are typed, so the only statically-unknown value is a
        // join of two different concrete types. Here r1 is Int on one branch and Str on the other;
        // using it in IntArith at the join is not statically provable → a DynamicTypeCheck obligation
        // (expected Int) identifies the operand for the VM to check at runtime.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // ConstIdx(0) : Int
        m.consts.intern(Const::Str("x".to_string())); // ConstIdx(1) : Str
        let mut f = FunctionChunk::new("f", 1); // r0 = Bool condition parameter
        f.params_ty = vec![TypeExpr::Prim(PrimTy::Bool)];
        f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f.num_registers = 3;
        f.code = vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            }, // 0
            Instr::LoadConst {
                dst: Reg(1),
                k: ConstIdx(0),
            }, // 1: r1 := Int
            Instr::Jump {
                target: CodeOffset(4),
            }, // 2
            Instr::LoadConst {
                dst: Reg(1),
                k: ConstIdx(1),
            }, // 3: r1 := Str
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(2),
                a: Reg(1),
                b: Reg(1),
            }, // 4: join of Int|Str → Unknown → obligation
            Instr::Return { src: None }, // 5
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        let reg = empty_registry();
        let v = verify(&m, &reg).expect("verifies");
        assert!(v.obligations().iter().any(|o| matches!(
            o,
            VmObligation::DynamicTypeCheck {
                func: 0,
                pc: 4,
                reg: 1,
                expected: ValTy::Int
            }
        )));
    }
}
