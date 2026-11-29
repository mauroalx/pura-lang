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
//! 4. **Static type safety where the v1 format permits**: each instruction's operand/result types
//!    follow from its opcode and the constant pool. A statically *known-wrong* type is rejected; a
//!    type that cannot be established statically (function parameters and call results — the v1
//!    format carries no signatures) is recorded as an explicit **VM obligation**, never silently
//!    assumed safe.
//!
//! The verifier is **not** a sandbox, does not guarantee termination, and does not replace runtime
//! resource controls (those are the VM, M0.4). A successful verification is a *witness* ([`Verified`])
//! that borrows the module immutably, so the module cannot be mutated behind the witness's back.

use std::collections::VecDeque;
use std::fmt;

use crate::{const_in_range, func_in_range, offset_in_range, BytecodeModule, FunctionChunk, Instr};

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
}

impl ValTy {
    fn name(self) -> &'static str {
        match self {
            ValTy::Int => "Int",
            ValTy::Float => "Float",
            ValTy::Bool => "Bool",
            ValTy::Str => "Str",
            ValTy::Unit => "Unit",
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
    /// A typed instruction reads a register whose type is not statically known (a parameter or a
    /// call result — the v1 format has no signatures). The VM must check the runtime type.
    DynamicTypeCheck {
        func: u32,
        pc: u32,
        reg: u32,
        expected: ValTy,
    },
    /// A call's argument **types** cannot be checked statically (the v1 format has no callee
    /// parameter signatures). The VM must check each argument in `[base, base + argc)` against the
    /// callee's runtime signature before the call.
    CallArgumentTypes {
        func: u32,
        pc: u32,
        base: u32,
        argc: u16,
    },
    /// A call's result type is unknown (no return-type metadata in the v1 format). The VM owns the
    /// returned value's type.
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

/// Classifies register `r` in a frame: `Some(ty)` if definitely initialized (a body write, else the
/// parameter baseline), `None` if uninitialized.
fn classify(map: &FrameMap, r: u32, arity: u16) -> Option<AbsTy> {
    if let Some(t) = map.get(&r) {
        Some(*t)
    } else if u64::from(r) < u64::from(arity) {
        Some(AbsTy::Unknown)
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

    // Function arities, for validating `Call` against its callee (independent of call order).
    let func_arities: Vec<u16> = module.functions.iter().map(|f| f.arity).collect();
    // The static type of each constant (used to type `LoadConst` results).
    let const_types: Vec<ValTy> = module.consts.entries().iter().map(const_ty).collect();

    let mut work: u64 = 0;
    for (fi, func) in module.functions.iter().enumerate() {
        let fi = fi as u32;
        verify_function(
            func,
            fi,
            n_consts,
            &func_arities,
            &const_types,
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

#[allow(clippy::too_many_arguments)]
fn verify_function(
    func: &FunctionChunk,
    fi: u32,
    n_consts: usize,
    func_arities: &[u16],
    const_types: &[ValTy],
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

    // (3)+(4) Definite initialization (fixpoint, budgeted) and static type checks.
    let in_states = init_fixpoint(func, &reachable, const_types, limits, work)?;
    check_reads_and_types(func, fi, &reachable, &in_states, obligations)?;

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
    match *instr {
        Instr::Return { .. } => vec![],
        Instr::Jump { target } => vec![target.0 as usize],
        Instr::JumpIfFalse { target, .. } => vec![pc + 1, target.0 as usize],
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
fn init_fixpoint(
    func: &FunctionChunk,
    reachable: &[bool],
    const_types: &[ValTy],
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
        let out = transfer(&func.code[pc], &in_map, const_types);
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
/// fixpoint.) `arity` lets `Move` propagate a parameter's type.
fn transfer(instr: &Instr, in_map: &FrameMap, const_types: &[ValTy]) -> FrameMap {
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
            // Propagate the source's type. A parameter (not in the map) is `Unknown`; an
            // uninitialized source yields `Unknown` here but is rejected in the read pass.
            let ty = out.get(&src.0).copied().unwrap_or(AbsTy::Unknown);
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
        | Instr::StrEq { dst, .. } => {
            out.insert(dst.0, AbsTy::Ty(ValTy::Bool));
        }
        Instr::Call { dst, .. } | Instr::CallNative { dst, .. } => {
            // Result type conservatively Unknown: the v1 format carries no Pura-function signatures,
            // and native return types are treated as Unknown here (a safe over-approximation that
            // only adds VM obligations, never a wrong static type). Reads of the result are checked
            // as Unknown → recorded as dynamic-type-check obligations.
            out.insert(dst.0, AbsTy::Unknown);
        }
        Instr::Jump { .. } | Instr::JumpIfFalse { .. } | Instr::Return { .. } => {}
    }
    out
}

// ---- (3)+(4) Read legality and static type checks ---------------------------------------

fn check_reads_and_types(
    func: &FunctionChunk,
    fi: u32,
    reachable: &[bool],
    in_states: &[Option<FrameMap>],
    obligations: &mut Vec<VmObligation>,
) -> Result<(), VerifyError> {
    let arity = func.arity;
    let empty = FrameMap::new();
    for (pc, instr) in func.code.iter().enumerate() {
        if !reachable[pc] {
            continue; // unreachable code: structurally valid already, no dataflow meaning
        }
        // A reachable node always has a computed in-state; fall back conservatively otherwise.
        let state = in_states[pc].as_ref().unwrap_or(&empty);
        let pcu = pc as u32;
        match *instr {
            Instr::LoadConst { .. } | Instr::Jump { .. } | Instr::Return { src: None } => {}
            Instr::Return { src: Some(r) } => {
                require_init(state, arity, r.0, fi, pcu)?;
            }
            Instr::Move { src, .. } => {
                require_init(state, arity, src.0, fi, pcu)?;
            }
            Instr::IntArith { a, b, .. } => {
                require_ty(state, arity, a.0, ValTy::Int, fi, pcu, obligations)?;
                require_ty(state, arity, b.0, ValTy::Int, fi, pcu, obligations)?;
            }
            Instr::FloatArith { a, b, .. } => {
                require_ty(state, arity, a.0, ValTy::Float, fi, pcu, obligations)?;
                require_ty(state, arity, b.0, ValTy::Float, fi, pcu, obligations)?;
            }
            Instr::NegInt { a, .. } => {
                require_ty(state, arity, a.0, ValTy::Int, fi, pcu, obligations)?
            }
            Instr::NegFloat { a, .. } => {
                require_ty(state, arity, a.0, ValTy::Float, fi, pcu, obligations)?;
            }
            Instr::Not { a, .. } => {
                require_ty(state, arity, a.0, ValTy::Bool, fi, pcu, obligations)?
            }
            Instr::IntCmp { a, b, .. } => {
                require_ty(state, arity, a.0, ValTy::Int, fi, pcu, obligations)?;
                require_ty(state, arity, b.0, ValTy::Int, fi, pcu, obligations)?;
            }
            Instr::FloatCmp { a, b, .. } => {
                require_ty(state, arity, a.0, ValTy::Float, fi, pcu, obligations)?;
                require_ty(state, arity, b.0, ValTy::Float, fi, pcu, obligations)?;
            }
            Instr::BoolEq { a, b, .. } => {
                require_ty(state, arity, a.0, ValTy::Bool, fi, pcu, obligations)?;
                require_ty(state, arity, b.0, ValTy::Bool, fi, pcu, obligations)?;
            }
            Instr::StrEq { a, b, .. } => {
                require_ty(state, arity, a.0, ValTy::Str, fi, pcu, obligations)?;
                require_ty(state, arity, b.0, ValTy::Str, fi, pcu, obligations)?;
            }
            Instr::JumpIfFalse { cond, .. } => {
                require_ty(state, arity, cond.0, ValTy::Bool, fi, pcu, obligations)?;
            }
            Instr::Call { base, argc, .. } => {
                // Index/arity/arg-range validated in the structural pass; here, args must be init.
                require_args_init(state, arity, base.0, argc, fi, pcu)?;
                // Argument types and the result type are not in the v1 format → VM obligations.
                if argc > 0 {
                    obligations.push(VmObligation::CallArgumentTypes {
                        func: fi,
                        pc: pcu,
                        base: base.0,
                        argc,
                    });
                }
                obligations.push(VmObligation::CallReturnType { func: fi, pc: pcu });
            }
            Instr::CallNative { base, argc, .. } => {
                require_args_init(state, arity, base.0, argc, fi, pcu)?;
                // Native argument types (variadic/any) and the result's use are VM obligations.
                if argc > 0 {
                    obligations.push(VmObligation::CallArgumentTypes {
                        func: fi,
                        pc: pcu,
                        base: base.0,
                        argc,
                    });
                }
                obligations.push(VmObligation::CallReturnType { func: fi, pc: pcu });
            }
        }
    }
    Ok(())
}

fn require_init(state: &FrameMap, arity: u16, r: u32, fi: u32, pc: u32) -> Result<(), VerifyError> {
    match classify(state, r, arity) {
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
    arity: u16,
    base: u32,
    argc: u16,
    fi: u32,
    pc: u32,
) -> Result<(), VerifyError> {
    for off in 0..u32::from(argc) {
        require_init(state, arity, base + off, fi, pc)?;
    }
    Ok(())
}

/// Requires register `r` to be initialized, and — when its type is statically known — to equal
/// `want`. An `Unknown` type (parameter / call result / join conflict) is recorded as a VM
/// obligation, never assumed. A known-but-wrong type is a hard error.
fn require_ty(
    state: &FrameMap,
    arity: u16,
    r: u32,
    want: ValTy,
    fi: u32,
    pc: u32,
    obligations: &mut Vec<VmObligation>,
) -> Result<(), VerifyError> {
    match classify(state, r, arity) {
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
        // Initialized but type not statically known (parameter / call result / join conflict).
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
    match *instr {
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
        | Instr::StrEq { dst, a, b, .. } => vec![dst.0, a.0, b.0],
        Instr::Jump { .. } => vec![],
        Instr::JumpIfFalse { cond, .. } => vec![cond.0],
        Instr::Call { base, dst, .. } | Instr::CallNative { base, dst, .. } => vec![base.0, dst.0],
        Instr::Return { src } => src.map(|r| vec![r.0]).unwrap_or_default(),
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
        m.functions.push(f);
        m
    }

    fn int_const_module(code: Vec<Instr>, num_registers: u32) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // ConstIdx(0)
        let mut f = FunctionChunk::new("f", 0);
        f.num_registers = num_registers;
        f.code = code;
        m.functions.push(f);
        m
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
        // r0 is read as a Bool condition but is a parameter-less function's register — make it a
        // param so it is initialized: rebuild with arity 1.
        let mut m = m;
        m.functions[0].arity = 1;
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
        m.functions.push(f);
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    #[test]
    fn valid_recursion_verifies() {
        // fn f(a) { return f(a) }  — direct recursion with a correctly initialized argument.
        let m = one_fn(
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
                },
                Instr::Return { src: Some(Reg(1)) },
            ],
        );
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    #[test]
    fn param_typed_use_records_vm_obligation() {
        // fn add(a, b) { return a + b }  — a, b are parameters (type unknown in v1) used by IntArith
        // → definite-init OK, but two dynamic-type-check obligations for the VM.
        let m = one_fn(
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
        let reg = empty_registry();
        let v = verify(&m, &reg).expect("verifies");
        let dyn_checks = v
            .obligations()
            .iter()
            .filter(|o| {
                matches!(
                    o,
                    VmObligation::DynamicTypeCheck {
                        expected: ValTy::Int,
                        ..
                    }
                )
            })
            .count();
        assert_eq!(
            dyn_checks, 2,
            "both parameter reads need a runtime type check"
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
        m.functions[0].arity = 1; // r0 is a parameter (initialized)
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
            },
            Instr::Return { src: None },
        ];
        let mut f1 = FunctionChunk::new("f1", 1);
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
        let m = int_const_module(
            vec![
                Instr::LoadConst {
                    dst: Reg(r),
                    k: ConstIdx(0),
                },
                Instr::Return { src: Some(Reg(r)) },
            ],
            u32::MAX,
        );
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
        // fn f(p) { while p { } }  — the entry instruction is the loop header; the backedge to
        // instruction 0 must keep the parameter initialized.
        let m = one_fn(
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
            let mut f = FunctionChunk::new("f", 1); // r0 = param (condition)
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
            m.functions.push(f);
            m
        };
        assert!(verify(&m, &empty_registry()).is_ok());
    }

    // ---- VP15: dynamic type obligations -------------------------------------------------

    #[test]
    fn call_records_argument_and_return_type_obligations() {
        // A native call with one argument records both a CallArgumentTypes obligation (identifying
        // func/pc/base/argc) and a CallReturnType obligation — the VM must discharge both.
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
        assert!(v
            .obligations()
            .iter()
            .any(|o| matches!(o, VmObligation::CallReturnType { func: 0, pc: 1 })));
    }

    #[test]
    fn dynamic_type_check_obligation_identifies_operand() {
        // fn f(a) { return a + a }  — parameter type unknown → DynamicTypeCheck for Int on reg 0.
        let m = one_fn(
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
        let reg = empty_registry();
        let v = verify(&m, &reg).expect("verifies");
        assert!(v.obligations().iter().any(|o| matches!(
            o,
            VmObligation::DynamicTypeCheck {
                func: 0,
                pc: 0,
                reg: 0,
                expected: ValTy::Int
            }
        )));
    }
}
