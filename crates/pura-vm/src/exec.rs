//! Execution boundary and the instruction dispatcher (M0.4 Batches 1–2).
//!
//! [`run`] is the **only public** entry to execution and takes a [`Verified`] witness — there is **no
//! public path to execute unverified bytecode**. The witness binds the
//! [`NativeRegistry`](pura_bytecode::NativeRegistry) it was verified against, so execution uses
//! `verified.natives()` directly (single authority, no second registry).
//!
//! The core interpreter is the private `execute` — an **internal** entry that runs a given function
//! with given arguments; it still requires a `Verified` witness and never bypasses verification. It is
//! **not** public and is **not** an alternative execution API; it exists so that the crate's own
//! tests can observe the result of a computed function (there is no `print`/CLI yet — those are
//! Batch 3). `run` is a thin wrapper over `execute` for the `main` entry point.
//!
//! Dispatch covers the full M0 ISA. Native calls (`CallNative`, incl. `print`) dispatch generically
//! through an injected [`NativeHost`] (Batch 3) — there is no per-native dispatcher change and no
//! print opcode. Recursion uses the VM's own frame stack (an iterative loop) — it does **not** recurse
//! on the native Rust stack. All arithmetic reuses [`pura_bytecode::ops`] so const-eval and runtime
//! share one semantics.

use std::io::Write;
use std::rc::Rc;

use pura_bytecode::{
    ops, ops::ArithError, BytecodeModule, ClosedArg, ClosedEntry, CmpOp, FuncIdx, FuncTypeEntry,
    FunctionKind, InstanceEntry, Instr, PrimTy, Reg, TypeExpr, TypeRef, TypeResolver, ValTy,
    Verified,
};

use crate::compact::CInstr;
use crate::error::{PanicReport, Secondary, TerminationClass, VmError};
use crate::frame::{CleanupEntry, ExecState, FrameKind};
use crate::limits::{Limits, StepPolicy};
use crate::native::{NativeCtx, NativeFailure, NativeHost};
use crate::resources::ErrorObj;
use crate::value::{
    alloc_or_release, extra_steps, max_units_for_room, structural_eq_metered, CmpBudget, CmpFail,
    HObj, Heap, PlainFunc, TypeEnvs, Value,
};

/// Meters **one** runtime type-resolution site execution (L13). Every unit — a type-expression node
/// substituted, or a frozen-table lookup — is charged to this site's budget **and**, under a finite step policy, to
/// the step budget, both checked **before** the unit of work is done. A new meter is created for each site
/// execution (the per-site scope of L13); the step counter is never reset.
pub(crate) struct ResolveMeter {
    used: u64,
    func: u32,
    pc: u32,
}

impl ResolveMeter {
    pub(crate) fn new(func: u32, pc: u32) -> Self {
        ResolveMeter { used: 0, func, pc }
    }

    fn charge(&mut self, steps: &mut u64, limits: &Limits) -> Result<(), VmError> {
        self.used = self.used.saturating_add(1);
        if self.used > limits.max_resolve_work {
            return Err(VmError::ResolveLimitExceeded {
                func: self.func,
                pc: self.pc,
                max: limits.max_resolve_work,
            });
        }
        charge_steps(steps, limits, 1)
    }

    fn not_found(&self) -> VmError {
        VmError::InstanceNotFound {
            func: self.func,
            pc: self.pc,
        }
    }
}

/// **Lookup-only** runtime type resolution: substitute the activation's environment `tenv` into a
/// verified type expression and canonicalize, looking every resulting application up in the verified
/// frozen universe. Nothing is ever inserted: an absent structure (or a parameter outside `tenv`) is the
/// controlled `InstanceNotFound`. Recursion follows the expression, whose depth the verifier bounded (L4).
pub(crate) fn resolve_arg(
    te: &TypeExpr,
    tenv: &[ClosedArg],
    resolver: &TypeResolver,
    meter: &mut ResolveMeter,
    steps: &mut u64,
    limits: &Limits,
) -> Result<ClosedArg, VmError> {
    meter.charge(steps, limits)?; // substitute/canonicalize this node
    match te {
        TypeExpr::Prim(p) => Ok(ClosedArg::Prim(*p)),
        TypeExpr::Param(k) => tenv
            .get(*k as usize)
            .cloned()
            .ok_or_else(|| meter.not_found()),
        TypeExpr::App { base, args } => {
            let mut cargs = Vec::with_capacity(args.len());
            for a in args {
                cargs.push(resolve_arg(a, tenv, resolver, meter, steps, limits)?);
            }
            meter.charge(steps, limits)?; // the frozen-table lookup
            resolver
                .lookup(&ClosedEntry::Instance(InstanceEntry {
                    base: *base,
                    args: cargs,
                }))
                .map(ClosedArg::Ref)
                .ok_or_else(|| meter.not_found())
        }
        TypeExpr::Func { params, ret } => {
            let mut cparams = Vec::with_capacity(params.len());
            for a in params {
                cparams.push(resolve_arg(a, tenv, resolver, meter, steps, limits)?);
            }
            let cret = resolve_arg(ret, tenv, resolver, meter, steps, limits)?;
            meter.charge(steps, limits)?; // the frozen-table lookup
            resolver
                .lookup(&ClosedEntry::Func(FuncTypeEntry {
                    params: cparams,
                    ret: cret,
                }))
                .map(ClosedArg::Ref)
                .ok_or_else(|| meter.not_found())
        }
        TypeExpr::Coll { ctor, args } => {
            let mut cargs = Vec::with_capacity(args.len());
            for a in args {
                cargs.push(resolve_arg(a, tenv, resolver, meter, steps, limits)?);
            }
            meter.charge(steps, limits)?; // the frozen-table lookup
            resolver
                .lookup(&ClosedEntry::Coll(pura_bytecode::CollEntry {
                    ctor: *ctor,
                    args: cargs,
                }))
                .map(ClosedArg::Ref)
                .ok_or_else(|| meter.not_found())
        }
    }
}

/// The runtime type a resolved canonical argument denotes (a primitive, an instance, or a function type),
/// read from the verified frozen universe. A reference outside it is a controlled `InstanceNotFound`.
fn arg_ty(a: &ClosedArg, resolver: &TypeResolver, func: u32, pc: u32) -> Result<ValTy, VmError> {
    resolver
        .arg_ty(a)
        .ok_or(VmError::InstanceNotFound { func, pc })
}

/// D-CMP: under a finite step policy, charges the additional steps of a comparison of `units` work units — `max(1, ceil(units / 64))`
/// steps in total, the instruction's base step (already charged) included — **before** the comparison.
fn charge_comparison(steps: &mut u64, limits: &Limits, units: u64) -> Result<(), VmError> {
    if let Some(room) = step_room(*steps, limits) {
        if units > max_units_for_room(room) {
            return Err(VmError::StepBudgetExceeded {
                max: step_budget_max(limits),
            });
        }
    }
    // `extra <= room` in finite mode: cannot pass the budget; the checked charge fails closed otherwise.
    charge_steps(steps, limits, extra_steps(units))
}

/// Work units of comparing two strings (D-CMP): the pair visit plus `min(len_a, len_b)` bytes, as in the
/// structural engine.
fn string_pair_units(a: &str, b: &str) -> u64 {
    1u64.saturating_add(a.len().min(b.len()) as u64)
}

/// Structural equality through the single engine, with the per-operation budget and, under a finite step policy,
/// the step meter (D-CMP); the additional steps are added to `steps` on completion.
#[allow(clippy::too_many_arguments)]
fn metered_structural_eq(
    av: &Value,
    bv: &Value,
    heap: &Heap,
    tenvs: &TypeEnvs,
    steps: &mut u64,
    limits: &Limits,
    func: u32,
    pc: u32,
) -> Result<bool, VmError> {
    let mut budget = CmpBudget::new(limits.max_eq_work, step_room(*steps, limits));
    match structural_eq_metered(av, bv, heap, tenvs, &mut budget) {
        Ok(equal) => {
            // Within the room the budget was capped to (finite mode); the checked charge fails closed otherwise.
            charge_steps(steps, limits, extra_steps(budget.consumed()))?;
            Ok(equal)
        }
        Err(CmpFail::EqWork) => Err(VmError::EqLimitExceeded { func, pc }),
        Err(CmpFail::Integrity) => Err(VmError::HeapIntegrity),
        // Only a finite step room can stop a comparison (ordinary mode caps it by `max_eq_work` alone).
        Err(CmpFail::Steps) => Err(VmError::StepBudgetExceeded {
            max: step_budget_max(limits),
        }),
    }
}

/// Ordering over strings: lexicographic by Unicode scalar value (Rust's `str` ordering compares UTF-8
/// bytes, which orders exactly as the scalar values do).
fn str_cmp(op: CmpOp, a: &str, b: &str) -> bool {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let o = a.cmp(b);
    match op {
        CmpOp::Lt => o == Less,
        CmpOp::Le => o != Greater,
        CmpOp::Gt => o == Greater,
        CmpOp::Ge => o != Less,
        CmpOp::Eq => o == Equal,
        CmpOp::Ne => o != Equal,
    }
}

fn arith_to_vm(e: ArithError, func: u32, pc: u32) -> VmError {
    match e {
        ArithError::IntOverflow => VmError::IntOverflow { func, pc },
        ArithError::DivByZero => VmError::DivByZero { func, pc },
        ArithError::RemByZero => VmError::RemByZero { func, pc },
        ArithError::ShiftCount => VmError::ShiftCount { func, pc },
    }
}

fn native_fail_to_vm(e: NativeFailure, func: u32, pc: u32, limits: &Limits) -> VmError {
    match e {
        NativeFailure::OutputWrite => VmError::OutputWriteFailed { func, pc },
        NativeFailure::NotPrintable { found } => VmError::NotPrintable { func, pc, found },
        NativeFailure::ReturnContract { expected, found } => VmError::NativeReturnContract {
            func,
            pc,
            expected,
            found,
        },
        NativeFailure::FormatLimitExceeded => VmError::FormatLimitExceeded { func, pc },
        NativeFailure::StepBudget => VmError::StepBudgetExceeded {
            max: step_budget_max(limits),
        },
        NativeFailure::ArgumentContract => VmError::NativeArgumentContract { func, pc },
        NativeFailure::ResourceTableExhausted => VmError::ResourceTableExhausted { func, pc },
        NativeFailure::AcquisitionFailed => VmError::AcquisitionFailed { func, pc },
        NativeFailure::ResourceStale => VmError::ResourceStale { func, pc },
        NativeFailure::HeapObjectLimit => VmError::ObjectLimitExceeded {
            max: limits.max_objects,
        },
        NativeFailure::HeapBytes => VmError::HeapBytesExceeded {
            max: limits.max_heap_bytes,
        },
        NativeFailure::HeapStorage => VmError::HeapStorageUnavailable,
        NativeFailure::HeapIntegrity => VmError::HeapIntegrity,
        NativeFailure::KeyWork => VmError::KeyWorkLimitExceeded {
            func,
            pc,
            max: limits.max_key_work,
        },
        NativeFailure::IndexOutOfBounds { index, len } => VmError::IndexOutOfBounds {
            func,
            pc,
            index,
            len,
        },
        NativeFailure::CollectionLength => VmError::CollectionLengthExceeded { func, pc },
    }
}

/// Executes a **verified** module from its `main` entry point, writing program output through `out`,
/// and returns `main`'s result.
///
/// An unverified `BytecodeModule` cannot be executed — this does not compile:
/// ```compile_fail
/// use pura_vm::{run, Limits, NativeHost};
/// use pura_bytecode::BytecodeModule;
/// let m = BytecodeModule::new();
/// let mut out = Vec::new();
/// let _ = run(&m, &NativeHost::new(), &mut out, &Limits::default()); // not a `Verified` witness
/// ```
///
/// # Errors
/// A [`VmError`] for a missing entry point, a native-host/registry mismatch, a resource limit, an
/// uninitialized read, a type error, a checked-arithmetic failure, a native failure, or an output
/// write failure.
pub fn run(
    verified: &Verified,
    host: &NativeHost,
    out: &mut dyn Write,
    limits: &Limits,
) -> Result<Value, VmError> {
    let module = verified.module();
    // Executable admission (application entry): only **plain** functions named `main` are candidates. A closure body
    // named `main` is never the entry point; structural verification itself requires no entry point at all.
    let mut candidates = module
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.kind == FunctionKind::Plain && f.name == "main")
        .map(|(i, _)| i);
    let main_idx = match (candidates.next(), candidates.next()) {
        (None, _) => {
            return Err(if module.functions.iter().any(|f| f.name == "main") {
                VmError::BadEntryPointKind
            } else {
                VmError::NoEntryPoint
            });
        }
        (Some(_), Some(_)) => {
            let count = 2 + candidates.count();
            return Err(VmError::AmbiguousEntryPoint {
                count: u32::try_from(count).unwrap_or(u32::MAX),
            });
        }
        (Some(i), None) => i,
    };
    // The entry point must be `() -> Unit` (ADR-0025) and non-generic: no parameters or type arguments to supply at
    // startup, and a Unit result. Validated before execution so a malformed entry is a controlled failure.
    let main_fn = &module.functions[main_idx];
    if main_fn.is_generic() {
        return Err(VmError::BadEntryPointSignature {
            arity: main_fn.arity,
            ret: ValTy::Unit,
            generic: true,
        });
    }
    if !main_fn.params_ty.is_empty() || main_fn.ret_ty != TypeExpr::Prim(PrimTy::Unit) {
        return Err(VmError::BadEntryPointSignature {
            arity: main_fn.arity,
            ret: verified
                .try_type_resolver()
                .map_err(|_| VmError::HeapStorageUnavailable)?
                .resolve(&main_fn.ret_ty)
                .unwrap_or(ValTy::Unit),
            generic: false,
        });
    }
    // The entry returns `Unit` (checked above and by the verifier); any other exported root is an integrity fault.
    execute(verified, host, FuncIdx(main_idx as u32), &[], out, limits)?
        .into_inline()
        .ok_or(VmError::HeapIntegrity)
}

/// Test helper: [`execute`] for an inline result (a heap-valued result is reported as its exported form in the panic).
#[cfg(test)]
pub(crate) fn execute_value(
    verified: &Verified,
    host: &NativeHost,
    entry: FuncIdx,
    args: &[Value],
    out: &mut dyn Write,
    limits: &Limits,
) -> Result<Value, VmError> {
    execute(verified, host, entry, args, out, limits).map(|x| {
        let shown = format!("{x:?}");
        x.into_inline()
            .unwrap_or_else(|| panic!("expected an inline result, got {shown}"))
    })
}

/// Internal interpreter: runs `entry` with `args` placed in its leading registers, writing native
/// output through `out`. Requires a `Verified` witness; **not** public (no alternative public
/// execution API). Used by `run` and by the crate's own tests to observe a computed result.
#[allow(clippy::too_many_arguments)]
pub(crate) fn execute(
    verified: &Verified,
    host: &NativeHost,
    entry: FuncIdx,
    args: &[Value],
    out: &mut dyn Write,
    limits: &Limits,
) -> Result<crate::export::Exported, VmError> {
    // The limits are validated before anything else (never clamped).
    limits.validate()?;
    // Frame admission: every function's register window must fit the frame limit in force for this run (the
    // default, or the host's own configuration), so a program that cannot run under it is refused before any
    // instruction executes, not when the function is first called. The same check guards each frame's
    // allocation at call time (defense in depth).
    for (i, f) in verified.module().functions.iter().enumerate() {
        if f.num_registers > limits.max_frame_registers {
            return Err(VmError::FrameTooLarge {
                func: u32::try_from(i).unwrap_or(u32::MAX),
                requested: f.num_registers,
                max: limits.max_frame_registers,
            });
        }
    }
    // One interpreter, compiled once per step policy: finite execution counts every dispatched instruction;
    // ordinary execution has no per-instruction accounting at all. Instruction semantics are shared (the same body).
    match limits.steps {
        StepPolicy::Ordinary => execute_mode::<false>(verified, host, entry, args, out, limits, 0),
        StepPolicy::Finite(budget) => {
            execute_mode::<true>(verified, host, entry, args, out, limits, budget.get())
        }
    }
}

/// A phase of a run's preparation (the work between verification and the first instruction).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PreparePhase {
    /// Sizing the module: one unit per function.
    Sizing,
    /// The run's single type resolver: one unit per closed type of the verified universe.
    Resolver,
    /// The agreement of the host catalog with the verified registry: one unit per native.
    Catalog,
    /// The reference-register sets: one unit per instruction.
    RefSets,
    /// The internal instruction stream: one unit per instruction.
    Lowering,
    /// The constant table: one unit per constant.
    Constants,
    /// The `Option`-match fusion analysis: `compact::OPT_MATCH_SITE_UNITS` per site analyzed (optional work, paid
    /// only from what the budget leaves after the mandatory phases; never a refusal).
    OptionFusion,
}

/// The preparation work of one run, charged before each phase works (checked arithmetic; a charge that would pass the
/// limit, or overflow, refuses the run and is not recorded as used).
pub(crate) struct PrepareMeter {
    used: u64,
    max: u64,
}

impl PrepareMeter {
    pub(crate) fn new(limits: &Limits) -> Self {
        PrepareMeter {
            used: 0,
            max: limits.max_prepare_work,
        }
    }

    /// # Errors
    /// [`VmError::PrepareWorkExceeded`] when `units` more would exceed the limit; the phase must then not run.
    pub(crate) fn charge(&mut self, phase: PreparePhase, units: u64) -> Result<(), VmError> {
        let total = self.used.checked_add(units).filter(|t| *t <= self.max);
        #[cfg(test)]
        test_hooks::note_prepare(phase, units, total.is_some());
        let _ = phase;
        self.used = total.ok_or(VmError::PrepareWorkExceeded { max: self.max })?;
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn used(&self) -> u64 {
        self.used
    }

    /// Optional work: charges `units_per_item` for as many of `items` as fit while leaving `reserve` units for the
    /// mandatory phases still to come; returns how many items were paid for (0 when none fits). Never refuses.
    pub(crate) fn charge_optional(
        &mut self,
        phase: PreparePhase,
        items: u64,
        units_per_item: u64,
        reserve: u64,
    ) -> u64 {
        let room = self.max.saturating_sub(self.used).saturating_sub(reserve);
        let n = items.min(room / units_per_item.max(1));
        let units = n * units_per_item;
        // Recorded only when it charges something (an optional phase that does no work is not a phase of the run).
        #[cfg(test)]
        if units > 0 {
            test_hooks::note_prepare(phase, units, true);
        }
        let _ = phase;
        self.used += units;
        n
    }
}

/// The interpreter body. `METERED` is `true` exactly under a finite step policy, and `step_max` is then that policy's
/// budget, taken once here where the mode is selected: the metered instance charges against this value and never
/// tests the policy again. The ordinary instance receives 0 and never reads it.
#[allow(clippy::too_many_arguments)]
fn execute_mode<const METERED: bool>(
    verified: &Verified,
    host: &NativeHost,
    entry: FuncIdx,
    args: &[Value],
    out: &mut dyn Write,
    limits: &Limits,
    step_max: u64,
) -> Result<crate::export::Exported, VmError> {
    let module = verified.module();
    // One lookup-only resolver over the **verified frozen universe** taken from the same witness (the
    // serialized table plus the closure-generated instances): it resolves closed types at the call/return/
    // entry boundaries and every runtime generic resolution. The witness borrows the module immutably, so
    // this universe belongs to exactly this module; it cannot be extended during execution.
    //
    // Preparation work is charged before each phase does it (`Limits::max_prepare_work`): sizing, this resolver, the
    // catalog agreement, and below the reference-register sets, the internal instruction stream and the constants.
    let mut prepare = PrepareMeter::new(limits);
    prepare.charge(PreparePhase::Sizing, module.functions.len() as u64)?;
    let total_instructions = module
        .functions
        .iter()
        .try_fold(0u64, |n, f| n.checked_add(f.code.len() as u64))
        .ok_or(VmError::HeapIntegrity)?;
    let instances = verified.frozen_instances();
    prepare.charge(PreparePhase::Resolver, instances.len() as u64)?;
    // Fallible construction (no allocation outside `try_reserve`): a refused reservation is the controlled
    // `HeapStorageUnavailable`, before any later phase or the run's heap exists.
    if crate::exec::prep_reserve_fails() {
        return Err(VmError::HeapStorageUnavailable);
    }
    let resolver = verified
        .try_type_resolver()
        .map_err(|_| VmError::HeapStorageUnavailable)?;
    // The host's contracts must match the registry the module was verified against — the executed
    // native implementation and the verified contract are then provably the same (no divergence).
    prepare.charge(PreparePhase::Catalog, host.len() as u64)?;
    let lower_ctx = crate::ext::LowerCtx::new(verified, &resolver, host)?;
    let entry_fn = module
        .functions
        .get(entry.0 as usize)
        .ok_or(VmError::NoEntryPoint)?;
    // An entry activation has no caller to supply type arguments, and the verifier's closure roots only
    // non-generic entry points, so a generic entry function is refused before anything executes.
    if entry_fn.is_generic() {
        return Err(VmError::UnsupportedGenerics {
            what: "generic entry point",
        });
    }
    if entry_fn.kind != FunctionKind::Plain {
        return Err(VmError::BadEntryPointKind);
    }

    // Entry boundary: each supplied argument must match the entry function's declared parameter
    // type (v2). Every function entry — a direct `Call` *and* this initial frame — is type-checked, so
    // the verifier's assumption that a parameter register holds its declared type is always honored.
    // (Supplying fewer arguments than parameters leaves the remaining parameter registers
    // uninitialized, which is itself a controlled read error if the body uses them.)
    // The entry function is non-generic (refused above otherwise): its parameter types are the ones the
    // verifier resolved in the frozen universe, read without re-resolving them.
    let (entry_params, _) = verified
        .closed_signature(entry)
        .ok_or(VmError::InstanceNotFound {
            func: entry.0,
            pc: 0,
        })?;
    // Entry arguments (a crate-internal path; `run` passes none) are checked before the run's heap exists: every
    // argument with the shallow type rule, in argument order, so no rejected entry consumes a heap identity. Only
    // inline values can be supplied (heap values exist only inside a run): a heap reference is foreign (integrity). A
    // function value is accepted only as a plain, non-generic value whose signature is its function's declared
    // signature.
    let mut entry_args = Vec::new();
    entry_args
        .try_reserve_exact(crate::exec::prep_len(args.len()))
        .map_err(|_| VmError::HeapStorageUnavailable)?;
    for (i, v) in args.iter().enumerate() {
        // A heap reference (necessarily foreign) is refused after the inline argument checks (below).
        let Some(found) = v.inline_ty() else { continue };
        if let Some(&expected) = entry_params.get(i) {
            if found != expected {
                return Err(VmError::ArgTypeMismatch {
                    func: entry.0,
                    pc: 0,
                    arg: i as u16,
                    expected,
                    found,
                });
            }
        }
    }
    if args.iter().any(|v| v.inline_ty().is_none()) {
        return Err(VmError::HeapIntegrity);
    }
    for v in args {
        entry_args.push(v.inline_copy().ok_or(VmError::HeapIntegrity)?);
    }
    // After all the argument type checks: a function value is accepted only as a plain, non-generic value whose
    // signature identity is its function's own; otherwise `NotCallable`.
    for v in args {
        if let Value::Func(f) = v {
            let plain = module
                .functions
                .get(f.func as usize)
                .is_some_and(|t| t.kind == FunctionKind::Plain);
            if f.tenv != 0 || !plain || verified.sig_id(FuncIdx(f.func)) != Some(f.sig) {
                return Err(VmError::NotCallable {
                    func: entry.0,
                    pc: 0,
                    found: ValTy::Func(f.sig),
                });
            }
        }
    }
    // The run's heap is created after every static entry check.
    let mut state = ExecState::try_new(limits)?;
    let mut consts: Vec<Value> = Vec::new();
    // The run proper. Every value it leaves behind (registers, frame callees, cleanup entries, pending unwinding
    // cleanups, constants) is released by the teardown below, which runs before the result is published.
    let mut unwind: Option<Unwind> = None;
    let result = (|| -> Result<Value, VmError> {
        state.push_frame(
            entry,
            entry_fn.num_registers,
            Reg(0),
            entry_args,
            None,
            None,
            FrameKind::Ordinary,
            limits,
        )?;
        // Per-run decoded program data, after the entry frame's admission: the reference-register sets and the compact
        // instruction stream of the simple loop, then the constant table, all charged against
        // `max_decoded_bytes` before they are allocated.
        let mut decoded: u64 = 0;
        prepare.charge(PreparePhase::RefSets, total_instructions)?;
        let refsets =
            crate::compact::RefSets::build_verified(module, verified, limits, &mut decoded)?;
        prepare.charge(PreparePhase::Lowering, total_instructions)?;
        // The `Option`-match fusion analysis is optional: only structural candidate sites (constant-time check, part of
        // the lowering scan), each paid before lowering at its bounded cost, from what the budget leaves after the constant table's mandatory charge.
        let fusion_sites = module
            .functions
            .iter()
            .map(|f| {
                (0..f.code.len())
                    .filter(|&pc| crate::compact::option_match_candidate(&lower_ctx, &f.code, pc))
                    .count() as u64
            })
            .sum::<u64>();
        lower_ctx.set_fusion_quota(prepare.charge_optional(
            PreparePhase::OptionFusion,
            fusion_sites,
            crate::compact::OPT_MATCH_SITE_UNITS,
            module.consts.entries().len() as u64,
        ));
        let compact = crate::compact::CompactCode::build(
            module,
            Some(&lower_ctx),
            Some(&refsets),
            limits,
            &mut decoded,
        )?;
        state.set_refsets(refsets);
        // The run's total decoded charge (read by the test seam below; enforced here).
        let _decoded_total = (module.consts.entries().len() as u64)
            .checked_mul(std::mem::size_of::<Value>() as u64)
            .and_then(|b| decoded.checked_add(b))
            .filter(|t| *t <= limits.max_decoded_bytes)
            .ok_or(VmError::DecodedBytesExceeded {
                max: limits.max_decoded_bytes,
            })?;
        // The constant pool is materialized once into the run's heap after the entry frame's admission, so every error
        // reported before the first instruction keeps its precedence; `LoadConst` then duplicates.
        prepare.charge(
            PreparePhase::Constants,
            module.consts.entries().len() as u64,
        )?;
        consts
            .try_reserve_exact(crate::exec::prep_len(module.consts.entries().len()))
            .map_err(|_| VmError::HeapStorageUnavailable)?;
        #[cfg(test)]
        test_hooks::LAST_DECODED.with(|d| d.set(Some((_decoded_total, compact.retained_bytes()))));
        for c in module.consts.entries() {
            consts.push(
                crate::value::from_const(c, &mut state.heap)
                    .map_err(|e| VmError::from_heap(e, limits))?,
            );
        }
        let consts = &consts;

        // The unwinding state of a controlled panic (owned here, outside every frame, so popping frames and running
        // cleanups cannot drop it). `None` while executing normally.
        let hot = Hot {
            verified,
            module,
            limits,
            compact: &compact,
        };
        let mut cache = CodeCache {
            entries: [None, None],
        };
        loop {
            // Instructions run here, one after another, until one ends the run, returns from a frame run while unwinding,
            // or fails: only those leave this inner loop. Its failure is classified below: a controlled panic unwinds
            // (running the registered cleanups); a resource-limit or integrity failure ends the run at once.
            let flow = (|| -> Result<Flow, VmError> {
                loop {
                    // The top frame's simple instructions (register arithmetic, comparisons, copies, constants, jumps)
                    // run in `run_simple` with the frame, its code and its pc held locally; it returns at the first
                    // instruction it does not handle, with the frame's pc on it (or on the failing instruction). That
                    // instruction runs below, from the frame state, and the loop starts again from the (possibly new) top
                    // frame. The module is immutable for the whole run, so the code is looked up from the frame each time.
                    // Simple instructions and ordinary calls and returns run in `run_simple`; it returns at the first
                    // instruction it does not handle, with the top frame's pc on it (after the integrity check point).
                    let (func_id, pc, code) =
                        run_simple::<METERED>(&mut state, &hot, &mut cache, consts, step_max)?;
                    #[cfg(test)]
                    GENERAL_ENTRIES.with(|c| c.set(c.get() + 1));
                    if METERED {
                        charge_finite(&mut state.steps, step_max, 1)?;
                    }
                    let pcu = pc as u32;
                    // The instruction is borrowed from the verified module, which is immutable for the whole run: `Copy`
                    // operands are copied out by the patterns and vector operands are read in place (no per-dispatch clone).
                    let instr = &code[pc];

                    match *instr {
                        Instr::LoadConst { .. }
                        | Instr::Move { .. }
                        | Instr::IntArith { .. }
                        | Instr::FloatArith { .. }
                        | Instr::NegInt { .. }
                        | Instr::NegFloat { .. }
                        | Instr::Not { .. }
                        | Instr::IntCmp { .. }
                        | Instr::FloatCmp { .. }
                        | Instr::BoolEq { .. }
                        | Instr::IntBits { .. }
                        | Instr::Jump { .. }
                        | Instr::JumpIfFalse { .. }
                        | Instr::GetField { .. }
                        | Instr::SetField { .. } => {
                            // Executed only by `run_simple`, which returns only at an instruction it does not handle (the
                            // single implementation of these instructions); reaching one here is a broken internal
                            // invariant of this loop, not a property of the program.
                            unreachable!("a simple instruction reached the general dispatch")
                        }
                        // Format v8: each collection instruction is one out-of-line call (`coll_ops`), so the general
                        // dispatch keeps its own register pressure.
                        Instr::CollNew { dst, ty, reserve } => {
                            let ctor = collection_type(
                                verified, &resolver, &mut state, ty, func_id, pcu, limits,
                            )?;
                            crate::coll_ops::coll_new(
                                &mut state, dst, ctor, reserve, func_id, pcu, limits,
                            )?;
                        }
                        Instr::Upgrade { dst, src, ty } => {
                            let option = construction_type(
                                module, &resolver, &mut state, ty, func_id, pcu, limits,
                            )?;
                            crate::coll_ops::upgrade(&mut state, dst, src, option, pcu, limits)?;
                        }
                        Instr::CollExtend { .. }
                        | Instr::IndexGet { .. }
                        | Instr::IndexSet { .. }
                        | Instr::MapSetInt { .. }
                        | Instr::Len { .. }
                        | Instr::CollKey { .. }
                        | Instr::IterInit { .. }
                        | Instr::IterNext { .. }
                        | Instr::MapMatch { .. }
                        | Instr::MakeWeak { .. } => {
                            crate::coll_ops::exec(&mut state, instr, func_id, pcu, limits)?;
                        }
                        // A typed native call: as `CallNative` (argument window charged and duplicated first), with the
                        // return type the site declares, resolved for this activation (metered when open).
                        // Out of line (one call per general instruction, keeping the dispatch's register pressure).
                        Instr::CallNativeT {
                            native,
                            base,
                            argc,
                            dst,
                            ret,
                        } => {
                            // A fused `Option` match never reaches this dispatch (the simple loop leaves toward the
                            // driver's `OptMatch` arm); any other path runs the original, unfused instructions.
                            call_native_typed(
                                host, verified, module, instances, &resolver, &mut state, out,
                                limits, native.0, base, argc, dst, ret, func_id, pcu,
                            )?;
                        }
                        Instr::StrEq { ne, dst, a, b } => {
                            let f = state.top();
                            let (av, bv) = (f.read_str(a, pcu)?, f.read_str(b, pcu)?);
                            charge_comparison(
                                &mut state.steps,
                                limits,
                                string_pair_units(&av, &bv),
                            )?;
                            let mut f = top(&mut state);
                            f.write(dst, Value::Bool(eq_ne(*av == *bv, ne)));
                            f.pc += 1;
                        }
                        Instr::CompositeEq { ne, dst, a, b } => {
                            // Read both operands before writing `dst` (aliasing-safe: `dst==a`, `dst==b`, `a==b` all
                            // well-defined). The single fallible engine computes structural equality; a budget exhaust
                            // is a controlled error for BOTH `==` and `!=`, never a silent result.
                            let (f, tenvs, steps) = state.top_cmp();
                            let av = f.read(a, pcu)?;
                            let bv = f.read(b, pcu)?;
                            let equal = metered_structural_eq(
                                av, bv, f.heap, tenvs, steps, limits, func_id, pcu,
                            )?;
                            let mut f = top(&mut state);
                            f.write(dst, Value::Bool(eq_ne(equal, ne)));
                            f.pc += 1;
                        }
                        Instr::ValueEq { ne, dst, a, b } => {
                            // Value-polymorphic structural equality through the single resource-bounded engine (IEEE
                            // `NaN != NaN`, no allocation-identity shortcut); a budget exhaust is a controlled error for
                            // both `==` and `!=`. The verifier guarantees one static operand type; differing runtime
                            // types are a controlled error (defense in depth). Both operands are read before `dst`.
                            let (f, tenvs, steps) = state.top_cmp();
                            let av = f.read(a, pcu)?;
                            let bv = f.read(b, pcu)?;
                            let (ta, tb) = (av.vty(f.heap)?, bv.vty(f.heap)?);
                            if ta != tb {
                                return Err(VmError::TypeError {
                                    func: func_id,
                                    pc: pcu,
                                    expected: ta,
                                    found: tb,
                                });
                            }
                            let equal = metered_structural_eq(
                                av, bv, f.heap, tenvs, steps, limits, func_id, pcu,
                            )?;
                            let mut f = top(&mut state);
                            f.write(dst, Value::Bool(eq_ne(equal, ne)));
                            f.pc += 1;
                        }
                        Instr::ValueCmp { op, dst, a, b } => {
                            // Ordering over {Int, Float, String}: `Int` signed; `Float` IEEE-754 (any ordered comparison
                            // with `NaN` is false, `NaN != x` is true — the same rule as `FloatCmp`); `String`
                            // lexicographic by Unicode scalar value. Any other operand pair is a controlled error.
                            let (f, _, steps) = state.top_cmp();
                            let (xv, yv) = (f.read(a, pcu)?, f.read(b, pcu)?);
                            let r = match (xv, yv) {
                                (Value::Int(x), Value::Int(y)) => ops::int_cmp(op, *x, *y),
                                (Value::Float(x), Value::Float(y)) => ops::float_cmp(op, *x, *y),
                                (x, y) => match (x.as_str(f.heap), y.as_str(f.heap)) {
                                    (Some(x), Some(y)) => {
                                        charge_comparison(steps, limits, string_pair_units(x, y))?;
                                        str_cmp(op, x, y)
                                    }
                                    _ => {
                                        let (tx, ty) = (x.vty(f.heap)?, y.vty(f.heap)?);
                                        return Err(VmError::TypeError {
                                            func: func_id,
                                            pc: pcu,
                                            expected: if tx == ty { ValTy::Int } else { tx },
                                            found: ty,
                                        });
                                    }
                                },
                            };
                            let mut f = top(&mut state);
                            f.write(dst, Value::Bool(r));
                            f.pc += 1;
                        }
                        Instr::Call {
                            func,
                            base,
                            argc,
                            dst,
                            ref targs,
                        } => {
                            let callee = module
                                .functions
                                .get(func.0 as usize)
                                .expect("verified: callee index in range");
                            // BC-04: account for the argument-window work of this call, and CHECK the
                            // budget **before** processing the arguments — an over-budget call is rejected before
                            // doing the work, not on the next dispatch iteration.
                            charge_steps(&mut state.steps, limits, u64::from(argc))?;
                            // The arguments are the caller's window [base, base+argc), read left to right: every register
                            // must be initialized (checked here, first, as before); v7: they become the callee's first
                            // registers in place (overlapping windows) when it is entered, with nothing collected between.
                            {
                                let caller = state.top();
                                for i in 0..u32::from(argc) {
                                    caller.read(Reg(base.0 + i), pcu)?;
                                }
                            }
                            // A generic callee: resolve the call's type arguments in the caller's activation
                            // environment — the callee's environment — and its declared parameter types under it. One
                            // resolution site (L13), every unit also charged to a finite step budget, all before the
                            // callee frame exists.
                            let mut callee_env: Option<Rc<Vec<ClosedArg>>> = None;
                            let mut generic_params: Option<Rc<[ValTy]>> = None;
                            // A generic call site already resolved under the same caller environment: reuse its result
                            // and charge exactly the resolution work it stands for (see `GenericSite`).
                            let is_generic_call = callee.is_generic() || !targs.is_empty();
                            // Only a generic call reads the caller's environment (a non-generic call pays nothing here);
                            // it is borrowed for the table lookup and copied only when a miss records it.
                            let site_slot = if is_generic_call {
                                crate::frame::GenericSite::slot(func_id, pcu, false)
                            } else {
                                0
                            };
                            let cached = if is_generic_call {
                                state
                                    .generic_sites
                                    .get(site_slot)
                                    .and_then(Option::as_ref)
                                    .filter(|e| e.matches(func_id, pcu, false, state.top_tenv()))
                                    .map(|e| e.units)
                            } else {
                                None
                            };
                            // A hit: its parameter types are read in place from the entry below (nothing changes the
                            // table in between), and only the callee environment is shared into the new frame.
                            let mut hit_slot = None;
                            if let Some(units) = cached {
                                crate::frame::note_site_hit(false);
                                charge_steps(&mut state.steps, limits, units)?;
                                hit_slot = Some(site_slot);
                            } else if is_generic_call {
                                let caller_env = state.top_tenv().cloned();
                                let mut callee_tenv: Vec<ClosedArg> =
                                    Vec::with_capacity(targs.len());
                                let mut meter = ResolveMeter::new(func_id, pcu);
                                if targs.len() != callee.generic_params.len() {
                                    return Err(meter.not_found());
                                }
                                // Borrow the caller's environment (no copy: copying it would be uncharged work
                                // proportional to its type-parameter count) alongside the step counter.
                                let (caller_tenv, steps) = state.top_tenv_and_steps();
                                for t in targs {
                                    callee_tenv.push(resolve_arg(
                                        t,
                                        caller_tenv,
                                        &resolver,
                                        &mut meter,
                                        steps,
                                        limits,
                                    )?);
                                }
                                let mut ps = Vec::with_capacity(callee.params_ty.len());
                                for t in &callee.params_ty {
                                    ps.push(arg_ty(
                                        &resolve_arg(
                                            t,
                                            &callee_tenv,
                                            &resolver,
                                            &mut meter,
                                            steps,
                                            limits,
                                        )?,
                                        &resolver,
                                        func_id,
                                        pcu,
                                    )?);
                                }
                                let params: Rc<[ValTy]> = ps.into();
                                callee_env =
                                    (!callee_tenv.is_empty()).then(|| Rc::new(callee_tenv));
                                generic_params = Some(params.clone());
                                state.remember_site(
                                    site_slot,
                                    crate::frame::GenericSite {
                                        func: func_id,
                                        pc: pcu,
                                        env: caller_env,
                                        units: meter.used,
                                        callee_env: callee_env.clone(),
                                        params,
                                        ret: None,
                                    },
                                );
                            }
                            // Call boundary: each argument's runtime type must match the callee's declared
                            // parameter type (v2, ADR-0025). The verifier accepts statically-unprovable arguments
                            // as an obligation; the VM discharges it here, so a value of the wrong type cannot pass
                            // through `Move`/`Return` untyped (closes the C13 / KL-0014 gap). `callee.params.len()`
                            // equals `argc` (arity verified; signature/arity consistency verified).
                            // A non-generic callee's concrete parameter types were resolved once by verification in the
                            // frozen universe: each argument check is a constant-time comparison, with no per-call
                            // resolution work (the argument window itself is charged to a finite step budget above).
                            let hit_params: Option<&[ValTy]> = hit_slot.map(|slot| {
                                &*state.generic_sites[slot]
                                    .as_ref()
                                    .expect("the entry found above")
                                    .params
                            });
                            let generic_params: Option<&[ValTy]> =
                                hit_params.or(generic_params.as_deref());
                            let closed_params = match &generic_params {
                                Some(_) => None,
                                None => Some(
                                    verified
                                        .closed_signature(func)
                                        .ok_or_else(|| VmError::InstanceNotFound {
                                            func: func_id,
                                            pc: pcu,
                                        })?
                                        .0,
                                ),
                            };
                            let caller = state.top();
                            for i in 0..usize::from(argc) {
                                let v = caller.read(Reg(base.0 + i as u32), pcu)?;
                                // A generic callee's parameter types were substituted above; a non-generic callee's come
                                // from its verified signature. Both are always checked.
                                let expected = match (&generic_params, closed_params) {
                                    (Some(ps), _) => Some(*ps.get(i).ok_or_else(|| {
                                        VmError::InstanceNotFound {
                                            func: func_id,
                                            pc: pcu,
                                        }
                                    })?),
                                    (None, Some(ps)) => Some(*ps.get(i).ok_or_else(|| {
                                        VmError::InstanceNotFound {
                                            func: func_id,
                                            pc: pcu,
                                        }
                                    })?),
                                    (None, None) => None,
                                };
                                if let Some(expected) = expected {
                                    let found = v.vty_fast(caller.heap)?;
                                    // A collection value carries its kind; its element types are proven by
                                    // verification (equality first: the kind check runs only on a mismatch).
                                    if found != expected && !verified.conforms(found, expected) {
                                        return Err(VmError::ArgTypeMismatch {
                                            func: func_id,
                                            pc: pcu,
                                            arg: i as u16,
                                            expected,
                                            found,
                                        });
                                    }
                                }
                            }
                            let tenv = match hit_slot {
                                Some(slot) => state.generic_sites[slot]
                                    .as_ref()
                                    .expect("the entry found above")
                                    .callee_env
                                    .clone(),
                                None => callee_env,
                            };
                            // The caller resumes after the call; advance its pc before entering the callee.
                            top(&mut state).pc = pc + 1;
                            // Admit the callee frame (size, depth, aggregate) before allocating it, overlap its window
                            // with the argument window (v7: arguments passed in place) and push it; `dst` is where its
                            // result lands. Every argument register was checked initialized above, in this instruction,
                            // with no change since.
                            state.enter_call_args_checked(
                                func,
                                callee.num_registers,
                                dst,
                                base,
                                argc,
                                tenv,
                                None,
                                limits,
                            )?;
                        }
                        Instr::CallNative {
                            native,
                            base,
                            argc,
                            dst,
                        } => {
                            // BC-04: account for the native call's argument-window work and CHECK the
                            // budget **before** evaluating arguments and **before invoking the host**, so an
                            // over-budget native call produces no external effects (no host call, no output).
                            charge_steps(&mut state.steps, limits, u64::from(argc))?;
                            // Evaluate arguments left to right from the caller's window [base, base+argc).
                            // Each argument is a new owned reference (`+1` for a heap object), released after
                            // the call; a failed read releases what was already taken.
                            let mut argvals: Vec<Value> = Vec::with_capacity(argc as usize);
                            {
                                let mut f = top(&mut state);
                                for i in 0..u32::from(argc) {
                                    match f.dup_reg(Reg(base.0 + i), pcu) {
                                        Ok(v) => argvals.push(v),
                                        Err(e) => {
                                            for v in argvals {
                                                v.release(f.heap);
                                            }
                                            return Err(e);
                                        }
                                    }
                                }
                            }
                            // Dispatch generically via the host (no per-native dispatcher change, no print
                            // opcode). A missing implementation is a controlled error, never a silent success.
                            // A disposer called with one handle goes through the central disposal: it checks that this native is
                            // that handle type's disposer, then releases the slot before the call (at most one effective disposal).
                            let result = match argvals.as_slice() {
                                [Value::Handle(h)] if host.is_disposer(native.0) => dispose_handle(
                                    host, verified, module, instances, &mut state, out, limits, *h,
                                    native.0, func_id, pcu,
                                ),
                                _ => call_native(
                                    host, verified, module, instances, &mut state, out, limits,
                                    native.0, &argvals, func_id, pcu, None,
                                ),
                            };
                            for v in argvals {
                                v.release(&mut state.heap);
                            }
                            let result = result?;
                            let mut f = top(&mut state);
                            f.write(dst, result);
                            f.pc += 1;
                        }
                        Instr::Return { src } => {
                            // The result's type, read (and the register required initialized) first; the value itself is
                            // moved out of the returning frame once every check has passed and the frame is popped (a
                            // move instead of a clone: the frame is released right after, so every reference count ends
                            // the same).
                            let result_ty = {
                                let f = state.top();
                                match src {
                                    Some(r) => f.read(r, pcu)?.vty_fast(f.heap)?,
                                    None => ValTy::Unit,
                                }
                            };
                            // Return boundary: the result must match this function's declared return type
                            // (v2). Enforced for every return form (BC-02), including the value-less Unit return,
                            // so a wrong-typed value cannot leave a function undetected.
                            // Resolve this function's declared return type (v4, closed) and re-check. A verified
                            // module always resolves; an unresolvable entry (impossible here) leaves the verifier's
                            // guarantee in force rather than creating an acceptance path.
                            let this_fn = module
                                .functions
                                .get(func_id as usize)
                                .ok_or_else(|| VmError::NoEntryPoint)?;
                            // A generic function's declared return type is resolved under this activation's
                            // environment (its own L13 site, charged to a finite step budget too) and always checked.
                            let generic_ret = if this_fn.is_generic() {
                                let site_slot = crate::frame::GenericSite::slot(func_id, pcu, true);
                                // The activation's environment is borrowed for the lookup, copied only when a miss
                                // records it.
                                let cached = state
                                    .generic_sites
                                    .get(site_slot)
                                    .and_then(Option::as_ref)
                                    .filter(|e| e.matches(func_id, pcu, true, state.top_tenv()))
                                    .and_then(|e| e.ret.map(|r| (e.units, r)));
                                if let Some((units, r)) = cached {
                                    crate::frame::note_site_hit(true);
                                    charge_steps(&mut state.steps, limits, units)?;
                                    Some(r)
                                } else {
                                    let (tenv, steps) = state.top_tenv_and_steps();
                                    let mut meter = ResolveMeter::new(func_id, pcu);
                                    let r = arg_ty(
                                        &resolve_arg(
                                            &this_fn.ret_ty,
                                            tenv,
                                            &resolver,
                                            &mut meter,
                                            steps,
                                            limits,
                                        )?,
                                        &resolver,
                                        func_id,
                                        pcu,
                                    )?;
                                    let env = state.top_tenv().cloned();
                                    state.remember_site(
                                        site_slot,
                                        crate::frame::GenericSite {
                                            func: func_id,
                                            pc: pcu,
                                            env,
                                            units: meter.used,
                                            callee_env: None,
                                            params: Rc::from(Vec::new()),
                                            ret: Some(r),
                                        },
                                    );
                                    Some(r)
                                }
                            } else {
                                None
                            };
                            // A generic function's return type was resolved (metered) above; a non-generic function's is
                            // its verified signature's, read without re-resolving it.
                            let ret_ty = match generic_ret {
                                Some(t) => Some(t),
                                None => Some(
                                    verified
                                        .closed_signature(FuncIdx(func_id))
                                        .ok_or_else(|| VmError::InstanceNotFound {
                                            func: func_id,
                                            pc: pcu,
                                        })?
                                        .1,
                                ),
                            };
                            if let Some(ret_ty) = ret_ty {
                                if result_ty != ret_ty && !verified.conforms(result_ty, ret_ty) {
                                    return Err(VmError::ReturnTypeMismatch {
                                        func: func_id,
                                        pc: pcu,
                                        expected: ret_ty,
                                        found: result_ty,
                                    });
                                }
                            }
                            // A frame never returns with registered cleanup entries (verified; checked defensively).
                            let base = state
                                .stack
                                .len()
                                .checked_sub(1)
                                .map_or(0, |i| state.cleanup_base_at(i));
                            if state.cleanups.len() > base {
                                return Err(VmError::CleanupStructure {
                                    func: func_id,
                                    pc: pcu,
                                    what: "return with registered cleanup entries",
                                });
                            }
                            // Format v9: the frame's open upvalues are closed before its registers are released (the
                            // returned register, if open, with a new reference: its value is still moved out below).
                            if state.has_open_upvals() {
                                state.close_top_upvals(src, limits)?;
                            }
                            // The frame is released in place (its references dropped; no move of the whole record), after
                            // its result, return destination and kind are taken out of it.
                            let (result, return_dst, kind) = state.finish_return(src);
                            if !matches!(kind, FrameKind::Ordinary) {
                                // A cleanup closure completed: its entry is no longer live.
                                state.live_entries = state.live_entries.saturating_sub(1);
                            }
                            if matches!(kind, FrameKind::CleanupUnwind) {
                                // A cleanup run while unwinding: its result goes to the report, not to a caller.
                                return Ok(Flow::UnwindReturned(result));
                            }
                            if state.stack.is_empty() {
                                // The entry frame returned → execution ends with its result.
                                return Ok(Flow::Done(result));
                            }
                            // Write the result into the caller's return destination (its pc was already advanced).
                            state.top_mut().write(return_dst, result);
                        }
                        // ---- Composite types (v4) ------------------------------------------------------------
                        Instr::NewRecord {
                            dst,
                            ty,
                            ref field_regs,
                        } => {
                            // v4: the value's runtime type tag is a `TypeInstanceId` of the frozen universe — named
                            // directly (`Instance`) or resolved by lookup under this activation's environment (`Open`).
                            let type_idx = construction_type(
                                module, &resolver, &mut state, ty, func_id, pcu, limits,
                            )?;
                            let mut f = top(&mut state);
                            let fields = f.dup_regs(field_regs, pcu)?;
                            f.alloc_into(
                                dst,
                                HObj::Comp {
                                    type_idx,
                                    variant: 0,
                                    fields,
                                },
                                limits,
                            )?;
                            f.pc += 1;
                        }
                        Instr::NewEnum {
                            dst,
                            ty,
                            variant,
                            ref arg_regs,
                        } => {
                            let type_idx = construction_type(
                                module, &resolver, &mut state, ty, func_id, pcu, limits,
                            )?;
                            let mut f = top(&mut state);
                            let fields = f.dup_regs(arg_regs, pcu)?;
                            f.alloc_into(
                                dst,
                                HObj::Comp {
                                    type_idx,
                                    variant: u32::from(variant),
                                    fields,
                                },
                                limits,
                            )?;
                            f.pc += 1;
                        }
                        Instr::GetTag { dst, src } => {
                            let mut f = top(&mut state);
                            let tag = {
                                let sv = f.read(src, pcu)?;
                                let (_, variant, _) =
                                    sv.as_composite(f.heap).ok_or(VmError::CompositeRuntime {
                                        func: func_id,
                                        pc: pcu,
                                        what: "GetTag on a non-composite",
                                    })?;
                                i64::from(variant)
                            };
                            f.write(dst, Value::Int(tag));
                            f.pc += 1;
                        }
                        Instr::GetPayload {
                            dst,
                            src,
                            variant,
                            slot,
                        } => {
                            let mut f = top(&mut state);
                            let tag = {
                                let sv = f.read(src, pcu)?;
                                sv.as_composite(f.heap).map(|(_, var, _)| var)
                            };
                            let Some(tag) = tag else {
                                return Err(VmError::CompositeRuntime {
                                    func: func_id,
                                    pc: pcu,
                                    what: "GetPayload on a non-composite",
                                });
                            };
                            // Runtime guard: the value must actually hold the named variant.
                            if tag != u32::from(variant) {
                                return Err(VmError::CompositeRuntime {
                                    func: func_id,
                                    pc: pcu,
                                    what: "GetPayload variant tag mismatch",
                                });
                            }
                            let v = match f.dup_field_of(src, slot as usize, pcu)? {
                                Ok(v) => v,
                                Err(_) => {
                                    return Err(VmError::CompositeRuntime {
                                        func: func_id,
                                        pc: pcu,
                                        what: "payload slot out of range",
                                    })
                                }
                            };
                            f.write(dst, v);
                            f.pc += 1;
                        }
                        Instr::MatchDispatch {
                            scrutinee,
                            ref arms,
                            default,
                        } => {
                            let mut f = top(&mut state);
                            let tag = {
                                let sv = f.read(scrutinee, pcu)?;
                                let (_, variant, _) =
                                    sv.as_composite(f.heap).ok_or(VmError::CompositeRuntime {
                                        func: func_id,
                                        pc: pcu,
                                        what: "match on a non-composite",
                                    })?;
                                variant
                            };
                            // First arm whose tag matches, else the default. Targets were range-checked by decode.
                            let target = arms
                                .iter()
                                .find(|(t, _)| u32::from(*t) == tag)
                                .map_or(default.0, |(_, off)| off.0);
                            f.pc = target as usize;
                        }
                        // ---- Functions (v5) ------------------------------------------------------------------
                        Instr::MakeFunc {
                            dst,
                            func,
                            ref targs,
                        } => {
                            // `1 + n_targs` steps (the base step is already charged), checked before any work.
                            charge_steps(&mut state.steps, limits, targs.len() as u64)?;
                            let callee = module
                                .functions
                                .get(func.0 as usize)
                                .expect("verified: make-func target in range");
                            if callee.kind != FunctionKind::Plain {
                                return Err(VmError::NotCallable {
                                    func: func_id,
                                    pc: pcu,
                                    found: ValTy::Unit,
                                });
                            }
                            let (sig, env) = if targs.is_empty() {
                                // A non-generic function's signature identity was resolved once by verification.
                                let sig =
                                    verified.sig_id(func).ok_or(VmError::InstanceNotFound {
                                        func: func_id,
                                        pc: pcu,
                                    })?;
                                (sig, None)
                            } else {
                                // One resolution site (L13, also charged to a finite step budget): the type arguments in
                                // the current environment — the value's identity carries them, and they may mention the
                                // enclosing function's type parameters. The signature identity `Sig(g, σ)` of the resulting
                                // executable instance was interned by verification and is only looked up here (hashing at
                                // most L1 arguments): no signature is rebuilt or resolved per execution, and an absent
                                // identity fails closed.
                                let mut meter = ResolveMeter::new(func_id, pcu);
                                let (caller_tenv, steps) = state.top_tenv_and_steps();
                                let mut env = Vec::with_capacity(targs.len());
                                for t in targs {
                                    env.push(resolve_arg(
                                        t,
                                        caller_tenv,
                                        &resolver,
                                        &mut meter,
                                        steps,
                                        limits,
                                    )?);
                                }
                                let sig = verified.instance_sig(func, &env).ok_or(
                                    VmError::InstanceNotFound {
                                        func: func_id,
                                        pc: pcu,
                                    },
                                )?;
                                (sig, Some(Rc::new(env)))
                            };
                            let tenv = state
                                .tenvs
                                .intern(env.as_ref())
                                .map_err(|e| VmError::from_heap(e, limits))?;
                            let mut f = top(&mut state);
                            f.write(
                                dst,
                                Value::Func(PlainFunc {
                                    func: func.0,
                                    #[cfg(test)]
                                    sig: test_hooks::forged_sig(sig),
                                    #[cfg(not(test))]
                                    sig,
                                    tenv,
                                }),
                            );
                            f.pc += 1;
                        }
                        Instr::CallIndirect { base, argc, callee } => {
                            // Normally run from `run_simple` (the same single implementation).
                            let proven = hot.verified.boundary_proven(func_id, pcu);
                            call_indirect::<METERED>(
                                &mut state, &hot, func_id, pc, base, argc, callee, proven, step_max,
                            )?;
                        }
                        Instr::LoadSelf { dst } => {
                            // The active callee: the value this activation was called through (for a closure body, the
                            // closure instance itself — no copy, no heap edge); for a direct call of a plain function `f`
                            // under `τ`, the plain function value (`f`, `τ`), typed by the signature identity verification
                            // interned for that executable instance and sharing the frame's environment (no copy). Never
                            // fabricates an identity.
                            let mut f = top(&mut state);
                            if let Some(me) = f.dup_callee()? {
                                f.write(dst, me);
                                f.pc += 1;
                                continue;
                            }
                            if module
                                .functions
                                .get(f.func.0 as usize)
                                .is_some_and(|c| c.kind != FunctionKind::Plain)
                            {
                                // A closure body always runs through its instance (verified); defense in depth.
                                return Err(VmError::InstanceNotFound {
                                    func: func_id,
                                    pc: pcu,
                                });
                            }
                            let sig = match f.tenv() {
                                None => verified.sig_id(f.func),
                                Some(env) => verified.instance_sig(f.func, env),
                            }
                            .ok_or(VmError::InstanceNotFound {
                                func: func_id,
                                pc: pcu,
                            })?;
                            let me = f.func.0;
                            let targs = f.tenv().cloned();
                            let tenv = state
                                .tenvs
                                .intern(targs.as_ref())
                                .map_err(|e| VmError::from_heap(e, limits))?;
                            let mut f = top(&mut state);
                            f.write(
                                dst,
                                Value::Func(PlainFunc {
                                    func: me,
                                    sig,
                                    tenv,
                                }),
                            );
                            f.pc += 1;
                        }
                        Instr::MakeClosure {
                            dst,
                            func,
                            ref targs,
                            ref caps,
                        } => {
                            let fv = build_closure(
                                verified, module, &resolver, &mut state, func, targs, caps,
                                func_id, pcu, limits,
                            )?;
                            let mut f = top(&mut state);
                            f.write(dst, fv);
                            f.pc += 1;
                        }
                        // ---- Cleanup and errors (v6) -------------------------------------------------------------
                        Instr::CleanupPushClosure {
                            func,
                            ref targs,
                            ref caps,
                        } => {
                            // `max_cleanup_entries` is checked before the closure instance is allocated. The instance is then built
                            // exactly as by `MakeClosure` (same charges, environment and signature identity) and stored in the
                            // frame's new cleanup entry — never in a register.
                            check_cleanup_capacity(&state, limits)?;
                            let fv = build_closure(
                                verified, module, &resolver, &mut state, func, targs, caps,
                                func_id, pcu, limits,
                            )?;
                            register_cleanup(&mut state, CleanupEntry::Closure(fv), limits)?;
                            top(&mut state).pc += 1;
                        }
                        Instr::CleanupPushDispose { handle, ty } => {
                            let h =
                                match top(&mut state).read(handle, pcu)? {
                                    Value::Handle(h) if h.ty == ty => *h,
                                    _ => return Err(VmError::CleanupStructure {
                                        func: func_id,
                                        pc: pcu,
                                        what:
                                            "disposal operand is not a handle of the entry's type",
                                    }),
                                };
                            let sig = host.handle_type(ty).ok_or(VmError::CleanupStructure {
                                func: func_id,
                                pc: pcu,
                                what: "disposal of an undeclared handle type",
                            })?;
                            register_cleanup(
                                &mut state,
                                CleanupEntry::Dispose {
                                    handle: h,
                                    disposer: sig.disposer,
                                    fallible: sig.fallible,
                                },
                                limits,
                            )?;
                            top(&mut state).pc += 1;
                        }
                        Instr::CleanupRun { dst, ctx } => {
                            // The frame's most recent entry is removed **before** it runs (it can never run again).
                            let base = state
                                .stack
                                .len()
                                .checked_sub(1)
                                .map_or(0, |i| state.cleanup_base_at(i));
                            if state.cleanups.len() <= base {
                                return Err(VmError::CleanupStructure {
                                    func: func_id,
                                    pc: pcu,
                                    what: "cleanup run with no registered entry",
                                });
                            }
                            let entry = state.cleanups.pop().expect("non-empty frame segment");
                            let ctx_err = match ctx {
                                None => None,
                                Some(r) => {
                                    let f = state.top();
                                    match f.read(r, pcu).map(|v| v.as_error(f.heap)) {
                                        Ok(Some(e)) => Some(e),
                                        Ok(None) => {
                                            entry.release(&mut state.heap);
                                            return Err(VmError::CleanupStructure {
                                                func: func_id,
                                                pc: pcu,
                                                what: "cleanup-run context is not an Error",
                                            });
                                        }
                                        Err(e) => {
                                            entry.release(&mut state.heap);
                                            return Err(e);
                                        }
                                    }
                                }
                            };
                            match entry {
                                CleanupEntry::Closure(fv) => {
                                    // A zero-argument call of the closure; the result goes to `dst` when it returns.
                                    top(&mut state).pc = pc + 1;
                                    invoke_cleanup_closure(
                                        module,
                                        &mut state,
                                        fv,
                                        FrameKind::CleanupNormal { ctx: ctx_err },
                                        dst,
                                        func_id,
                                        pcu,
                                        limits,
                                    )?;
                                }
                                CleanupEntry::Dispose {
                                    handle, disposer, ..
                                } => {
                                    let result = dispose_handle(
                                        host, verified, module, instances, &mut state, out, limits,
                                        handle, disposer, func_id, pcu,
                                    );
                                    // The entry completed (successfully or not); a failure propagates as the runtime error it is,
                                    // with the error in flight on this exit as its context.
                                    state.live_entries = state.live_entries.saturating_sub(1);
                                    let v = match result {
                                        Ok(v) => v,
                                        Err(e) => {
                                            state.panic_context = ctx_err;
                                            return Err(e);
                                        }
                                    };
                                    let mut f = top(&mut state);
                                    f.write(dst, v);
                                    f.pc += 1;
                                }
                            }
                        }
                        Instr::ErrAppend {
                            dst,
                            primary,
                            secondary,
                        } => {
                            let f = state.top();
                            let (pv, cv) = (f.read(primary, pcu)?, f.read(secondary, pcu)?);
                            let (Some(p), Some(c)) = (pv.as_error(f.heap), cv.as_error(f.heap))
                            else {
                                return Err(VmError::CleanupStructure {
                                    func: func_id,
                                    pc: pcu,
                                    what: "error aggregation operand is not an Error",
                                });
                            };
                            // `1 + s` steps (the secondaries copied), charged before the allocation.
                            charge_steps(&mut state.steps, limits, p.copy_cost())?;
                            let v = crate::resources::ErrorObj::append(
                                &p,
                                &c,
                                limits.max_error_secondaries,
                                limits.max_error_weight,
                            );
                            let mut f = top(&mut state);
                            f.alloc_into(dst, HObj::Error(Rc::new(v)), limits)?;
                            f.pc += 1;
                        }
                        Instr::GetCapture { dst, idx } => {
                            // A copy of the active closure's capture slot `idx` (range-checked by verification).
                            let mut f = top(&mut state);
                            let Some(v) = f.dup_capture(usize::from(idx))? else {
                                return Err(VmError::InstanceNotFound {
                                    func: func_id,
                                    pc: pcu,
                                });
                            };
                            f.write(dst, v);
                            f.pc += 1;
                        }
                        // Format v9 (one step each, the base step). The open upvalue of the frame's register `src`.
                        Instr::UpvalOpen { dst, src, .. } => {
                            let v = state.upval_open(src, pcu, limits)?;
                            top(&mut state).write(dst, v);
                            top(&mut state).pc += 1;
                        }
                        // The closure side of an open upvalue (one step each; the shared out-of-line helpers).
                        Instr::GetUpval { dst, idx } => {
                            let mut f = top(&mut state);
                            get_upval(&mut f, dst, idx, func_id, pcu)?;
                            f.pc += 1;
                        }
                        Instr::SetUpval { idx, src } => {
                            let mut f = top(&mut state);
                            set_upval(&mut f, idx, src, func_id, pcu)?;
                            f.pc += 1;
                        }
                        // Closes the frame's open upvalue of `reg` (if any): the end of that binding.
                        Instr::UpvalClose { reg } => {
                            state.upval_close(reg, limits)?;
                            top(&mut state).pc += 1;
                        }
                        // A new cell holding a copy of `src` (one step, the base step; a fresh identity-bearing object).
                        Instr::CellNew { dst, src, .. } => {
                            let mut f = top(&mut state);
                            let v = f.dup_reg(src, pcu)?;
                            f.alloc_into(dst, HObj::Cell(v), limits)?;
                            f.pc += 1;
                        }
                        // A copy of the cell's content.
                        Instr::CellGet { dst, cell } => {
                            let mut f = top(&mut state);
                            let v = match f.cell_get(cell, pcu)? {
                                Some(v) => v,
                                None => {
                                    let found = f.read(cell, pcu)?.vty(f.heap)?;
                                    return Err(VmError::TypeError {
                                        func: func_id,
                                        pc: pcu,
                                        expected: ValTy::Cell,
                                        found,
                                    });
                                }
                            };
                            f.write(dst, v);
                            f.pc += 1;
                        }
                        // Replaces the cell's content with a copy of `src`. The previous content is released after the write (its
                        // release is iterative, like every other).
                        Instr::CellSet { cell, src } => {
                            let mut f = top(&mut state);
                            let v = f.dup_reg(src, pcu)?;
                            match f.cell_set(cell, v, pcu)? {
                                Ok(old) => old.release(f.heap),
                                Err(v) => {
                                    v.release(f.heap);
                                    let found = f.read(cell, pcu)?.vty(f.heap)?;
                                    return Err(VmError::TypeError {
                                        func: func_id,
                                        pc: pcu,
                                        expected: ValTy::Cell,
                                        found,
                                    });
                                }
                            }
                            f.pc += 1;
                        }
                    }
                }
            })();
            // The unwinding advances only when it starts or continues (a panic) or when a cleanup it invoked returns; a
            // cleanup it invoked otherwise runs like any code.
            #[cfg(test)]
            if let Err(e) = &flow {
                test_hooks::note_raised(e, &state);
            }
            match flow {
                Ok(Flow::Done(v)) => {
                    if unwind.is_some() {
                        v.release(&mut state.heap);
                        // The entry frame cannot return while unwinding (it was popped first); defense in depth.
                        return Err(VmError::CleanupStructure {
                            func: entry.0,
                            pc: 0,
                            what: "the entry function returned while unwinding",
                        });
                    }
                    return Ok(v);
                }
                Ok(Flow::UnwindReturned(v)) => {
                    let Some(u) = unwind.as_mut() else {
                        v.release(&mut state.heap);
                        return Err(VmError::CleanupStructure {
                            func: entry.0,
                            pc: 0,
                            what: "an unwinding cleanup frame returned outside unwinding",
                        });
                    };
                    if let Some(e) = cleanup_error(&v, &state.heap) {
                        u.record(Secondary::CleanupError(e), limits);
                    }
                    v.release(&mut state.heap);
                    #[cfg(test)]
                    test_hooks::after_cleanup_return(&state);
                }
                Err(e) if e.class() == TerminationClass::ControlledPanic => match unwind.as_mut() {
                    None => {
                        // The cleanup on an exit path whose body (or disposer) panicked tells what error was in flight.
                        let context = state.panic_context.take().or_else(|| {
                            (0..state.stack.len())
                                .rev()
                                .find_map(|i| match state.kind_at(i) {
                                    FrameKind::CleanupNormal { ctx } => Some(ctx.clone()),
                                    _ => None,
                                })?
                        });
                        unwind = Some(Unwind::new(e, context));
                    }
                    Some(u) => {
                        // A panic inside a cleanup run while unwinding: recorded, and a nested level unwinds that cleanup's
                        // own frames (from its frame, inclusive) before the enclosing level continues.
                        state.panic_context = None;
                        u.record(Secondary::Panic(e), limits);
                        let Some(floor) = (0..state.stack.len())
                            .rposition(|i| matches!(state.kind_at(i), FrameKind::CleanupUnwind))
                        else {
                            let u = unwind.take().expect("unwinding");
                            return Err(u.finish(
                                Some(VmError::CleanupStructure {
                                    func: entry.0,
                                    pc: 0,
                                    what: "a panic while unwinding outside an unwinding cleanup",
                                }),
                                &mut state.heap,
                            ));
                        };
                        u.nest(floor);
                    }
                },
                Err(e) => {
                    // Resource-limit or integrity failure: the run ends now; no further cleanup runs.
                    return Err(match unwind.take() {
                        Some(u) => u.finish(Some(e), &mut state.heap),
                        None => e,
                    });
                }
            }
            if let Some(u) = unwind.as_mut() {
                match drive_unwind(
                    u, &mut state, host, verified, module, instances, out, limits,
                ) {
                    Ok(Drive::Invoked) => {}
                    Ok(Drive::Finished) => {
                        let u = unwind.take().expect("unwinding");
                        return Err(u.finish(None, &mut state.heap));
                    }
                    Err(e) => {
                        let u = unwind.take().expect("unwinding");
                        return Err(u.finish(Some(e), &mut state.heap));
                    }
                }
            }
        }
    })();
    // Publication: the result is exported to host values before the heap is torn down — a sharing-preserving copy of
    // the graph it reaches; then its reference is released.
    #[cfg(test)]
    let result = result.map(|v| test_hooks::inspect(v, &mut state));
    let result = result.and_then(|v| {
        let exported = crate::export::export(&v, &state.heap, &state.tenvs);
        v.release(&mut state.heap);
        exported
    });
    let pending = unwind.map(|u| u.into_pending()).unwrap_or_default();
    if state.teardown(consts, pending) {
        // A fault latched at any point, including teardown, ends the run as an integrity error (fail closed).
        return Err(VmError::HeapIntegrity);
    }
    result
}

/// The read-only context of the interpreter's hot loop.
struct Hot<'a> {
    verified: &'a Verified<'a>,
    module: &'a BytecodeModule,
    limits: &'a Limits,
    /// The run's compact instruction stream for the simple loop.
    compact: &'a crate::compact::CompactCode,
}

#[cfg(test)]
#[cfg(test)]
thread_local! {
    /// `GetUpval` operations run from the window.
    pub(crate) static WIN_UPVAL: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
thread_local! {
    /// In-window `GetUpval` operations served by the scalar open-upvalue path.
    pub(crate) static WIN_UPVAL_FAST: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
thread_local! {
    /// Test-only: how many times each superinstruction ran (0 `IntAddJ`, 1 `IntOpC`, 2 `IntAdd2`, 3 `IntAddR`), to
    /// prove a test exercises the fused path.
    pub(crate) static SUPERINSTRUCTION_HITS: std::cell::Cell<[u64; 4]> = const { std::cell::Cell::new([0; 4]) };
}
thread_local! {
    /// Test-only: how many calls and returns took the integrated paths, to prove a test exercises them.
    pub(crate) static INTEGRATED: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
    /// Test-only: how many integrated calls and returns were covered by positive verifier evidence.
    pub(crate) static PROVEN: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
thread_local! {
    /// Test-only: how many instructions ran inside a homogeneous region (every one, the first included), as
    /// `(LoadIntK, Move)`, to prove a test exercises the region path and not only the main dispatch.
    pub(crate) static REGION: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
    /// Metered move regions whose proven prefix was charged at once.
    pub(crate) static REGION_PROVEN: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Test seam: forces the per-element charging (the reference).
    pub(crate) static NO_REGION_PROVEN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test-only: how many stops at an extension operation ran that operation alone and how many continued in the
    /// stretch, as `(alone, stretch)`, to prove which continuation a test exercises.
    pub(crate) static EXT_STOPS: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
    /// Test-only: how many times the driver left the simple loop for the general dispatch.
    pub(crate) static GENERAL_ENTRIES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Test-only: how many simple-loop windows ran the checked instantiation (frames above `frame::WIN` registers).
    pub(crate) static WINDOW_BIG: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Test-only: the simple loop's code lookups as `(served by the code cache, read from the start table)`.
    pub(crate) static CODE_CACHE: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
    /// Test seam: every code lookup reads the start table (the reference behavior for differential tests).
    pub(crate) static NO_CODE_CACHE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test-only: indirect calls run by `call_indirect` as `(site marked proven at load time, marks that disagree
    /// with the verifier's evidence for the site, calls that took the borrowed lean entry)`.
    pub(crate) static INDIRECT_SITES: std::cell::Cell<(u64, u64, u64)> = const { std::cell::Cell::new((0, 0, 0)) };
}

/// Shadow mode for positive verifier evidence: the runtime comparisons that evidence allows to omit still run, and a
/// disagreement panics. On in debug builds (every test run) and with the `shadow-evidence` feature.
const SHADOW_EVIDENCE: bool = cfg!(any(debug_assertions, feature = "shadow-evidence"));

#[cfg(test)]
thread_local! {
    /// Test-only: turns shadow mode off so tests exercise the omission path itself (as release builds run it).
    pub(crate) static NO_SHADOW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether evidence-dependent elisions are re-checked (shadow mode), for other modules.
#[inline(always)]
pub(crate) fn shadow_evidence() -> bool {
    shadow()
}

/// Whether the omitted comparisons are re-run (shadow mode).
#[inline(always)]
fn shadow() -> bool {
    #[cfg(test)]
    if NO_SHADOW.with(std::cell::Cell::get) {
        return false;
    }
    SHADOW_EVIDENCE
}

/// What the shadow re-checks of the extension-tier self call and of the switch window need: the verified
/// module in shadow builds; a zero-sized value in release builds (they pass nothing).
#[cfg(any(debug_assertions, feature = "shadow-evidence"))]
type ShadowVer<'a> = &'a Verified<'a>;
/// See above (release builds).
#[cfg(not(any(debug_assertions, feature = "shadow-evidence")))]
type ShadowVer<'a> = std::marker::PhantomData<&'a ()>;

/// The shadow re-checks' input from the run's `Hot`.
#[inline(always)]
fn shadow_ver<'a>(hot: &Hot<'a>) -> ShadowVer<'a> {
    #[cfg(any(debug_assertions, feature = "shadow-evidence"))]
    {
        hot.verified
    }
    #[cfg(not(any(debug_assertions, feature = "shadow-evidence")))]
    {
        let _ = hot;
        std::marker::PhantomData
    }
}

/// The compact code of the last two functions the simple loop entered, by function index, owned by the run's driver.
/// A function's code depends only on its index for the whole run, so an entry never goes stale.
struct CodeCache<'m> {
    entries: [Option<(u32, &'m [CInstr])>; 2],
}

impl<'m> CodeCache<'m> {
    /// The compact code of function `func` (exactly `compact.of(func)`).
    #[inline(always)]
    fn code(&mut self, compact: &'m crate::compact::CompactCode, func: u32) -> &'m [CInstr] {
        #[cfg(test)]
        if NO_CODE_CACHE.with(std::cell::Cell::get) {
            CODE_CACHE.with(|c| c.set((c.get().0, c.get().1 + 1)));
            return compact.of(func);
        }
        #[cfg(test)]
        if matches!(self.entries, [Some((id, _)), _] | [_, Some((id, _))] if id == func) {
            CODE_CACHE.with(|c| c.set((c.get().0 + 1, c.get().1)));
        } else {
            CODE_CACHE.with(|c| c.set((c.get().0, c.get().1 + 1)));
        }
        match self.entries {
            [Some((id, c)), _] if id == func => c,
            [_, Some((id, c))] if id == func => c,
            [a, _] => {
                let c = compact.of(func);
                self.entries = [Some((func, c)), a];
                c
            }
        }
    }
}

/// The call or return that stopped the simple loop, handled after the frame view is released.
enum HotNext {
    /// Any other instruction not handled by the simple loop (its pc is on the frame).
    General,
    /// A direct call without type arguments (its pc is on the frame).
    Call,
    /// A return of an activation without a type environment (its pc is on the frame).
    Return,
    /// An indirect call (its pc is on the frame): always run by `call_indirect` inside the loop.
    CallIndirect,
    /// A load-time-resolved `NewRecord` (its pc is on the frame): run by `new_record_k` in the driver.
    NewRec,
    /// A load-time-proven direct call (its pc is on the frame).
    CallFast,
    /// A load-time-proven return (its pc is on the frame).
    ReturnFast,
    /// An extension-tier operation (its pc is on the frame): run by `ext::run` in the driver, out of the window.
    Ext,
}

/// The simple-instruction loop with its inlining boundary fixed in source (see [`run_simple_body`] for the semantics):
/// each instance is a single out-of-line function with its own register allocation. The
/// boundary is stated here so that unrelated source changes cannot move it through the compiler's size heuristics.
#[inline(always)]
fn run_simple<'m, const METERED: bool>(
    state: &mut ExecState,
    hot: &Hot<'m>,
    cache: &mut CodeCache<'m>,
    consts: &[Value],
    step_max: u64,
) -> Result<(u32, usize, &'m [Instr]), VmError> {
    if METERED {
        run_simple_metered(state, hot, cache, consts, step_max)
    } else {
        run_simple_ordinary(state, hot, cache, consts)
    }
}

/// The ordinary instance of [`run_simple`], kept out of line: its register allocation is its own, not shared with the
/// general dispatch it is called from.
#[inline(never)]
fn run_simple_ordinary<'m>(
    state: &mut ExecState,
    hot: &Hot<'m>,
    cache: &mut CodeCache<'m>,
    consts: &[Value],
) -> Result<(u32, usize, &'m [Instr]), VmError> {
    run_simple_body::<false>(state, hot, cache, consts, 0)
}

/// The metered instance of [`run_simple`], kept out of line.
#[inline(never)]
fn run_simple_metered<'m>(
    state: &mut ExecState,
    hot: &Hot<'m>,
    cache: &mut CodeCache<'m>,
    consts: &[Value],
    step_max: u64,
) -> Result<(u32, usize, &'m [Instr]), VmError> {
    run_simple_body::<true>(state, hot, cache, consts, step_max)
}

/// Runs the top frame's simple instructions (register arithmetic, comparisons, copies, constants, jumps) with the frame,
/// its code and its pc held locally, and — **integrated Call/Return (v7)** — the ordinary calls and returns
/// that need no general machinery: it stops (pc written back, nothing charged) at a direct `Call` with no type arguments
/// and at a `Return` of an activation without a type environment, and the caller hands them to the out-of-line
/// `integrated_call`/`integrated_return`, which decide eligibility (non-generic callee; ordinary non-generic frame with a
/// caller) and otherwise leave them to the general dispatch. Every other instruction (and every call or return that
/// does not qualify: generic, indirect, native, cleanup frames, the entry frame's return) returns to the general
/// dispatch with the frame's pc on it; the code of the (possibly new) top frame is returned.
///
/// The integrated paths perform the general path's checks, charges and effects in the same order (the type comparisons
/// of a boundary covered by positive verifier evidence are omitted; everything else runs) (one step for
/// the instruction, then the argument window; the arguments checked initialized, then their types against the verified
/// signature; the caller's pc advanced before the callee is admitted — or, for a return, the result checked initialized
/// and typed against the verified signature, then the cleanup structure), and write the frame's pc back before every
/// fallible step. The frame view (window slice and record) is released before the call or return changes the storage,
/// and re-acquired from the stack afterwards (indices, never a stale slice). The integrated call and return run inside
/// this loop: the general dispatch is entered only for an instruction it does not handle.
#[inline(always)]
fn run_simple_body<'m, const METERED: bool>(
    state: &mut ExecState,
    hot: &Hot<'m>,
    cache: &mut CodeCache<'m>,
    consts: &[Value],
    step_max: u64,
) -> Result<(u32, usize, &'m [Instr]), VmError> {
    let Hot {
        module,
        limits,
        compact,
        ..
    } = *hot;
    loop {
        // The top frame's view, code and pc are held locally (in `run_window`, inlined here) until the next frame change.
        // `run_window` performs the latch check at its exits (see its `leave!`).
        let (func_id, ccode, next, pc) = run_top_window::<METERED>(
            state,
            limits,
            step_max,
            |fid| cache.code(compact, fid),
            consts,
            |fid| &module.functions[fid as usize].code,
        )?;

        // The original code of the function, for the general dispatch (read only when leaving the loop).
        let code = |f: u32| -> &'m [Instr] { &module.functions[f as usize].code };
        // Integrated Call/Return: an ordinary call or return runs here and the loop continues with the
        // new top frame without leaving; one that does not qualify, and every other instruction, goes to the general
        // dispatch with the frame's pc on it.
        match next {
            HotNext::Call => {
                if !integrated_call::<METERED>(state, hot, func_id, ccode, step_max)? {
                    return Ok((func_id, pc, code(func_id)));
                }
            }
            HotNext::Return => {
                if !integrated_return::<METERED>(state, hot, func_id, ccode, step_max)? {
                    return Ok((func_id, pc, code(func_id)));
                }
            }
            HotNext::CallIndirect => {
                let CInstr::CallIndirect {
                    base,
                    argc,
                    callee,
                    proven,
                } = ccode[pc]
                else {
                    unreachable!("stopped at a CallIndirect")
                };
                // The instruction's own step, as the general dispatch charges it before every instruction.
                if METERED {
                    charge_finite(&mut state.steps, step_max, 1)?;
                }
                call_indirect::<METERED>(
                    state, hot, func_id, pc, base, argc, callee, proven, step_max,
                )?;
            }
            HotNext::CallFast => {
                let CInstr::CallFast {
                    func,
                    nregs,
                    base,
                    argc,
                    dst,
                    residues,
                } = ccode[pc]
                else {
                    unreachable!("stopped at a CallFast")
                };
                let (base, dst) = (Reg(u32::from(base)), Reg(u32::from(dst)));
                // Load-time proof: no runtime boundary work; shadow mode still checks.
                if METERED {
                    charge_finite(&mut state.steps, step_max, 1)?;
                    charge_finite(&mut state.steps, step_max, u64::from(argc))?;
                }
                if shadow() {
                    let proven =
                        check_call_args(state, hot.verified, func_id, pc as u32, func, base, argc)?;
                    assert!(proven, "a CallFast site without boundary evidence");
                }
                #[cfg(test)]
                {
                    PROVEN.with(|c| c.set((c.get().0 + 1, c.get().1)));
                    INTEGRATED.with(|c| c.set((c.get().0 + 1, c.get().1)));
                }
                state.stack.last_mut().expect("a running frame").pc += 1;
                state.fast_enter(func, nregs, dst, base, argc, residues, limits)?;
            }
            HotNext::ReturnFast => {
                let CInstr::ReturnFast { src, refs } = ccode[pc] else {
                    unreachable!("stopped at a ReturnFast")
                };
                if !state.fast_return_eligible() {
                    if !integrated_return::<METERED>(state, hot, func_id, ccode, step_max)? {
                        return Ok((func_id, pc, code(func_id)));
                    }
                    continue;
                }
                if METERED {
                    charge_finite(&mut state.steps, step_max, 1)?;
                }
                if shadow() {
                    let proven = check_return(state, hot.verified, func_id, pc as u32, src)?;
                    assert!(proven, "a ReturnFast site without boundary evidence");
                }
                #[cfg(test)]
                {
                    PROVEN.with(|c| c.set((c.get().0, c.get().1 + 1)));
                    INTEGRATED.with(|c| c.set((c.get().0, c.get().1 + 1)));
                }
                state.fast_return(src, refs);
            }
            HotNext::NewRec => {
                // The instruction's own step, as the general dispatch charges it before every instruction.
                if METERED {
                    charge_finite(&mut state.steps, step_max, 1)?;
                }
                let (mut f, _) = state.top_mut_and_steps();
                new_record_k(&mut f, &ccode[pc], pc as u32, limits)?;
                f.pc = pc + 1;
            }
            HotNext::General => return Ok((func_id, pc, code(func_id))),
            // A window that stopped at an extension operation continues out of line, on one frame view, until it
            // stops at anything else; this loop then re-enters the window at that instruction, which stops again at
            // once and is handled by its own arm. Calls and returns never enter that function, and this match has
            // one arm per stop, as before.
            HotNext::Ext => extension_entry::<METERED>(
                state,
                limits,
                step_max,
                ccode,
                consts,
                func_id,
                code(func_id),
                shadow_ver(hot),
            )?,
        }
    }
}

/// A fused `Option` match ([`crate::compact::CInstr::OptMatch`] at `pc`), from `run_window`'s `OptMatch` arm (which has
/// charged the `CallNativeT`'s own step): `m.get(k)` / `m.remove(k)` and the tag test that consumes its result, run with
/// exactly the steps, checks, errors and failing pcs of the original instructions, in their order, without building
/// the `Option` object.
/// - `pc` (`CallNativeT`): the argument window's steps, the window check, the integrity check point
///   before the native, then the native's lookup or removal, every check the native makes before it allocates its
///   result, and the admission of that result (`native::map_get_fused` / `map_remove_fused`); `b` is then left holding
///   `Unit` (it would hold the `Option`; it is proved dead);
/// - `pc + 1` (`Move s <- b`): its step; `s` holds `Unit` (proved dead);
/// - `pc + 2` (`GetTag`): the integrity check point of a general-dispatch instruction, its step, `t` = the tag;
/// - with `OPT_KCONST`, `pc + 3` (`LoadConst k`): its step, `k` = the constant; `o` = 1 below, otherwise 0;
/// - `pc + 3 + o` (`IntCmp Eq`): its step, the read of `k` (its own errors), `c` = the comparison;
/// - `pc + 4 + o` (`JumpIfFalse`): its step; a taken jump continues at its target (a backward target is an integrity
///   check point, as in the simple loop);
/// - `pc + 5 + o` (`GetPayload`, if fused): the integrity check point, its step, the variant guard (`tag` must be 1),
///   `v` = the payload.
///
/// The payload is an inline scalar (checked at load time), so its release is not observable. The frame's pc is the
/// failing instruction's on every error, as on the general path.
#[allow(clippy::too_many_lines, clippy::too_many_arguments)]
#[inline(always)]
fn opt_match_on<const METERED: bool>(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    ccode: &[CInstr],
    code: &[Instr],
    func_id: u32,
    pc: usize,
    step_max: u64,
) -> Result<(), VmError> {
    let CInstr::OptMatch {
        b,
        s,
        t,
        c,
        k,
        v,
        flags,
        m,
    } = ccode[pc]
    else {
        return Err(VmError::HeapIntegrity);
    };
    // The elided receiver copy would have released the window base's old content at the copy's pc;
    // release it here, first — before any charge, limit check, admission or allocation this entry performs — so that at
    // each of those points the heap and live state are the generic program's.
    if m != u16::MAX {
        f.write(Reg(u32::from(b)), Value::Unit);
    }
    let o = usize::from(flags & crate::compact::OPT_KCONST != 0);
    let (
        Some(&Instr::CallNativeT {
            ret: TypeRef::Instance(ri),
            ..
        }),
        Some(&Instr::JumpIfFalse { target, .. }),
    ) = (code.get(pc), code.get(pc + 4 + o))
    else {
        return Err(VmError::HeapIntegrity);
    };
    #[cfg(test)]
    test_hooks::OPT_MATCHES.with(|n| n.set(n.get() + 1));
    let p = pc as u32;
    let reg = |r: u16| Reg(u32::from(r));
    // `pc`: the argument window's steps (the instruction's own step was charged by the general dispatch).
    charge_steps(steps, limits, 2)?;
    f.check_window(reg(b), 2, p)?;
    if f.heap.fault() {
        return Err(VmError::HeapIntegrity);
    }
    let found = {
        // The map read in place from its own register when the window copy was elided at load.
        let (mv, kv, heap) = if m == u16::MAX {
            f.args2_and_heap(reg(b), 2, p)?
        } else {
            f.reg_pair_and_heap(reg(m), Reg(u32::from(b) + 1), p)?
        };
        let kv = kv.ok_or(VmError::HeapIntegrity)?;
        if flags & crate::compact::OPT_REMOVE != 0 {
            crate::native::map_remove_fused(heap, steps, limits, mv, kv)
        } else {
            let want = crate::native::OptPayload {
                want: crate::compact::opt_want(flags),
            };
            crate::native::map_get_fused(heap, steps, limits, mv, kv, want, ValTy::Composite(ri))
        }
    }
    .map_err(|e| native_fail_to_vm(e, func_id, p, limits))?;
    let tag = i64::from(found.is_some());
    // Every later failure releases the payload first (the `Option` holding it would be released by the frame).
    macro_rules! fail {
        ($f:expr, $at:expr, $e:expr) => {{
            $f.pc = $at;
            if let Some(x) = found {
                x.release($f.heap);
            }
            return Err($e);
        }};
    }
    macro_rules! step {
        ($f:expr, $at:expr) => {
            if METERED {
                if let Err(e) = charge_finite(steps, step_max, 1) {
                    fail!($f, $at, e);
                }
            }
        };
    }
    f.write(reg(b), Value::Unit);
    // `pc + 1`: `Move s <- b`.
    step!(f, pc + 1);
    f.write(reg(s), Value::Unit);
    // `pc + 2`: `GetTag t <- s` (general dispatch: the window exit's integrity check point first).
    if f.heap.fault() {
        fail!(f, pc + 2, VmError::HeapIntegrity);
    }
    step!(f, pc + 2);
    f.write_int(reg(t), tag);
    // With `OPT_KCONST`, `pc + 3`: `LoadConst k <- 0 | 1`.
    if o == 1 {
        step!(f, pc + 3);
        f.write_int(reg(k), i64::from(flags & crate::compact::OPT_KVAL != 0));
    }
    // `pc + 3 + o`: `IntCmp Eq c <- t, k`.
    let at = pc + 3 + o;
    step!(f, at);
    let kv = match f.read_int(reg(k), at as u32) {
        Ok(x) => x,
        Err(e) => fail!(f, at, e),
    };
    let taken = tag != kv;
    f.write_bool(reg(c), !taken);
    // `pc + 4 + o`: `JumpIfFalse c -> target`.
    let at = pc + 4 + o;
    step!(f, at);
    if taken {
        let to = target.0 as usize;
        if to <= at && f.heap.fault() {
            fail!(f, at, VmError::HeapIntegrity);
        }
        if flags & crate::compact::OPT_PAYLOAD_AT_TARGET != 0 {
            // Widening: `to` (`GetPayload v <- s`, variant 1, slot 0), after the window exit's integrity
            // check point, its step, the variant guard, `v` = the payload.
            if f.heap.fault() {
                fail!(f, to, VmError::HeapIntegrity);
            }
            step!(f, to);
            let Some(x) = found else {
                f.pc = to;
                return Err(VmError::CompositeRuntime {
                    func: func_id,
                    pc: to as u32,
                    what: "GetPayload variant tag mismatch",
                });
            };
            f.write(reg(v), x);
            f.pc = to + 1;
            return Ok(());
        }
        if let Some(x) = found {
            x.release(f.heap);
        }
        f.pc = to;
        return Ok(());
    }
    let at = pc + 5 + o;
    if flags & crate::compact::OPT_PAYLOAD == 0 {
        if let Some(x) = found {
            x.release(f.heap);
        }
        f.pc = at;
        return Ok(());
    }
    // `pc + 5 + o`: `GetPayload v <- s` (variant 1, slot 0), after the window exit's integrity check point.
    if f.heap.fault() {
        fail!(f, at, VmError::HeapIntegrity);
    }
    step!(f, at);
    let Some(x) = found else {
        f.pc = at;
        return Err(VmError::CompositeRuntime {
            func: func_id,
            pc: at as u32,
            what: "GetPayload variant tag mismatch",
        });
    };
    f.write(reg(v), x);
    f.pc = at + 1;
    Ok(())
}

/// The operands of a compiled map match (format 11): `dst` is meaningful only with
/// [`crate::compact::MM_DST`] in `flags`.
pub(crate) struct MapMatchOps {
    pub(crate) map: Reg,
    pub(crate) key: Reg,
    pub(crate) dst: Reg,
    pub(crate) flags: u8,
    pub(crate) none: u32,
}

/// A compiled map match (format 11, `Instr::MapMatch` at `pc`), after its own step (charged by the dispatch that
/// runs it, the simple loop or the general dispatch): `m.get(k)` / `m.remove(k)` and the variant test of its result,
/// with the map and the key read in place. In order:
/// - the key register: initialized, and a handle it holds must resolve (the native call's window check of its key
///   argument); then the integrity check point before the native;
/// - the map and the key read (an uninitialized register is the controlled fault);
/// - the catalog member's lookup or removal with every check, charge and error it makes before it allocates its
///   `Option` result, and the admission of that result, checked and returned without building the object
///   (`native::map_get_fused` / `map_remove_fused`, shared with the load-time fused match);
/// - present: the value (an inline scalar) is written to `dst` (or released when there is none) and execution falls
///   through; absent: execution continues at `none` (a backward target is an integrity check point, as in the simple
///   loop).
///
/// Returns the next pc. The frame's pc is this instruction's on every error (set by the caller before the call).
#[inline(never)]
pub(crate) fn map_match(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    func_id: u32,
    pc: usize,
    ops: &MapMatchOps,
) -> Result<usize, VmError> {
    map_match_inl(f, steps, limits, func_id, pc, ops)
}

/// The body of [`map_match`] with the removal member's body inlined (`native::map_remove_fused_inl`;
/// the get member stays out of line), inlined into the extension entry's `ext::map_match_step` (one out-of-line body
/// instead of three nested calls for a removal).
#[inline(always)]
pub(crate) fn map_match_inl(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    func_id: u32,
    pc: usize,
    ops: &MapMatchOps,
) -> Result<usize, VmError> {
    #[cfg(test)]
    test_hooks::MAP_MATCHES.with(|n| n.set(n.get() + 1));
    let p = pc as u32;
    f.check_window(ops.key, 1, p)?;
    if f.heap.fault() {
        return Err(VmError::HeapIntegrity);
    }
    let want = crate::compact::opt_want(ops.flags);
    let found = {
        let (mv, kv, heap) = f.reg_pair_and_heap(ops.map, ops.key, p)?;
        let kv = kv.ok_or(VmError::HeapIntegrity)?;
        if ops.flags & crate::compact::MM_REMOVE != 0 {
            crate::native::map_remove_fused_inl(heap, steps, limits, mv, kv)
        } else if let (&Value::Int(k), true) = (kv, get_scalar_on()) {
            // An `Int` key's get returns the found value by type, out of line
            // (`native::map_get_int_scalar`: the generic get's checks, charges, errors and admission in its order).
            crate::native::map_get_int_scalar(heap, steps, limits, mv, k, want)
                .map(|o| o.map(crate::native::Scalar::into_value))
        } else {
            // The get member stays out of line (`map_get_fused`; inlined here it raised the get's own
            // instructions by about 40 per operation when measured); the removal's body is inlined.
            crate::native::map_get_fused(
                heap,
                steps,
                limits,
                mv,
                kv,
                crate::native::OptPayload { want },
                want,
            )
        }
    }
    .map_err(|e| native_fail_to_vm(e, func_id, p, limits))?;
    match found {
        Some(x) => {
            if ops.flags & crate::compact::MM_DST != 0 {
                f.write(ops.dst, x);
            } else {
                x.release(f.heap);
            }
            Ok(pc + 1)
        }
        None => {
            let to = ops.none as usize;
            if to <= pc && f.heap.fault() {
                return Err(VmError::HeapIntegrity);
            }
            Ok(to)
        }
    }
}

/// Whether the compiled map match's `Int`-key get returns its value by type (always, outside test builds;
/// the flat-get seam that sends the get to the former lookup also keeps the former path).
#[inline(always)]
fn get_scalar_on() -> bool {
    #[cfg(test)]
    {
        !crate::native::GET_SCALAR_OFF.with(std::cell::Cell::get)
            && !crate::collections::table::GET_FLAT_OFF.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        true
    }
}

/// The general path's `NewRecord` with its type already resolved (`TypeRef::Instance`): the fields duplicated in
/// order (a fault releases the duplicates), the record allocated and stored in `dst` (the old value released).
#[inline(never)]
fn new_record_k(
    f: &mut crate::frame::FrameMut<'_>,
    ins: &CInstr,
    pcu: u32,
    limits: &Limits,
) -> Result<(), VmError> {
    let CInstr::NewRecK {
        dst,
        n,
        f: regs,
        ty,
    } = *ins
    else {
        unreachable!("dispatched at a NewRecK")
    };
    let regs = regs.map(|r| Reg(u32::from(r)));
    let fields = f.dup_regs(&regs[..usize::from(n)], pcu)?;
    f.alloc_into(
        Reg(u32::from(dst)),
        HObj::Comp {
            type_idx: ty,
            variant: 0,
            fields,
        },
        limits,
    )
}

/// `Move` of a value that is not an inline scalar (a reference): duplicates it and writes it, out of line and cold so the
/// scalar move path of the simple loop keeps its state in registers. Same effects and errors as inline.
#[cold]
#[inline(never)]
fn move_ref(
    f: &mut crate::frame::FrameMut<'_>,
    dst: Reg,
    src: Reg,
    pc: u32,
) -> Result<(), VmError> {
    let v = f.dup_reg(src, pc)?;
    f.write(dst, v);
    Ok(())
}

/// `LoadConst` of a constant that is not an inline scalar (a reference): duplicates it and writes it, out of line and
/// cold so the scalar constant path of the simple loop keeps its state in registers. Same effects and error as inline.
#[cold]
#[inline(never)]
fn load_const_ref(f: &mut crate::frame::FrameMut<'_>, dst: Reg, v: &Value) -> Result<(), VmError> {
    let v = v.dup(f.heap).map_err(|_| VmError::HeapIntegrity)?;
    f.write(dst, v);
    Ok(())
}

/// A run of consecutive `LoadIntK`-kind entries starting at `pc` (a homogeneous region marked at load time; see
/// `compact::mark_regions`): each is charged, written and advanced individually at its own pc, exactly as at the main
/// dispatch. Returns the pc of the first entry of another kind (or the code's end). On a charge failure, the failing
/// instruction's pc with the error.
#[cold]
#[inline(never)]
fn load_int_region<const METERED: bool, F: crate::frame::WinFrame>(
    f: &mut F,
    steps: &mut u64,
    limits: &Limits,
    code: &[CInstr],
    mut pc: usize,
) -> Result<usize, (usize, VmError)> {
    // Unrolled by 2, as in `move_scalar_region`: the same element step twice per iteration; each element is still
    // charged, written and advanced individually, and the region ends at the first entry that is not `LoadIntK`-like.
    macro_rules! element {
        () => {{
            let Some((dst, k)) = code.get(pc).and_then(crate::compact::load_int_like) else {
                return Ok(pc);
            };
            if METERED {
                if let Err(e) = charge_steps(steps, limits, 1) {
                    return Err((pc, e));
                }
            }
            #[cfg(test)]
            REGION.with(|r| r.set((r.get().0 + 1, r.get().1)));
            f.w_write_int(Reg(u32::from(dst)), i64::from(k));
            pc += 1;
        }};
    }
    loop {
        element!();
        element!();
    }
}

/// An inline scalar read by `move_scalar_region`: one variant per kind of the verifier's scalar-`Move` evidence
/// ([`pura_bytecode::InlineScalar`]; see [`region_handles`]).
enum Scalar {
    Int(i64),
    Float(f64),
    Bool(bool),
    Unit,
}

impl Scalar {
    /// The value as a region element, for exactly the kinds of the verifier's evidence; `None` for anything else.
    #[inline(always)]
    fn of_value(v: &Value) -> Option<Scalar> {
        match *v {
            Value::Int(x) => Some(Scalar::Int(x)),
            Value::Float(x) => Some(Scalar::Float(x)),
            Value::Bool(x) => Some(Scalar::Bool(x)),
            Value::Unit => Some(Scalar::Unit),
            _ => None,
        }
    }

    /// The evidence kind of this element (test builds: the round trip with [`region_handles`]).
    #[cfg(test)]
    fn kind(&self) -> pura_bytecode::InlineScalar {
        match self {
            Scalar::Int(_) => pura_bytecode::InlineScalar::Int,
            Scalar::Float(_) => pura_bytecode::InlineScalar::Float,
            Scalar::Bool(_) => pura_bytecode::InlineScalar::Bool,
            Scalar::Unit => pura_bytecode::InlineScalar::Unit,
        }
    }
}

/// Every kind of the verifier's scalar-`Move` evidence is a region element. Exhaustive over
/// [`pura_bytecode::InlineScalar`] with no wildcard: a kind added to the evidence set fails to compile here until
/// `Scalar::of_value` and `region_element_cold` handle it (a proven element they did not handle would be refused as a
/// contradiction in the precharged prefix). Returns an element of that kind (the tests' witness).
const fn region_handles(k: pura_bytecode::InlineScalar) -> Scalar {
    match k {
        pura_bytecode::InlineScalar::Int => Scalar::Int(0),
        pura_bytecode::InlineScalar::Float => Scalar::Float(0.0),
        pura_bytecode::InlineScalar::Bool => Scalar::Bool(false),
        pura_bytecode::InlineScalar::Unit => Scalar::Unit,
    }
}

const _: () = {
    let mut i = 0;
    while i < pura_bytecode::InlineScalar::ALL.len() {
        let _ = region_handles(pura_bytecode::InlineScalar::ALL[i]);
        i += 1;
    }
};

/// A run of consecutive `Move`s of an inline scalar starting at `pc` (a homogeneous region marked at load time; see
/// `compact::mark_regions`): each is charged, written and advanced individually at its own pc. The source is read
/// first, which has no effect: a `Move` whose source is a reference or fails to read ends the region before anything is
/// charged, and the main dispatch executes it, so the order of faults and effects is the dispatched one. Returns the pc
/// where the region ended (`pc` itself when its first `Move` is not an inline-scalar move); on a charge failure, the
/// failing instruction's pc with the error.
#[cold]
#[inline(never)]
fn move_scalar_region<const METERED: bool, F: crate::frame::WinFrame>(
    f: &mut F,
    steps: &mut u64,
    limits: &Limits,
    code: &[CInstr],
    mut pc: usize,
    proven: u16,
) -> Result<usize, (usize, VmError)> {
    // The verifier proved the first `proven` elements scalar `Move`s (load time), so they all execute as
    // inline-scalar moves: when the finite budget's room covers them, their `proven` steps are charged at once, before
    // any element moves, and the per-element charge is skipped for exactly those elements (a proven element that
    // nevertheless fails its read is an integrity violation). Otherwise, and past them, the per-element path runs
    // unchanged.
    let mut precharged = 0usize;
    if METERED && proven > 0 {
        if let StepPolicy::Finite(budget) = limits.steps {
            let max = budget.get();
            let k = u64::from(proven);
            #[cfg(test)]
            let allowed = !NO_REGION_PROVEN.with(std::cell::Cell::get);
            #[cfg(not(test))]
            let allowed = true;
            if allowed && *steps <= max && k <= max - *steps {
                #[cfg(test)]
                REGION_PROVEN.with(|c| c.set(c.get() + 1));
                *steps += k;
                precharged = usize::from(proven);
            }
        }
    }
    // The precharged prefix runs in its own loop without any charge test, then the per-element loop
    // continues. In both, the `Int` case is the inline fast path; `Float`/`Bool` and the end of the run go through
    // a cold out-of-line step (same reads, same writes, same order).
    let end = pc + precharged;
    while pc < end {
        match region_element::<F>(f, code, pc) {
            RegionStep::Moved => pc += 1,
            // A precharged element is verifier-proven scalar: anything else contradicts the evidence.
            RegionStep::Stop => return Err((pc, VmError::HeapIntegrity)),
        }
    }
    loop {
        let Some((dst, src)) = code.get(pc).and_then(crate::compact::move_like) else {
            return Ok(pc);
        };
        let int = match f.w_read(src, pc as u32) {
            Ok(&Value::Int(x)) => Some(x),
            _ => None,
        };
        if METERED {
            // The charge follows the read's classification, as before: only an inline-scalar move is charged.
            if int.is_some() || region_is_scalar(f, src, pc) {
                if let Err(e) = charge_steps(steps, limits, 1) {
                    return Err((pc, e));
                }
            } else {
                return Ok(pc);
            }
        }
        match int {
            Some(x) => {
                #[cfg(test)]
                REGION.with(|r| r.set((r.get().0, r.get().1 + 1)));
                f.w_write_int(dst, x);
                pc += 1;
            }
            None => match region_element::<F>(f, code, pc) {
                RegionStep::Moved => pc += 1,
                RegionStep::Stop => return Ok(pc),
            },
        }
    }
}

/// The outcome of one region element run by [`region_element`].
enum RegionStep {
    Moved,
    Stop,
}

/// Whether `src` holds an inline scalar (a kind of the verifier's evidence, see [`Scalar::of_value`]).
#[inline(always)]
fn region_is_scalar<F: crate::frame::WinFrame>(f: &F, src: Reg, pc: usize) -> bool {
    f.w_read(src, pc as u32)
        .is_ok_and(|v| Scalar::of_value(v).is_some())
}

/// One region element (any inline scalar), out of line for `Float`/`Bool`/`Unit`; `Stop` when the entry is not
/// `Move`-like or its source is not an inline scalar (nothing is written then).
#[inline(never)]
#[cold]
fn region_element_cold<F: crate::frame::WinFrame>(
    f: &mut F,
    dst: Reg,
    src: Reg,
    pc: usize,
) -> RegionStep {
    let Some(v) = f.w_read(src, pc as u32).ok().and_then(Scalar::of_value) else {
        return RegionStep::Stop;
    };
    #[cfg(test)]
    REGION.with(|r| r.set((r.get().0, r.get().1 + 1)));
    match v {
        Scalar::Int(x) => f.w_write_int(dst, x),
        Scalar::Float(x) => f.w_write_float(dst, x),
        Scalar::Bool(x) => f.w_write_bool(dst, x),
        // The dispatch's `Move` of a `Unit` (`move_ref`): the duplicate of `Unit` is `Unit`, written through the
        // checked view (which releases the destination's previous value exactly as there).
        Scalar::Unit => f.plain().write(dst, Value::Unit),
    }
    RegionStep::Moved
}

/// One region element with the `Int` case inline.
#[inline(always)]
fn region_element<F: crate::frame::WinFrame>(f: &mut F, code: &[CInstr], pc: usize) -> RegionStep {
    let Some((dst, src)) = code.get(pc).and_then(crate::compact::move_like) else {
        return RegionStep::Stop;
    };
    if let Ok(&Value::Int(x)) = f.w_read(src, pc as u32) {
        #[cfg(test)]
        REGION.with(|r| r.set((r.get().0, r.get().1 + 1)));
        f.w_write_int(dst, x);
        return RegionStep::Moved;
    }
    region_element_cold(f, dst, src, pc)
}

/// One stop of the simple loop at an extension operation. An operation marked as part of a contained loop (see
/// `compact::mark_contained_loops`) continues in [`extension_stretch`], which such a loop never leaves; any other
/// operation runs here alone, on the top frame's view, and the driver re-enters the simple loop after it. Both
/// continuations run the same operation through the same step function.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn extension_entry<const METERED: bool>(
    state: &mut ExecState,
    limits: &Limits,
    step_max: u64,
    ccode: &[CInstr],
    consts: &[Value],
    func_id: u32,
    code: &[Instr],
    sv: ShadowVer<'_>,
) -> Result<(), VmError> {
    let (mut f, steps) = state.top_mut_and_steps();
    let pc = f.pc;
    let entry = &ccode[pc];
    // A self call is run here (it needs the frame stack), not by the operation table.
    if let Some(call) = self_call_fields(entry) {
        return self_call_entry::<METERED>(
            state, limits, step_max, ccode, consts, func_id, code, call, sv,
        );
    }
    if matches!(entry, CInstr::Ext { label, .. } if label.in_contained_loop()) {
        #[cfg(test)]
        EXT_STOPS.with(|c| c.set((c.get().0, c.get().1 + 1)));
        return extension_stretch::<METERED>(state, limits, step_max, ccode, consts, func_id, code);
    }
    #[cfg(test)]
    EXT_STOPS.with(|c| c.set((c.get().0 + 1, c.get().1)));
    crate::ext::step::<METERED>(&mut f, steps, limits, entry, func_id, pc as u32)
}

/// The operands of a self call lowered as an extension entry (`compact::lower_fast`): the callee's frame size,
/// the argument base, the argument count, the return destination and the residue flag.
#[inline(always)]
fn self_call_fields(e: &CInstr) -> Option<(u32, u16, u16, u16, bool, u16)> {
    match *e {
        CInstr::Ext {
            label,
            op,
            x,
            a,
            b,
            c,
        } if op == crate::ext::SLOT_SELF_CALL && label.is_self_call() => Some((
            a.0,
            (b.0 & 0xffff) as u16,
            (b.0 >> 16) as u16,
            c.0 as u16,
            x != 0,
            // The function's block bound M (`compact::set_self_call_budget`).
            (c.0 >> 16) as u16,
        )),
        _ => None,
    }
}

/// Test-only: whether [`self_call_fields`] takes `e` as a self call (slot dispatch tests).
#[cfg(test)]
pub(crate) fn is_self_call_entry_for_test(e: &CInstr) -> bool {
    self_call_fields(e).is_some()
}

/// A self call, from [`extension_entry`]: exactly the driver's `CallFast` arm (the instruction's step, then
/// the argument window's, the caller's pc advanced, then `fast_enter`'s checks and effects in its order), then the
/// callee runs in [`run_switch_window`]. Shadow builds re-check the arguments where the driver's arm does.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn self_call_entry<const METERED: bool>(
    state: &mut ExecState,
    limits: &Limits,
    step_max: u64,
    ccode: &[CInstr],
    consts: &[Value],
    func_id: u32,
    code: &[Instr],
    (nregs, base, argc, dst, residues, m): (u32, u16, u16, u16, bool, u16),
    sv: ShadowVer<'_>,
) -> Result<(), VmError> {
    let (base, dst) = (Reg(u32::from(base)), Reg(u32::from(dst)));
    if METERED {
        charge_finite(&mut state.steps, step_max, 1)?;
        charge_finite(&mut state.steps, step_max, u64::from(argc))?;
    }
    #[cfg(any(debug_assertions, feature = "shadow-evidence"))]
    if shadow() {
        let pc = state.stack.last().expect("a running frame").pc as u32;
        let proven = check_call_args(state, sv, func_id, pc, FuncIdx(func_id), base, argc)?;
        assert!(proven, "a self call site without boundary evidence");
    }
    #[cfg(test)]
    {
        PROVEN.with(|c| c.set((c.get().0 + 1, c.get().1)));
        INTEGRATED.with(|c| c.set((c.get().0 + 1, c.get().1)));
        SELF_CALL_ENTRIES.with(|c| c.set(c.get() + 1));
    }
    state.stack.last_mut().expect("a running frame").pc += 1;
    state.fast_enter(FuncIdx(func_id), nregs, dst, base, argc, residues, limits)?;
    run_switch_window::<METERED>(state, limits, step_max, ccode, consts, code, sv, m)
}

/// From an extension operation onward: the operation, then the window again on the same frame view, repeated until
/// the window stops at something that is not an extension operation (returned with the frame's pc). An extension
/// operation is a leaf of the frame: it runs on the frame's view and has no access to the frame stack.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn extension_stretch<const METERED: bool>(
    state: &mut ExecState,
    limits: &Limits,
    step_max: u64,
    ccode: &[CInstr],
    consts: &[Value],
    func_id: u32,
    code: &[Instr],
) -> Result<(), VmError> {
    // One view for the whole stretch (the frame does not change inside a contained loop).
    match state.top_view_and_steps() {
        (crate::frame::TopView::Hot(mut f), steps) => stretch_on::<METERED, _>(
            &mut f, steps, limits, step_max, ccode, consts, func_id, code,
        ),
        (crate::frame::TopView::Big(mut f), steps) => stretch_big::<METERED>(
            &mut f, steps, limits, step_max, ccode, consts, func_id, code,
        ),
    }
}

/// [`stretch_on`] for frames above `frame::WIN` registers (out of line, as [`run_window_big`]).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn stretch_big<const METERED: bool>(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    step_max: u64,
    ccode: &[CInstr],
    consts: &[Value],
    func_id: u32,
    code: &[Instr],
) -> Result<(), VmError> {
    stretch_on::<METERED, _>(f, steps, limits, step_max, ccode, consts, func_id, code)
}

/// The body of [`extension_stretch`] on one frame view.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn stretch_on<const METERED: bool, F: crate::frame::WinFrame>(
    f: &mut F,
    steps: &mut u64,
    limits: &Limits,
    step_max: u64,
    ccode: &[CInstr],
    consts: &[Value],
    func_id: u32,
    code: &[Instr],
) -> Result<(), VmError> {
    loop {
        let pc = f.pc;
        // A self call ends the stretch (the driver re-enters the window, which hands it to `extension_entry`).
        if self_call_fields(&ccode[pc]).is_some() {
            return Ok(());
        }
        crate::ext::step_m::<METERED>(
            &mut f.plain(),
            steps,
            limits,
            step_max,
            &ccode[pc],
            func_id,
            pc as u32,
        )?;
        // `run_window` performs the latch check at its exits (see its `leave!`).
        // The stretch's own instance of the loop (`INWIN`), which runs extension operations itself.
        let next = run_window::<METERED, F, true>(f, steps, limits, step_max, ccode, consts, code)?;
        if !matches!(next, HotNext::Ext) {
            return Ok(());
        }
    }
}

#[cfg(test)]
thread_local! {
    /// Extension operations run from the extension stretch's window (path probe).
    pub(crate) static EXT_IN_WINDOW: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// With it set, the stretch's window leaves at every extension operation as before (control seam).
    pub(crate) static EXT_IN_WINDOW_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether the extension stretch's window runs extension operations itself (always, outside test builds).
#[inline(always)]
fn ext_in_window_on() -> bool {
    #[cfg(test)]
    {
        !EXT_IN_WINDOW_OFF.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        true
    }
}

#[cfg(test)]
thread_local! {
    /// Fused `Option` matches dispatched by `run_window`'s `OptMatch` arm (path probe).
    pub(crate) static WINDOW_OPT_MATCHES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Test seam: the simple loop on a given checked view (the unit tests of the loop's stops, charges and faults; the
/// typed view runs the same generic body and is exercised by every program run through [`run_top_window`]).
#[cfg(test)]
fn run_window_any<const METERED: bool>(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    step_max: u64,
    ccode: &[CInstr],
    consts: &[Value],
) -> Result<HotNext, VmError> {
    run_window::<METERED, _, false>(f, steps, limits, step_max, ccode, consts, &[])
}

/// The simple loop for the top frame of `state` (see [`ExecState::top_view_and_steps`]): the typed view for a frame
/// of at most `frame::WIN` registers, the checked view (counted in tests) for a larger one. Returns the frame's
/// function, the stop and the frame's pc; `code_of` maps the function to its compact code.
#[inline(always)]
fn run_top_window<'c, const METERED: bool>(
    state: &mut ExecState,
    limits: &Limits,
    step_max: u64,
    mut code_of: impl FnMut(u32) -> &'c [CInstr],
    consts: &[Value],
    orig_of: impl Fn(u32) -> &'c [Instr],
) -> Result<(u32, &'c [CInstr], HotNext, usize), VmError> {
    let (view, steps) = state.top_view_and_steps();
    match view {
        crate::frame::TopView::Hot(mut f) => {
            let func_id = f.func.0;
            let ccode = code_of(func_id);
            let next = run_window::<METERED, _, false>(
                &mut f,
                steps,
                limits,
                step_max,
                ccode,
                consts,
                orig_of(func_id),
            )?;
            Ok((func_id, ccode, next, f.pc))
        }
        crate::frame::TopView::Big(mut f) => {
            let func_id = f.func.0;
            let ccode = code_of(func_id);
            let next = run_window_big::<METERED>(
                &mut f,
                steps,
                limits,
                step_max,
                ccode,
                consts,
                orig_of(func_id),
            )?;
            Ok((func_id, ccode, next, f.pc))
        }
    }
}

/// The switch window of a function that calls itself, as its own function
/// with its own register allocation, entered from [`self_call_entry`] right after a self call is committed (never per
/// call). Every in-loop switch keeps the function. At its first exit it leaves the top frame at that instruction with
/// nothing done (its pc stored, after the window's integrity check point), and the driver's loop re-enters the simple
/// loop's window there, which stops again at once and hands the instruction to its own arm.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn run_switch_window<const METERED: bool>(
    state: &mut ExecState,
    limits: &Limits,
    step_max: u64,
    ccode: &[CInstr],
    consts: &[Value],
    orig: &[Instr],
    sv: ShadowVer<'_>,
    m: u16,
) -> Result<(), VmError> {
    // A frame above `WIN` registers (a self-recursive function with that many registers) is not run here:
    // nothing is done, and the driver re-enters its own window (the checked instance) at the callee's pc 0. Before this,
    // the typed-view let-else below failed such a run with `HeapIntegrity`.
    if state.top_size() > crate::frame::WIN {
        #[cfg(test)]
        BIG_FRAME_SKIPS.with(|c| c.set(c.get() + 1));
        return Ok(());
    }
    // The coverage limit of the metered window's blocks: a block starts only with `steps <= lim`, so its at
    // most M steps fit in the budget. No bound (`PRE_NONE`) or a budget below M: nothing is done here (the driver runs).
    let lim = if METERED {
        match step_max.checked_sub(u64::from(m)) {
            Some(l) if m != crate::compact::PRE_NONE => l,
            _ => return Ok(()),
        }
    } else {
        0
    };
    #[cfg(test)]
    SWITCH_WINDOW_ENTRIES.with(|c| c.set(c.get() + 1));
    #[cfg(debug_assertions)]
    let entry_func = state.top_func_pc().0;
    // The switch state, built once for the whole window (eager, out of line here).
    let (_next, _pc) = {
        let (mut sw, steps) = state.hot_switch(limits);
        if METERED {
            // The metered window's counter is this local (a value inside the inlined window, not a pointer
            // into the run state), written back once here, whatever the result: nothing reads the run state's counter
            // meanwhile. The plain instance passes the run state's counter as before.
            let mut cnt = *steps;
            let r = {
                // The run state's counter is out of reach while the window runs (see `CounterHeld`).
                #[allow(unused_variables)]
                let steps = CounterHeld;
                run_window_l::<METERED>(
                    &mut sw, &mut cnt, limits, step_max, ccode, consts, orig, sv, lim,
                )
            };
            *steps = cnt;
            r?
        } else {
            run_window_l::<METERED>(
                &mut sw, steps, limits, step_max, ccode, consts, orig, sv, lim,
            )?
        }
    };
    #[cfg(debug_assertions)]
    debug_assert_eq!(
        state.top_func_pc(),
        (entry_func, _pc),
        "same-function switches keep the top frame's function; the window stored its pc"
    );
    Ok(())
}

/// What the name `steps` denotes inside the metered switch window's block in [`run_switch_window`]: nothing
/// (a zero-sized marker with no API). The window counts in a local; the run state's counter is unreachable there by
/// name (a type error), through the run state (mutably borrowed by the switch state and the counter reference), or
/// through the switch state (it has no counter field). The local is written back once, at the block's single exit.
struct CounterHeld;

/// The checked instance of the simple loop, for frames above `frame::WIN` registers: out of line, so the driver keeps a
/// single inlined copy of the loop (the typed one) and its register allocation.
#[inline(never)]
fn run_window_big<const METERED: bool>(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    step_max: u64,
    ccode: &[CInstr],
    consts: &[Value],
    orig: &[Instr],
) -> Result<HotNext, VmError> {
    #[cfg(test)]
    WINDOW_BIG.with(|c| c.set(c.get() + 1));
    run_window::<METERED, _, false>(f, steps, limits, step_max, ccode, consts, orig)
}

/// The simple instructions of one frame (see [`run_simple`]): runs until the first instruction it does not handle.
#[inline(always)]
#[allow(clippy::too_many_lines)]
fn run_window<const METERED: bool, F: crate::frame::WinFrame, const INWIN: bool>(
    f: &mut F,
    steps: &mut u64,
    limits: &Limits,
    step_max: u64,
    code: &[CInstr],
    consts: &[Value],
    orig: &[Instr],
) -> Result<HotNext, VmError> {
    // No loop-carried function id; the (cold) error and fallback paths read it from the frame record.
    let mut pc = f.pc;
    // Stores the pc into the frame before an error leaves (the failing instruction's pc, as before).
    macro_rules! ok {
        ($e:expr) => {
            match $e {
                Ok(v) => v,
                Err(e) => {
                    f.pc = pc;
                    return Err(e);
                }
            }
        };
    }
    macro_rules! charge {
        () => {
            if METERED {
                ok!(charge_finite(steps, step_max, 1));
            }
        };
    }
    // Leaves the window at `pc` toward `next`. Integrity check point: every instruction that leaves the simple loop —
    // calls, returns, natives (output), cleanup, allocation — starts after a latch check, so no effect follows a
    // latched fault. The check precedes the exit's discriminant, so the discriminant is not live across it.
    macro_rules! leave {
        ($next:expr) => {{
            f.pc = pc;
            if f.w_fault() {
                return Err(VmError::HeapIntegrity);
            }
            return Ok($next);
        }};
    }
    // One `Move` at the dispatch: charge, read (its fault), then the inline-scalar write or the reference move.
    macro_rules! move_one {
        ($dst:expr, $src:expr, $pcu:expr) => {{
            let (dst, src, pcu) = ($dst, $src, $pcu);
            charge!();
            match *ok!(f.w_read(src, pcu)) {
                Value::Int(x) => f.w_write_int(dst, x),
                Value::Float(x) => f.w_write_float(dst, x),
                Value::Bool(x) => f.w_write_bool(dst, x),
                _ => ok!(move_ref(&mut f.plain(), dst, src, pcu)),
            }
            pc += 1;
        }};
    }
    // Dispatch shape: each continuing arm fetches the next instruction itself (`ins = &code[pc]`, bounds-checked) at
    // its end, so no shared "check + fetch" block precedes the dispatch and the loop head is the table jump alone.
    // `ins` is a reference, so each arm loads only its own operand fields (copying the whole entry at the fetch
    // executed more instructions when measured on the development host). The fetch comes after all of the arm's
    // effects, so the semantics are those of a single fetch at the loop head. An arm that leaves the loop fetches
    // nothing and stores the pc first: toward the driver through `leave!`, with an error through `ok!`, or at a
    // backward jump's integrity check point.
    let mut ins: &CInstr = &code[pc];
    loop {
        let pcu = pc as u32;
        match *ins {
            CInstr::LoadIntK { dst, k } => {
                charge!();
                f.w_write_int(Reg(u32::from(dst)), i64::from(k));
                pc += 1;
                ins = &code[pc];
            }
            // A homogeneous region marked at load time (see `compact::mark_regions`): the run, this entry included,
            // executes in `load_int_region`, out of line (and cold: entered once per run) so that neither its loop
            // nor its call changes this loop's register allocation. Each instruction there is charged, written and
            // advanced individually at its own pc, exactly as at this dispatch; the region ends at the first entry of
            // another kind, which this dispatch then executes.
            CInstr::LoadIntKR { .. } => {
                match load_int_region::<METERED, F>(f, steps, limits, code, pc) {
                    Ok(end) => pc = end,
                    Err((at, e)) => {
                        pc = at;
                        ok!(Err(e));
                    }
                }
                ins = &code[pc];
            }
            // `LoadConst` of the `Unit` constant (load-time specialization; see `compact::fuse_in`).
            CInstr::LoadUnit { dst } => {
                charge!();
                f.w_write_unit(dst);
                pc += 1;
                ins = &code[pc];
            }
            // `LoadConst s <- Unit; Move d <- s`, each at its own pc and step.
            CInstr::LoadUnitMove { s, d } => {
                charge!();
                f.w_write_unit(Reg(u32::from(s)));
                pc += 1;
                charge!();
                f.w_write_unit(Reg(u32::from(d)));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::LoadConst { dst, k } => {
                charge!();
                match consts[k.0 as usize] {
                    Value::Int(x) => f.w_write_int(dst, x),
                    Value::Float(x) => f.w_write_float(dst, x),
                    Value::Bool(x) => f.w_write_bool(dst, x),
                    ref v => ok!(load_const_ref(&mut f.plain(), dst, v)),
                }
                pc += 1;
                ins = &code[pc];
            }
            CInstr::Move { dst, src } => {
                move_one!(dst, src, pcu);
                ins = &code[pc];
            }
            // A homogeneous region marked at load time (see `compact::mark_regions`): the run, this entry included,
            // executes in `move_scalar_region` (out of line, as for `LoadIntK`). When this entry's own `Move` is not an
            // inline-scalar move (a reference, or a read fault), the region does nothing and the `Move` executes here,
            // exactly as an unmarked one.
            CInstr::MoveR { dst, src, proven } => {
                match move_scalar_region::<METERED, F>(f, steps, limits, code, pc, proven) {
                    Ok(end) if end != pc => pc = end,
                    Ok(_) => move_one!(dst, src, pcu),
                    Err((at, e)) => {
                        pc = at;
                        ok!(Err(e));
                    }
                }
                ins = &code[pc];
            }
            // Superinstructions fused at load time. Each part charges, reads, errs and
            // writes exactly as the original instruction at its own pc (the local pc advances between the parts).
            CInstr::IntOpK {
                op,
                dst,
                a,
                kreg,
                k,
            } => {
                charge!();
                f.w_write_int(Reg(u32::from(kreg)), i64::from(k));
                pc += 1;
                let pcu = pc as u32;
                charge!();
                let (av, c, dst) = (
                    ok!(f.w_read_int(Reg(u32::from(a)), pcu)),
                    i64::from(k),
                    Reg(u32::from(dst)),
                );
                match op {
                    0 => {
                        let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Add, av, c)
                            .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                        f.w_write_int(dst, r);
                    }
                    1 => {
                        let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Sub, av, c)
                            .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                        f.w_write_int(dst, r);
                    }
                    2 => f.w_write_bool(dst, ops::int_cmp(pura_bytecode::CmpOp::Lt, av, c)),
                    _ => f.w_write_bool(dst, ops::int_cmp(pura_bytecode::CmpOp::Le, av, c)),
                }
                pc += 1;
                ins = &code[pc];
            }
            CInstr::IntCmpKJf {
                le,
                dst,
                a,
                kreg,
                k,
                target,
            } => {
                charge!();
                f.w_write_int(Reg(u32::from(kreg)), i64::from(k));
                pc += 1;
                let pcu = pc as u32;
                charge!();
                let av = ok!(f.w_read_int(Reg(u32::from(a)), pcu));
                let op = if le {
                    pura_bytecode::CmpOp::Le
                } else {
                    pura_bytecode::CmpOp::Lt
                };
                let c = ops::int_cmp(op, av, i64::from(k));
                f.w_write_bool(Reg(u32::from(dst)), c);
                pc += 1;
                let pcu = pc as u32;
                charge!();
                if c {
                    pc += 1;
                } else {
                    pc = target as usize;
                    // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                    // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                    if target <= pcu && f.w_fault() {
                        f.pc = pcu as usize;
                        return Err(VmError::HeapIntegrity);
                    }
                }
                ins = &code[pc];
            }
            CInstr::IntCmpJf {
                le,
                dst,
                a,
                b,
                target,
            } => {
                charge!();
                let (av, bv) = (
                    ok!(f.w_read_int(Reg(u32::from(a)), pcu)),
                    ok!(f.w_read_int(Reg(u32::from(b)), pcu)),
                );
                let op = if le {
                    pura_bytecode::CmpOp::Le
                } else {
                    pura_bytecode::CmpOp::Lt
                };
                let c = ops::int_cmp(op, av, bv);
                f.w_write_bool(Reg(u32::from(dst)), c);
                pc += 1;
                let pcu = pc as u32;
                charge!();
                if c {
                    pc += 1;
                } else {
                    pc = target as usize;
                    // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                    // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                    if target <= pcu && f.w_fault() {
                        f.pc = pcu as usize;
                        return Err(VmError::HeapIntegrity);
                    }
                }
                ins = &code[pc];
            }
            // Loop latch: `IntAdd` (charge, reads, overflow error at its pc, write), then the `Jump` part (charge at
            // `pc + 1`, backward-jump integrity check point at its pc), as the two arms run them.
            CInstr::IntAddJ { dst, a, b, target } => {
                charge!();
                #[cfg(test)]
                SUPERINSTRUCTION_HITS.with(|c| {
                    let mut h = c.get();
                    h[0] += 1;
                    c.set(h);
                });
                let (av, bv) = (
                    ok!(f.w_read_int(Reg(u32::from(a)), pcu)),
                    ok!(f.w_read_int(Reg(u32::from(b)), pcu)),
                );
                let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Add, av, bv)
                    .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                f.w_write_int(Reg(u32::from(dst)), r);
                pc += 1;
                // Both instances take the jump here. The `Jump` part's own charge comes first, at `pc + 1`
                // (metered only; a refusal stores that pc, as the `Jump` arm's), then its backward-jump integrity check
                // point at that pc.
                charge!();
                let jpc = pc;
                pc = target as usize;
                if pc <= jpc && f.w_fault() {
                    f.pc = jpc;
                    return Err(VmError::HeapIntegrity);
                }
                ins = &code[pc];
            }
            CInstr::IntCmpGeKJf {
                ge,
                dst,
                a,
                kreg,
                k,
                target,
            } => {
                charge!();
                f.w_write_int(Reg(u32::from(kreg)), i64::from(k));
                pc += 1;
                let pcu = pc as u32;
                charge!();
                let av = ok!(f.w_read_int(Reg(u32::from(a)), pcu));
                let op = if ge {
                    pura_bytecode::CmpOp::Ge
                } else {
                    pura_bytecode::CmpOp::Gt
                };
                let c = ops::int_cmp(op, av, i64::from(k));
                f.w_write_bool(Reg(u32::from(dst)), c);
                pc += 1;
                let pcu = pc as u32;
                charge!();
                if c {
                    pc += 1;
                } else {
                    pc = target as usize;
                    // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                    // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                    if target <= pcu && f.w_fault() {
                        f.pc = pcu as usize;
                        return Err(VmError::HeapIntegrity);
                    }
                }
                ins = &code[pc];
            }
            CInstr::IntCmpGeJf {
                ge,
                dst,
                a,
                b,
                target,
            } => {
                charge!();
                let (av, bv) = (
                    ok!(f.w_read_int(Reg(u32::from(a)), pcu)),
                    ok!(f.w_read_int(Reg(u32::from(b)), pcu)),
                );
                let op = if ge {
                    pura_bytecode::CmpOp::Ge
                } else {
                    pura_bytecode::CmpOp::Gt
                };
                let c = ops::int_cmp(op, av, bv);
                f.w_write_bool(Reg(u32::from(dst)), c);
                pc += 1;
                let pcu = pc as u32;
                charge!();
                if c {
                    pc += 1;
                } else {
                    pc = target as usize;
                    // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                    // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                    if target <= pcu && f.w_fault() {
                        f.pc = pcu as usize;
                        return Err(VmError::HeapIntegrity);
                    }
                }
                ins = &code[pc];
            }
            CInstr::FloatCmpJf {
                op,
                dst,
                a,
                b,
                target,
            } => {
                charge!();
                let (av, bv) = (
                    ok!(f.w_read_float(Reg(u32::from(a)), pcu)),
                    ok!(f.w_read_float(Reg(u32::from(b)), pcu)),
                );
                let c = ops::float_cmp(op, av, bv);
                f.w_write_bool(Reg(u32::from(dst)), c);
                pc += 1;
                let pcu = pc as u32;
                charge!();
                if c {
                    pc += 1;
                } else {
                    pc = target as usize;
                    // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                    // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                    if target <= pcu && f.w_fault() {
                        f.pc = pcu as usize;
                        return Err(VmError::HeapIntegrity);
                    }
                }
                ins = &code[pc];
            }
            CInstr::Move2 { d1, s1, d2, s2 } => {
                for (dst, src) in [(d1, s1), (d2, s2)] {
                    let pcu = pc as u32;
                    let (dst, src) = (Reg(u32::from(dst)), Reg(u32::from(src)));
                    charge!();
                    match *ok!(f.w_read(src, pcu)) {
                        Value::Int(x) => f.w_write_int(dst, x),
                        Value::Float(x) => f.w_write_float(dst, x),
                        Value::Bool(x) => f.w_write_bool(dst, x),
                        _ => ok!(move_ref(&mut f.plain(), dst, src, pcu)),
                    }
                    pc += 1;
                }
                ins = &code[pc];
            }
            CInstr::IntArith { op, dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                let r = ok!(ops::int_arith(op, av, bv).map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                f.w_write_int(dst, r);
                pc += 1;
                ins = &code[pc];
            }
            // The integer bit operation: charge, both operands read as `Int` (tag-checked), `ops::int_bits` (a
            // shift-count error at this pc), `dst` written only on success (releasing its previous value).
            CInstr::IntBits { op, dst, a, b } => {
                charge!();
                #[cfg(test)]
                intbits_hit(window_instance::<F, INWIN>());
                let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                let r = ok!(ops::int_bits(op, av, bv).map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                f.w_write_int(dst, r);
                pc += 1;
                ins = &code[pc];
            }
            // Specialized forms: the same `ops::int_arith` / `ops::int_cmp` with a constant operator (one
            // implementation; the compiler removes the operator sub-dispatch). Same reads, errors, charge and write.
            CInstr::IntAdd { dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Add, av, bv)
                    .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                f.w_write_int(dst, r);
                pc += 1;
                ins = &code[pc];
            }
            CInstr::IntSub { dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Sub, av, bv)
                    .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                f.w_write_int(dst, r);
                pc += 1;
                ins = &code[pc];
            }
            CInstr::IntLt { dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                f.w_write_bool(dst, ops::int_cmp(pura_bytecode::CmpOp::Lt, av, bv));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::IntLe { dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                f.w_write_bool(dst, ops::int_cmp(pura_bytecode::CmpOp::Le, av, bv));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::FloatArith { op, dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                f.w_write_float(dst, ops::float_arith(op, av, bv));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::FloatAdd { dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                f.w_write_float(dst, av + bv);
                pc += 1;
                ins = &code[pc];
            }
            CInstr::FloatSub { dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                f.w_write_float(dst, av - bv);
                pc += 1;
                ins = &code[pc];
            }
            CInstr::FloatMul { dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                f.w_write_float(dst, av * bv);
                pc += 1;
                ins = &code[pc];
            }
            CInstr::NegInt { dst, a } => {
                charge!();
                let av = ok!(f.w_read_int(a, pcu));
                let r = ok!(ops::int_neg(av).map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                f.w_write_int(dst, r);
                pc += 1;
                ins = &code[pc];
            }
            CInstr::NegFloat { dst, a } => {
                charge!();
                let av = ok!(f.w_read_float(a, pcu));
                f.w_write_float(dst, ops::float_neg(av));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::Not { dst, a } => {
                charge!();
                let av = ok!(f.w_read_bool(a, pcu));
                f.w_write_bool(dst, !av);
                pc += 1;
                ins = &code[pc];
            }
            CInstr::IntCmp { op, dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                f.w_write_bool(dst, ops::int_cmp(op, av, bv));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::FloatCmp { op, dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                f.w_write_bool(dst, ops::float_cmp(op, av, bv));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::BoolEq { ne, dst, a, b } => {
                charge!();
                let (av, bv) = (ok!(f.w_read_bool(a, pcu)), ok!(f.w_read_bool(b, pcu)));
                f.w_write_bool(dst, eq_ne(av == bv, ne));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::Jump { target } => {
                charge!();
                pc = target.0 as usize;
                // The comparison is made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                if target.0 <= pcu && f.w_fault() {
                    // Integrity check point at a backward jump: no loop runs on after a latched fault.
                    f.pc = pcu as usize;
                    return Err(VmError::HeapIntegrity);
                }
                ins = &code[pc];
            }
            // Record field access: register work on the run's heap, kept in this loop so record-heavy code
            // does not leave it per field. Same checks, errors, charge and effects as before (one step).
            CInstr::GetField {
                dst,
                src,
                field_idx,
            } => {
                charge!();
                let fid = f.func.0;
                ok!(get_field(&mut f.plain(), dst, src, field_idx, fid, pcu));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::SetField {
                target,
                field_idx,
                value,
            } => {
                charge!();
                let fid = f.func.0;
                ok!(set_field(
                    &mut f.plain(),
                    target,
                    field_idx,
                    value,
                    fid,
                    pcu,
                    limits
                ));
                pc += 1;
                ins = &code[pc];
            }
            CInstr::JumpIfFalse { cond, target } => {
                charge!();
                let c = ok!(f.w_read_bool(cond, pcu));
                if c {
                    pc += 1;
                } else {
                    pc = target.0 as usize;
                    // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                    // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                    if target.0 <= pcu && f.w_fault() {
                        f.pc = pcu as usize;
                        return Err(VmError::HeapIntegrity);
                    }
                }
                ins = &code[pc];
            }
            // A direct call without type arguments, or a return, leaves the simple loop with the
            // frame's pc on it and nothing done; whether it can take the integrated path is decided below, after the
            // frame view is released (so the simple loop keeps no extra state live).
            CInstr::Call { .. } => {
                leave!(HotNext::Call)
            }
            CInstr::CallIndirect { .. } => {
                leave!(HotNext::CallIndirect)
            }
            CInstr::CallFast { .. } => {
                leave!(HotNext::CallFast)
            }
            CInstr::ReturnFast { .. } => {
                leave!(HotNext::ReturnFast)
            }
            CInstr::Return { .. } if f.w_no_tenv() => {
                leave!(HotNext::Return)
            }
            // The extension tier runs out of the window (the window's machine code makes no call into it).
            // `GetUpval`
            // runs from the window through the same step function as the extension tier (same charge, counters, pc
            // update and errors), after the same integrity check point as a window exit, without leaving the window.
            CInstr::Ext { op, .. } if op == crate::ext::SLOT_GET_UPVAL => {
                f.pc = pc;
                if f.w_fault() {
                    return Err(VmError::HeapIntegrity);
                }
                // The operation itself, without the extension table: the same step charge, then the same
                // general-dispatch body (`get_upval`), whose errors and pc are those of `ext::step`.
                let CInstr::Ext { a, b, .. } = *ins else {
                    return Err(VmError::HeapIntegrity);
                };
                if METERED {
                    charge_steps(steps, limits, 1)?;
                }
                #[cfg(test)]
                crate::ext::count_in_window(ins, false);
                let idx = u16::try_from(b.0).map_err(|_| VmError::HeapIntegrity)?;
                // An open upvalue with a scalar content is read and written in the window (same steps,
                // same value, same register effect); every other case runs the unchanged general body.
                let fast = f.w_open_upval_scalar(usize::from(idx));
                #[cfg(test)]
                if fast.is_some() {
                    WIN_UPVAL_FAST.with(|c| c.set(c.get() + 1));
                }
                match fast {
                    Some(crate::frame::UpScalar::Int(x)) => f.w_write_int(a, x),
                    Some(crate::frame::UpScalar::Float(x)) => f.w_write_float(a, x),
                    Some(crate::frame::UpScalar::Bool(x)) => f.w_write_bool(a, x),
                    None => {
                        let fid = f.func.0;
                        get_upval(&mut f.plain(), a, idx, fid, pc as u32)?
                    }
                }
                #[cfg(test)]
                crate::ext::count_in_window(ins, true);
                #[cfg(test)]
                WIN_UPVAL.with(|c| c.set(c.get() + 1));
                pc += 1;
                ins = &code[pc];
            }
            // In the extension stretch's instance of this loop only (`INWIN`: a contained loop, entered from
            // `extension_stretch`), an extension operation other than the self call runs from the window, out of line,
            // through the same step function `stretch_on` calls (its step charge, counters, operation, pc update and
            // errors), after the same integrity check point as a window exit; the window then continues at the pc the
            // operation set, as `stretch_on` re-enters it. Every other instance compiles without this arm.
            CInstr::Ext { .. }
                if INWIN && self_call_fields(ins).is_none() && ext_in_window_on() =>
            {
                f.pc = pc;
                if f.w_fault() {
                    return Err(VmError::HeapIntegrity);
                }
                // The step function itself (inlined here), not an out-of-line wrapper.
                #[cfg(test)]
                EXT_IN_WINDOW.with(|c| c.set(c.get() + 1));
                let fid = f.func.0;
                crate::ext::step_m::<METERED>(
                    &mut f.plain(),
                    steps,
                    limits,
                    step_max,
                    ins,
                    fid,
                    pc as u32,
                )?;
                pc = f.pc;
                ins = &code[pc];
            }
            CInstr::Ext { .. } => leave!(HotNext::Ext),
            // A load-time-resolved `NewRecord` leaves the window (with the integrity check point of every window exit);
            // the driver charges the same one step as the general dispatch, and its helper decodes the entry and performs
            // the general path's steps (out of line: the arm adds no state to this loop).
            CInstr::NewRecK { .. } => leave!(HotNext::NewRec),
            // A fused `Option` match leaves toward its own driver arm (the general dispatch is not involved).
            // The fused `Option` match runs inside the loop (no exit to the driver or
            // the stretch): the `CallNativeT`'s own step, then the unchanged body on the checked view; the body sets
            // the frame's pc (the branch taken, or the failing instruction's pc on an error).
            CInstr::OptMatch { .. } => {
                charge!();
                #[cfg(test)]
                WINDOW_OPT_MATCHES.with(|c| c.set(c.get() + 1));
                f.pc = pc;
                let fid = f.func.0;
                opt_match_on::<METERED>(
                    &mut f.plain(),
                    steps,
                    limits,
                    code,
                    orig,
                    fid,
                    pc,
                    step_max,
                )?;
                pc = f.pc;
                ins = &code[pc];
            }
            CInstr::Return { .. } | CInstr::General => leave!(HotNext::General),
        }
    }
}

#[cfg(test)]
thread_local! {
    /// Integer bit operations executed by each simple-loop arm (path probe), indexed by [`window_instance`] for the
    /// simple window (0 typed view, 1 checked view of a large frame, 2 and 3 the same inside a contained loop's
    /// stretch) and [`INTBITS_SWITCH_WINDOW`] for the switch window.
    pub(crate) static INTBITS_HITS: std::cell::Cell<[u64; 5]> = const { std::cell::Cell::new([0; 5]) };
}
/// [`INTBITS_HITS`] index of the switch window's arm.
#[cfg(test)]
pub(crate) const INTBITS_SWITCH_WINDOW: usize = 4;
/// The [`INTBITS_HITS`] index of a simple-window instance: the frame view (the typed view of a frame of at most
/// `frame::WIN` registers, or the checked view of a larger one) and whether it is a contained loop's stretch (`INWIN`).
#[cfg(test)]
fn window_instance<F, const INWIN: bool>() -> usize {
    let checked = std::any::type_name::<F>().contains("FrameMut");
    usize::from(checked) + if INWIN { 2 } else { 0 }
}
#[cfg(test)]
fn intbits_hit(i: usize) {
    INTBITS_HITS.with(|c| {
        let mut h = c.get();
        h[i] += 1;
        c.set(h);
    });
}

#[cfg(test)]
thread_local! {
    /// Calls and returns switched inside the loop (path probe).
    pub(crate) static IN_LOOP_SWITCHES: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
    /// Entries into the switch window (functions with a proven self call; path probe).
    pub(crate) static SWITCH_WINDOW_ENTRIES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Self calls committed by `self_call_entry` (path probe).
    pub(crate) static SELF_CALL_ENTRIES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Covered blocks started in the metered switch window, and errors inside one (path probes).
    pub(crate) static PRECHARGED_BLOCKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static PRECHARGED_BLOCK_ERRORS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Switched self calls that entered the callee's first block through the fused per-frame-class charge.
    pub(crate) static FUSED_SELF_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Switched self calls of the metered window that took the frame head instead (room below K, or K = 0).
    pub(crate) static HEAD_SELF_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// With it set, the fused entry is never taken (control seam: today's path at every self call).
    pub(crate) static FUSED_SELF_CALL_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Switch-window entries skipped because the frame exceeds `WIN` registers (path probe).
    pub(crate) static BIG_FRAME_SKIPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Shadow re-checks run inside the switch window (calls, returns; path probe).
    pub(crate) static SHADOW_CHECKS: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
    /// Frames re-checked by the switch window's own shadow checks (`HotSwitch::shadow_window_entry`, entries;
    /// `HotSwitch::shadow_window_return`, returns; path probe).
    pub(crate) static WINDOW_FRAME_RECHECKS: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
    /// A planted analysis defect (positive control of those checks): the in-window `ReturnFast`s of this function are
    /// taken as `refs == false` (an empty reference-register set) whatever the load-time classification says.
    pub(crate) static PLANTED_EMPTY_REFSET: std::cell::Cell<Option<u32>> = const { std::cell::Cell::new(None) };
    /// Skips the switch-window return re-check (so a planted leftover reaches the entry re-check instead).
    pub(crate) static WINDOW_RETURN_RECHECK_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Switch-window `Move`s of a heap-object source (direct `move_ref`) and of the remaining kinds (the cold
    /// general move, through a `HotFrame` reborrowed from the `SwFrame`; path probes).
    pub(crate) static WINDOW_OBJECT_MOVES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static WINDOW_GENERAL_MOVES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// An eligible `CallFast` switched in the loop, the driver's `CallFast` arm in its order (charges, then
/// `fast_enter`'s checks after the caller's pc advance), for a call `HotSwitch::call_eligible` admits; `Ok(None)` with
/// nothing done otherwise. The switch state ([`crate::frame::HotSwitch`]) is built here from the run's state, only at
/// the moment of the switch (the window's entry builds none). In shadow mode the driver arm's shadow re-check runs here
/// at the same point, followed by the window's own entry re-check ([`crate::frame::HotSwitch::shadow_window_entry`]).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn switch_call_fast<const METERED: bool>(
    sw: &mut crate::frame::HotSwitch<'_>,
    steps: &mut u64,
    step_max: u64,
    limits: &Limits,
    func: FuncIdx,
    nregs: u32,
    base: u16,
    argc: u16,
    dst: u16,
    residues: bool,
    sv: ShadowVer<'_>,
    pcu: u32,
    pend: u64,
) -> Result<Option<usize>, VmError> {
    let (base, dst) = (Reg(u32::from(base)), Reg(u32::from(dst)));
    // Only a self call switches in the loop (the code stays the same); any other leaves, nothing done.
    // The eligibility test (the top frame's function included) returns the commit's plan.
    let Some(plan) = sw.call_plan(func, nregs, base, residues) else {
        // Not switched: the block's pending steps (the instructions before the call), nothing else.
        if METERED {
            *steps += pend;
        }
        return Ok(None);
    };
    if METERED {
        // Covered by the block's coverage test: the block's pending steps, then the call's 1 + argc.
        let n = pend + 1 + u64::from(argc);
        debug_assert!(*steps <= step_max && n <= step_max - *steps);
        *steps += n;
    }
    // The driver arm's shadow re-check, at the same point (after the charges, before the pc advance).
    // On the switch state's read-only top frame (the same checks as `check_call_args`).
    #[cfg(any(debug_assertions, feature = "shadow-evidence"))]
    if shadow() {
        let proven = check_call_args_on(sw.top_ref(), sv, func.0, pcu, func, base, argc)?;
        assert!(proven, "a self call site without boundary evidence");
        sw.shadow_window_entry(base, argc, nregs);
        #[cfg(test)]
        SHADOW_CHECKS.with(|c| c.set((c.get().0 + 1, c.get().1)));
    }
    #[cfg(not(any(debug_assertions, feature = "shadow-evidence")))]
    let _ = (sv, pcu);
    #[cfg(test)]
    {
        PROVEN.with(|c| c.set((c.get().0 + 1, c.get().1)));
        INTEGRATED.with(|c| c.set((c.get().0 + 1, c.get().1)));
        IN_LOOP_SWITCHES.with(|c| c.set((c.get().0 + 1, c.get().1)));
    }
    // The callee's base, handed to the window's head.
    // The commit has no failure path (the plan admitted the call's limits).
    let _ = limits;
    Ok(Some(sw.call_commit_base(plan, func, nregs, dst, base)))
}

/// Whether the fused self-call entry may be taken (always, outside test builds).
#[inline(always)]
fn fused_self_call_on() -> bool {
    #[cfg(test)]
    {
        !FUSED_SELF_CALL_OFF.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        true
    }
}

/// [`switch_call_fast`] for the metered window's self-call arm, returning the callee's base on a switch
/// (`None`: not switched, nothing done but the block's pending steps, which the arm already added). The same order:
/// eligibility, the call's 1 + argc, the shadow re-check, the commit.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn switch_self_call<const METERED: bool>(
    sw: &mut crate::frame::HotSwitch<'_>,
    steps: &mut u64,
    step_max: u64,
    limits: &Limits,
    func: FuncIdx,
    nregs: u32,
    base: u16,
    argc: u16,
    dst: u16,
    residues: bool,
    sv: ShadowVer<'_>,
    pcu: u32,
) -> Result<Option<usize>, VmError> {
    let (base, dst) = (Reg(u32::from(base)), Reg(u32::from(dst)));
    let Some(plan) = sw.call_plan(func, nregs, base, residues) else {
        return Ok(None);
    };
    if METERED {
        let n = 1 + u64::from(argc);
        debug_assert!(*steps <= step_max && n <= step_max - *steps);
        *steps += n;
    }
    #[cfg(any(debug_assertions, feature = "shadow-evidence"))]
    if shadow() {
        let proven = check_call_args_on(sw.top_ref(), sv, func.0, pcu, func, base, argc)?;
        assert!(proven, "a self call site without boundary evidence");
        sw.shadow_window_entry(base, argc, nregs);
        #[cfg(test)]
        SHADOW_CHECKS.with(|c| c.set((c.get().0 + 1, c.get().1)));
    }
    #[cfg(not(any(debug_assertions, feature = "shadow-evidence")))]
    let _ = (sv, pcu);
    #[cfg(test)]
    {
        PROVEN.with(|c| c.set((c.get().0 + 1, c.get().1)));
        INTEGRATED.with(|c| c.set((c.get().0 + 1, c.get().1)));
        IN_LOOP_SWITCHES.with(|c| c.set((c.get().0 + 1, c.get().1)));
    }
    // The commit has no failure path (the plan admitted the call's limits).
    let _ = limits;
    Ok(Some(sw.call_commit_base(plan, func, nregs, dst, base)))
}

/// An eligible `ReturnFast` switched in the loop, the driver's `ReturnFast` arm in its order (eligibility,
/// charge, `fast_return`) for the common case `HotSwitch::return_eligible` admits; `Ok(None)` with nothing done
/// otherwise. The switch state is built here, only at the moment of the switch.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn switch_return_fast<const METERED: bool>(
    sw: &mut crate::frame::HotSwitch<'_>,
    steps: &mut u64,
    step_max: u64,
    src: Option<Reg>,
    refs: bool,
    sv: ShadowVer<'_>,
    pcu: u32,
    pend: u64,
) -> Result<Option<(usize, usize, usize)>, VmError> {
    let Some(r) = src else {
        // Not switched: the block's pending steps only (the switch state holds the counter).
        if METERED {
            *steps += pend;
        }
        return Ok(None);
    };
    // The eligibility test returns the commit's plan.
    #[cfg(test)]
    let refs = refs && PLANTED_EMPTY_REFSET.with(std::cell::Cell::get) != Some(sw.top_func_pc().0);
    let plan = if refs { None } else { sw.return_plan(r) };
    let Some(plan) = plan else {
        if METERED {
            *steps += pend;
        }
        return Ok(None);
    };
    if METERED {
        // Covered: the block's pending steps, then the return's step.
        debug_assert!(*steps <= step_max && pend < step_max - *steps);
        *steps += pend + 1;
    }
    // The driver arm's shadow re-check, at the same point (after the charge, before the return's effects).
    // On the switch state's read-only top frame (the same checks as `check_return`).
    #[cfg(any(debug_assertions, feature = "shadow-evidence"))]
    if shadow() {
        let callee = sw.top_func_pc().0;
        let proven = check_return_on(sw.top_ref(), sv, callee, pcu, src)?;
        assert!(proven, "a ReturnFast site without boundary evidence");
        #[cfg(test)]
        SHADOW_CHECKS.with(|c| c.set((c.get().0, c.get().1 + 1)));
    }
    #[cfg(not(any(debug_assertions, feature = "shadow-evidence")))]
    let _ = (sv, pcu);
    #[cfg(test)]
    {
        PROVEN.with(|c| c.set((c.get().0, c.get().1 + 1)));
        INTEGRATED.with(|c| c.set((c.get().0, c.get().1 + 1)));
        IN_LOOP_SWITCHES.with(|c| c.set((c.get().0, c.get().1 + 1)));
    }
    // `return_plan` admitted only a caller of the callee's function.
    // The caller's position (base and size from the plan, its resume pc), handed to the window's head.
    let pos = plan.caller_pos();
    sw.return_commit::<METERED>(plan);
    Ok(Some(pos))
}

/// The switch window's general `Move` (every case [`crate::frame::HotFrame::sw_move_scalar`] does not take),
/// out of line and cold: exactly the window's former inline body (the read with its error, the typed writes, `move_ref`).
#[cold]
#[inline(never)]
fn sw_move_general<F: crate::frame::WinFrame>(
    f: &mut F,
    dst: Reg,
    src: Reg,
    pcu: u32,
) -> Result<(), VmError> {
    match *f.w_read(src, pcu)? {
        Value::Int(x) => f.w_write_int(dst, x),
        Value::Float(x) => f.w_write_float(dst, x),
        Value::Bool(x) => f.w_write_bool(dst, x),
        _ => move_ref(&mut f.plain(), dst, src, pcu)?,
    }
    Ok(())
}

/// The body of [`run_window`] for the typed top frame, with in-loop switches (lazy switch state).
/// Returns the exit and the pc stored on the top frame.
#[inline(always)]
#[allow(clippy::too_many_lines)]
#[allow(clippy::too_many_arguments)]
fn run_window_l<'c, const METERED: bool>(
    sw: &mut crate::frame::HotSwitch<'_>,
    steps: &mut u64,
    limits: &Limits,
    step_max: u64,
    code: &'c [CInstr],
    consts: &[Value],
    orig: &'c [Instr],
    sv: ShadowVer<'_>,
    lim: u64,
) -> Result<(HotNext, usize), VmError> {
    use crate::frame::WinFrame as _;
    // The top frame's (base, size, pc): read from the record at the entry, then handed over by each switch.
    let mut pos: (usize, usize, usize) = sw.top_pos();
    // The frame's view, its code and its pc are re-derived together at the head of the outer loop, after
    // every in-loop switch: the dispatch loop below carries only `pc` and `ins` (no arm reassigns the code or the view).
    // The code is the same for the whole loop (every in-loop switch keeps the function).
    'frame: loop {
        // Best2's view of the top frame (the same derivation as the entry's). After an in-loop switch the
        // new top frame is a typed one (eligibility requires at most `WIN` registers).
        // The view of the top frame, from the switch state built at the window's entry (the entry's frame
        // has at most `WIN` registers, checked in `run_switch_window`; a switch keeps the function, and call and return
        // eligibility require at most `WIN` registers of the new top frame).
        // ': the view stays in its own place (`fv`, as before) and `f` points at it; the fused self-call entry
        // rebuilds it there and re-points `f`.
        // From the position the last switch (or the window's entry) handed over, not reloaded from the record.
        let mut fv = sw.sw_view_at(pos.0, pos.1);
        let mut f = &mut fv;
        // No loop-carried function id; the (cold) error and fallback paths read it from the frame record.
        // The pc comes from the frame record (the entry's, the callee's 0, or the caller's advanced pc).
        // The same value, handed over with the position (the record holds it: checked in debug builds).
        debug_assert_eq!(f.pc, pos.2);
        let mut pc = pos.2;
        // The start of the current block. Its steps are added at its end (`endb!`), before an
        // instruction that charges itself or leaves (`pend!(0)`), or on an error (`pend!(1)`: through the failing
        // instruction's step). Every block starts after the coverage test (`block!`), so they always fit the budget.
        // Kept as `t = steps - block start` (wrapping; `t + pc` is the counter through `pc - 1`).
        let mut t: u64 = 0;
        macro_rules! pend {
            ($x:expr) => {
                if METERED {
                    let s = t.wrapping_add((pc + $x) as u64);
                    debug_assert!(s <= step_max);
                    *steps = s;
                }
            };
        }
        // The block ends with the instruction whose last part is at `pc` (a branch or a jump): its steps included.
        macro_rules! endb {
            () => {
                if METERED {
                    let s = t.wrapping_add((pc + 1) as u64);
                    debug_assert!(s <= step_max);
                    *steps = s;
                }
            };
        }
        // A new block at `pc`: the coverage test; if the budget may not cover M more steps, the window leaves here with
        // nothing done (no latch check: the driver's window runs on from this pc with the same check points).
        macro_rules! block {
            () => {
                if METERED {
                    if *steps > lim {
                        f.pc = pc;
                        return Ok((HotNext::General, pc));
                    }
                    t = (*steps).wrapping_sub(pc as u64);
                    #[cfg(test)]
                    PRECHARGED_BLOCKS.with(|c| c.set(c.get() + 1));
                }
            };
        }
        // Stores the pc into the frame before an error leaves (the failing instruction's pc, as before), after the
        // block's steps through the failing instruction's.
        macro_rules! ok {
            ($e:expr) => {
                match $e {
                    Ok(v) => v,
                    Err(e) => {
                        pend!(1);
                        #[cfg(test)]
                        if METERED {
                            PRECHARGED_BLOCK_ERRORS.with(|c| c.set(c.get() + 1));
                        }
                        f.pc = pc;
                        return Err(e);
                    }
                }
            };
        }
        // The exact forms (an instruction that charges itself, after `pend!(0)`).
        macro_rules! xok {
            ($e:expr) => {
                match $e {
                    Ok(v) => v,
                    Err(e) => {
                        f.pc = pc;
                        return Err(e);
                    }
                }
            };
        }
        // Inside a covered block an arm carries no charge.
        macro_rules! charge {
            () => {};
        }
        macro_rules! xcharge {
            () => {
                if METERED {
                    xok!(charge_finite(steps, step_max, 1));
                }
            };
        }
        // Leaves the window at `pc` toward `next`. Integrity check point: every instruction that leaves the simple loop —
        // calls, returns, natives (output), cleanup, allocation — starts after a latch check, so no effect follows a
        // latched fault. The check precedes the exit's discriminant, so the discriminant is not live across it.
        macro_rules! leave {
            ($next:expr) => {{
                pend!(0);
                f.pc = pc;
                if f.w_fault() {
                    return Err(VmError::HeapIntegrity);
                }
                return Ok(($next, pc));
            }};
        }
        // One `Move` at the dispatch: charge, read (its fault), then the inline-scalar write or the reference move.
        macro_rules! move_one {
            ($dst:expr, $src:expr, $pcu:expr) => {{
                let (dst, src, pcu) = ($dst, $src, $pcu);
                charge!();
                // An inline scalar into a destination that owns nothing is one slot store.
                if !f.sw_move_scalar(dst, src) {
                    // A heap-object source: the reference move (one out-of-line call).
                    if f.sw_src_is_obj(src) {
                        #[cfg(test)]
                        WINDOW_OBJECT_MOVES.with(|c| c.set(c.get() + 1));
                        ok!(move_ref(&mut f.plain(), dst, src, pcu));
                    } else {
                        // The remaining kinds, out of line (same body, same errors).
                        #[cfg(test)]
                        WINDOW_GENERAL_MOVES.with(|c| c.set(c.get() + 1));
                        ok!(sw_move_general(&mut f.hot(), dst, src, pcu));
                    }
                }
                pc += 1;
            }};
        }
        macro_rules! xmove_one {
            ($dst:expr, $src:expr, $pcu:expr) => {{
                let (dst, src, pcu) = ($dst, $src, $pcu);
                xcharge!();
                match *xok!(f.w_read(src, pcu)) {
                    Value::Int(x) => f.w_write_int(dst, x),
                    Value::Float(x) => f.w_write_float(dst, x),
                    Value::Bool(x) => f.w_write_bool(dst, x),
                    _ => xok!(move_ref(&mut f.plain(), dst, src, pcu)),
                }
                pc += 1;
            }};
        }
        // The block at the frame's pc (the window's entry, or after an in-loop switch).
        block!();
        // Dispatch shape: each continuing arm fetches the next instruction itself (`ins = &code[pc]`, bounds-checked) at
        // its end, so no shared "check + fetch" block precedes the dispatch and the loop head is the table jump alone.
        // `ins` is a reference, so each arm loads only its own operand fields (copying the whole entry at the fetch
        // executed more instructions when measured on the development host). The fetch comes after all of the arm's
        // effects, so the semantics are those of a single fetch at the loop head. An arm that leaves the loop fetches
        // nothing and stores the pc first: toward the driver through `leave!`, with an error through `ok!`, or at a
        // backward jump's integrity check point.
        let mut ins: &CInstr = &code[pc];
        loop {
            let pcu = pc as u32;
            match *ins {
                CInstr::LoadIntK { dst, k } => {
                    charge!();
                    f.w_write_int(Reg(u32::from(dst)), i64::from(k));
                    pc += 1;
                    ins = &code[pc];
                }
                // A homogeneous region marked at load time (see `compact::mark_regions`): the run, this entry included,
                // executes in `load_int_region`, out of line (and cold: entered once per run) so that neither its loop
                // nor its call changes this loop's register allocation. Each instruction there is charged, written and
                // advanced individually at its own pc, exactly as at this dispatch; the region ends at the first entry of
                // another kind, which this dispatch then executes.
                CInstr::LoadIntKR { .. } => {
                    pend!(0);
                    // The out-of-line callee gets a copy of the counter, written back before its
                    // result is used.
                    let r = if METERED {
                        let mut sc = *steps;
                        let r =
                            load_int_region::<METERED, _>(&mut f.hot(), &mut sc, limits, code, pc);
                        *steps = sc;
                        r
                    } else {
                        load_int_region::<METERED, _>(&mut f.hot(), steps, limits, code, pc)
                    };
                    match r {
                        Ok(end) => pc = end,
                        Err((at, e)) => {
                            pc = at;
                            xok!(Err(e));
                        }
                    }
                    block!();
                    ins = &code[pc];
                }
                // `LoadConst` of the `Unit` constant (load-time specialization; see `compact::fuse_in`).
                CInstr::LoadUnit { dst } => {
                    charge!();
                    f.w_write_unit(dst);
                    pc += 1;
                    ins = &code[pc];
                }
                // `LoadConst s <- Unit; Move d <- s`, each at its own pc and step.
                CInstr::LoadUnitMove { s, d } => {
                    charge!();
                    f.w_write_unit(Reg(u32::from(s)));
                    pc += 1;
                    charge!();
                    f.w_write_unit(Reg(u32::from(d)));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::LoadConst { dst, k } => {
                    charge!();
                    match consts[k.0 as usize] {
                        Value::Int(x) => f.w_write_int(dst, x),
                        Value::Float(x) => f.w_write_float(dst, x),
                        Value::Bool(x) => f.w_write_bool(dst, x),
                        ref v => ok!(load_const_ref(&mut f.plain(), dst, v)),
                    }
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::Move { dst, src } => {
                    move_one!(dst, src, pcu);
                    ins = &code[pc];
                }
                // A homogeneous region marked at load time (see `compact::mark_regions`): the run, this entry included,
                // executes in `move_scalar_region` (out of line, as for `LoadIntK`). When this entry's own `Move` is not an
                // inline-scalar move (a reference, or a read fault), the region does nothing and the `Move` executes here,
                // exactly as an unmarked one.
                // The proven-run count, as `run_window` passes it (same precharge, same refusals).
                CInstr::MoveR { dst, src, proven } => {
                    pend!(0);
                    // A copy of the counter, written back before the result is used.
                    let r = if METERED {
                        let mut sc = *steps;
                        let r = move_scalar_region::<METERED, _>(
                            &mut f.hot(),
                            &mut sc,
                            limits,
                            code,
                            pc,
                            proven,
                        );
                        *steps = sc;
                        r
                    } else {
                        move_scalar_region::<METERED, _>(
                            &mut f.hot(),
                            steps,
                            limits,
                            code,
                            pc,
                            proven,
                        )
                    };
                    match r {
                        Ok(end) if end != pc => pc = end,
                        Ok(_) => xmove_one!(dst, src, pcu),
                        Err((at, e)) => {
                            pc = at;
                            xok!(Err(e));
                        }
                    }
                    block!();
                    ins = &code[pc];
                }
                // Superinstructions fused at load time. Each part charges, reads, errs and
                // writes exactly as the original instruction at its own pc (the local pc advances between the parts).
                CInstr::IntOpK {
                    op,
                    dst,
                    a,
                    kreg,
                    k,
                } => {
                    charge!();
                    f.w_write_int(Reg(u32::from(kreg)), i64::from(k));
                    pc += 1;
                    let pcu = pc as u32;
                    charge!();
                    let (av, c, dst) = (
                        ok!(f.w_read_int(Reg(u32::from(a)), pcu)),
                        i64::from(k),
                        Reg(u32::from(dst)),
                    );
                    match op {
                        0 => {
                            let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Add, av, c)
                                .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                            f.w_write_int(dst, r);
                        }
                        1 => {
                            let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Sub, av, c)
                                .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                            f.w_write_int(dst, r);
                        }
                        2 => f.w_write_bool(dst, ops::int_cmp(pura_bytecode::CmpOp::Lt, av, c)),
                        _ => f.w_write_bool(dst, ops::int_cmp(pura_bytecode::CmpOp::Le, av, c)),
                    }
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::IntCmpKJf {
                    le,
                    dst,
                    a,
                    kreg,
                    k,
                    target,
                } => {
                    charge!();
                    f.w_write_int(Reg(u32::from(kreg)), i64::from(k));
                    pc += 1;
                    let pcu = pc as u32;
                    charge!();
                    let av = ok!(f.w_read_int(Reg(u32::from(a)), pcu));
                    let op = if le {
                        pura_bytecode::CmpOp::Le
                    } else {
                        pura_bytecode::CmpOp::Lt
                    };
                    let c = ops::int_cmp(op, av, i64::from(k));
                    f.w_write_bool(Reg(u32::from(dst)), c);
                    pc += 1;
                    let pcu = pc as u32;
                    endb!();
                    if c {
                        pc += 1;
                    } else {
                        pc = target as usize;
                        // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                        // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                        if target <= pcu && f.w_fault() {
                            f.pc = pcu as usize;
                            return Err(VmError::HeapIntegrity);
                        }
                    }
                    block!();
                    ins = &code[pc];
                }
                CInstr::IntCmpJf {
                    le,
                    dst,
                    a,
                    b,
                    target,
                } => {
                    charge!();
                    let (av, bv) = (
                        ok!(f.w_read_int(Reg(u32::from(a)), pcu)),
                        ok!(f.w_read_int(Reg(u32::from(b)), pcu)),
                    );
                    let op = if le {
                        pura_bytecode::CmpOp::Le
                    } else {
                        pura_bytecode::CmpOp::Lt
                    };
                    let c = ops::int_cmp(op, av, bv);
                    f.w_write_bool(Reg(u32::from(dst)), c);
                    pc += 1;
                    let pcu = pc as u32;
                    endb!();
                    if c {
                        pc += 1;
                    } else {
                        pc = target as usize;
                        // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                        // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                        if target <= pcu && f.w_fault() {
                            f.pc = pcu as usize;
                            return Err(VmError::HeapIntegrity);
                        }
                    }
                    block!();
                    ins = &code[pc];
                }
                // Loop latch: `IntAdd` (charge, reads, overflow error at its pc, write), then the `Jump` part (charge at
                // `pc + 1`, backward-jump integrity check point at its pc), as the two arms run them.
                CInstr::IntAddJ { dst, a, b, target } => {
                    charge!();
                    #[cfg(test)]
                    SUPERINSTRUCTION_HITS.with(|c| {
                        let mut h = c.get();
                        h[0] += 1;
                        c.set(h);
                    });
                    let (av, bv) = (
                        ok!(f.w_read_int(Reg(u32::from(a)), pcu)),
                        ok!(f.w_read_int(Reg(u32::from(b)), pcu)),
                    );
                    let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Add, av, bv)
                        .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                    f.w_write_int(Reg(u32::from(dst)), r);
                    pc += 1;
                    // Metered mode dispatches the `Jump` entry at `pc + 1` (it stays in the stream) through its own arm, so
                    // this arm adds no second charge site to the metered loop; unmetered mode takes the jump here (no
                    // charge in that mode).
                    if !METERED {
                        let jpc = pc;
                        pc = target as usize;
                        if pc <= jpc && f.w_fault() {
                            f.pc = jpc;
                            return Err(VmError::HeapIntegrity);
                        }
                    }
                    ins = &code[pc];
                }
                CInstr::IntCmpGeKJf {
                    ge,
                    dst,
                    a,
                    kreg,
                    k,
                    target,
                } => {
                    charge!();
                    f.w_write_int(Reg(u32::from(kreg)), i64::from(k));
                    pc += 1;
                    let pcu = pc as u32;
                    charge!();
                    let av = ok!(f.w_read_int(Reg(u32::from(a)), pcu));
                    let op = if ge {
                        pura_bytecode::CmpOp::Ge
                    } else {
                        pura_bytecode::CmpOp::Gt
                    };
                    let c = ops::int_cmp(op, av, i64::from(k));
                    f.w_write_bool(Reg(u32::from(dst)), c);
                    pc += 1;
                    let pcu = pc as u32;
                    endb!();
                    if c {
                        pc += 1;
                    } else {
                        pc = target as usize;
                        // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                        // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                        if target <= pcu && f.w_fault() {
                            f.pc = pcu as usize;
                            return Err(VmError::HeapIntegrity);
                        }
                    }
                    block!();
                    ins = &code[pc];
                }
                CInstr::IntCmpGeJf {
                    ge,
                    dst,
                    a,
                    b,
                    target,
                } => {
                    charge!();
                    let (av, bv) = (
                        ok!(f.w_read_int(Reg(u32::from(a)), pcu)),
                        ok!(f.w_read_int(Reg(u32::from(b)), pcu)),
                    );
                    let op = if ge {
                        pura_bytecode::CmpOp::Ge
                    } else {
                        pura_bytecode::CmpOp::Gt
                    };
                    let c = ops::int_cmp(op, av, bv);
                    f.w_write_bool(Reg(u32::from(dst)), c);
                    pc += 1;
                    let pcu = pc as u32;
                    endb!();
                    if c {
                        pc += 1;
                    } else {
                        pc = target as usize;
                        // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                        // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                        if target <= pcu && f.w_fault() {
                            f.pc = pcu as usize;
                            return Err(VmError::HeapIntegrity);
                        }
                    }
                    block!();
                    ins = &code[pc];
                }
                CInstr::FloatCmpJf {
                    op,
                    dst,
                    a,
                    b,
                    target,
                } => {
                    charge!();
                    let (av, bv) = (
                        ok!(f.w_read_float(Reg(u32::from(a)), pcu)),
                        ok!(f.w_read_float(Reg(u32::from(b)), pcu)),
                    );
                    let c = ops::float_cmp(op, av, bv);
                    f.w_write_bool(Reg(u32::from(dst)), c);
                    pc += 1;
                    let pcu = pc as u32;
                    endb!();
                    if c {
                        pc += 1;
                    } else {
                        pc = target as usize;
                        // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                        // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                        if target <= pcu && f.w_fault() {
                            f.pc = pcu as usize;
                            return Err(VmError::HeapIntegrity);
                        }
                    }
                    block!();
                    ins = &code[pc];
                }
                CInstr::Move2 { d1, s1, d2, s2 } => {
                    for (dst, src) in [(d1, s1), (d2, s2)] {
                        let pcu = pc as u32;
                        let (dst, src) = (Reg(u32::from(dst)), Reg(u32::from(src)));
                        charge!();
                        // An inline scalar into a destination that owns nothing is one slot store.
                        if !f.sw_move_scalar(dst, src) {
                            // A heap-object source: the reference move (one out-of-line call).
                            if f.sw_src_is_obj(src) {
                                #[cfg(test)]
                                WINDOW_OBJECT_MOVES.with(|c| c.set(c.get() + 1));
                                ok!(move_ref(&mut f.plain(), dst, src, pcu));
                            } else {
                                // The remaining kinds, out of line (same body, same errors).
                                #[cfg(test)]
                                WINDOW_GENERAL_MOVES.with(|c| c.set(c.get() + 1));
                                ok!(sw_move_general(&mut f.hot(), dst, src, pcu));
                            }
                        }
                        pc += 1;
                    }
                    ins = &code[pc];
                }
                CInstr::IntArith { op, dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                    let r =
                        ok!(ops::int_arith(op, av, bv).map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                    f.w_write_int(dst, r);
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::IntBits { op, dst, a, b } => {
                    charge!();
                    #[cfg(test)]
                    intbits_hit(INTBITS_SWITCH_WINDOW);
                    let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                    let r =
                        ok!(ops::int_bits(op, av, bv).map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                    f.w_write_int(dst, r);
                    pc += 1;
                    ins = &code[pc];
                }
                // Specialized forms: the same `ops::int_arith` / `ops::int_cmp` with a constant operator (one
                // implementation; the compiler removes the operator sub-dispatch). Same reads, errors, charge and write.
                CInstr::IntAdd { dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                    let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Add, av, bv)
                        .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                    f.w_write_int(dst, r);
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::IntSub { dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                    let r = ok!(ops::int_arith(pura_bytecode::NumBinOp::Sub, av, bv)
                        .map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                    f.w_write_int(dst, r);
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::IntLt { dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                    f.w_write_bool(dst, ops::int_cmp(pura_bytecode::CmpOp::Lt, av, bv));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::IntLe { dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                    f.w_write_bool(dst, ops::int_cmp(pura_bytecode::CmpOp::Le, av, bv));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::FloatArith { op, dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                    f.w_write_float(dst, ops::float_arith(op, av, bv));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::FloatAdd { dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                    f.w_write_float(dst, av + bv);
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::FloatSub { dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                    f.w_write_float(dst, av - bv);
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::FloatMul { dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                    f.w_write_float(dst, av * bv);
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::NegInt { dst, a } => {
                    charge!();
                    let av = ok!(f.w_read_int(a, pcu));
                    let r = ok!(ops::int_neg(av).map_err(|e| arith_to_vm(e, f.func.0, pcu)));
                    f.w_write_int(dst, r);
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::NegFloat { dst, a } => {
                    charge!();
                    let av = ok!(f.w_read_float(a, pcu));
                    f.w_write_float(dst, ops::float_neg(av));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::Not { dst, a } => {
                    charge!();
                    let av = ok!(f.w_read_bool(a, pcu));
                    f.w_write_bool(dst, !av);
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::IntCmp { op, dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_int(a, pcu)), ok!(f.w_read_int(b, pcu)));
                    f.w_write_bool(dst, ops::int_cmp(op, av, bv));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::FloatCmp { op, dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_float(a, pcu)), ok!(f.w_read_float(b, pcu)));
                    f.w_write_bool(dst, ops::float_cmp(op, av, bv));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::BoolEq { ne, dst, a, b } => {
                    charge!();
                    let (av, bv) = (ok!(f.w_read_bool(a, pcu)), ok!(f.w_read_bool(b, pcu)));
                    f.w_write_bool(dst, eq_ne(av == bv, ne));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::Jump { target } => {
                    endb!();
                    pc = target.0 as usize;
                    // The comparison is made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                    if target.0 <= pcu && f.w_fault() {
                        // Integrity check point at a backward jump: no loop runs on after a latched fault.
                        f.pc = pcu as usize;
                        return Err(VmError::HeapIntegrity);
                    }
                    block!();
                    ins = &code[pc];
                }
                // Record field access: register work on the run's heap, kept in this loop so record-heavy code
                // does not leave it per field. Same checks, errors, charge and effects as before (one step).
                CInstr::GetField {
                    dst,
                    src,
                    field_idx,
                } => {
                    charge!();
                    let fid = f.func.0;
                    ok!(get_field(&mut f.plain(), dst, src, field_idx, fid, pcu));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::SetField {
                    target,
                    field_idx,
                    value,
                } => {
                    charge!();
                    let fid = f.func.0;
                    ok!(set_field(
                        &mut f.plain(),
                        target,
                        field_idx,
                        value,
                        fid,
                        pcu,
                        limits
                    ));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::JumpIfFalse { cond, target } => {
                    let c = ok!(f.w_read_bool(cond, pcu));
                    endb!();
                    if c {
                        pc += 1;
                    } else {
                        pc = target.0 as usize;
                        // Integrity check point at a backward jump (only the taken arm can go backward); the comparison is
                        // made on the `u32` pcs (exactly `pc <= pcu as usize`: both are below the code length).
                        if target.0 <= pcu && f.w_fault() {
                            f.pc = pcu as usize;
                            return Err(VmError::HeapIntegrity);
                        }
                    }
                    block!();
                    ins = &code[pc];
                }
                // A direct call without type arguments, or a return, leaves the simple loop with the
                // frame's pc on it and nothing done; whether it can take the integrated path is decided below, after the
                // frame view is released (so the simple loop keeps no extra state live).
                CInstr::Call { .. } => {
                    leave!(HotNext::Call)
                }
                CInstr::CallIndirect { .. } => {
                    leave!(HotNext::CallIndirect)
                }
                // On the window over the whole storage, an eligible proven call or return switches the top frame
                // here, after the integrity check point of a window exit; anything else leaves as before (nothing done).
                CInstr::CallFast {
                    func,
                    nregs,
                    base,
                    argc,
                    dst,
                    residues,
                } => {
                    f.pc = pc;
                    if f.w_fault() {
                        pend!(0);
                        return Err(VmError::HeapIntegrity);
                    }
                    // The view's last use is above (its borrow ends here): the switch builds its own state from the run's
                    // state, and the view is re-derived at the loop head.
                    pend!(0);
                    match switch_call_fast::<METERED>(
                        sw, steps, step_max, limits, func, nregs, base, argc, dst, residues, sv,
                        pcu, 0,
                    )? {
                        None => return Ok((HotNext::CallFast, pc)),
                        Some(cbase) => {
                            pos = (cbase, nregs as usize, 0);
                            continue 'frame;
                        }
                    }
                }
                CInstr::ReturnFast { src, refs } => {
                    f.pc = pc;
                    if f.w_fault() {
                        pend!(0);
                        return Err(VmError::HeapIntegrity);
                    }
                    // The view's last use is above (its borrow ends here): the switch builds its own state from the run's
                    // state, and the view is re-derived at the loop head.
                    pend!(0);
                    match switch_return_fast::<METERED>(sw, steps, step_max, src, refs, sv, pcu, 0)?
                    {
                        None => return Ok((HotNext::ReturnFast, pc)),
                        Some(p) => {
                            pos = p;
                            continue 'frame;
                        }
                    }
                }
                CInstr::Return { .. } if f.w_no_tenv() => {
                    leave!(HotNext::Return)
                }
                // The extension tier runs out of the window (the window's machine code makes no call into it).
                // `GetUpval`
                // runs from the window through the same step function as the extension tier (same charge, counters, pc
                // update and errors), after the same integrity check point as a window exit, without leaving the window.
                // A self call lowered as an extension entry switches here (same checks as `CallFast`).
                CInstr::Ext {
                    label,
                    op,
                    x,
                    a,
                    b,
                    c,
                } if op == crate::ext::SLOT_SELF_CALL && label.is_self_call() => {
                    let func = f.func;
                    f.pc = pc;
                    if f.w_fault() {
                        pend!(0);
                        return Err(VmError::HeapIntegrity);
                    }
                    pend!(0);
                    if METERED {
                        // The fused entry, decided by the callee head's own coverage test. Every switched
                        // self call enters the same function, so the callee's head would test `counter > lim` (the
                        // window's `lim = step_max - M`, M >= the cost of any block, block 0 included) right after the
                        // call's 1 + argc. The arm makes exactly that test after the switch: if it passes, the head is
                        // skipped (the callee's first block fits the budget); if not, the head runs and leaves as
                        // before. No load-time field; the same decision and the same charges.
                        match switch_self_call::<METERED>(
                            sw,
                            steps,
                            step_max,
                            limits,
                            func,
                            a.0,
                            (b.0 & 0xffff) as u16,
                            (b.0 >> 16) as u16,
                            c.0 as u16,
                            x != 0,
                            sv,
                            pcu,
                        )? {
                            None => return Ok((HotNext::Ext, pc)),
                            Some(cbase) if fused_self_call_on() && *steps <= lim => {
                                // The callee's view from the commit (its base and size), at pc 0; the block's start is
                                // the counter (`t + 0`). Exactly what the head derives, without the record reloads.
                                fv = sw.sw_view_at(cbase, a.0 as usize);
                                f = &mut fv;
                                pc = 0;
                                t = *steps;
                                #[cfg(test)]
                                {
                                    PRECHARGED_BLOCKS.with(|c| c.set(c.get() + 1));
                                    FUSED_SELF_CALLS.with(|c| c.set(c.get() + 1));
                                }
                                ins = &code[pc];
                                continue;
                            }
                            Some(cbase) => {
                                #[cfg(test)]
                                HEAD_SELF_CALLS.with(|c| c.set(c.get() + 1));
                                pos = (cbase, a.0 as usize, 0);
                                continue 'frame;
                            }
                        }
                    }
                    match switch_call_fast::<METERED>(
                        sw,
                        steps,
                        step_max,
                        limits,
                        func,
                        a.0,
                        (b.0 & 0xffff) as u16,
                        (b.0 >> 16) as u16,
                        c.0 as u16,
                        x != 0,
                        sv,
                        pcu,
                        0,
                    )? {
                        None => return Ok((HotNext::Ext, pc)),
                        Some(cbase) => {
                            pos = (cbase, a.0 as usize, 0);
                            continue 'frame;
                        }
                    }
                }
                CInstr::Ext { op, .. } if op == crate::ext::SLOT_GET_UPVAL => {
                    f.pc = pc;
                    if f.w_fault() {
                        pend!(0);
                        return Err(VmError::HeapIntegrity);
                    }
                    // The operation itself, without the extension table: the same step charge, then the same
                    // general-dispatch body (`get_upval`), whose errors and pc are those of `ext::step`.
                    let CInstr::Ext { a, b, .. } = *ins else {
                        pend!(0);
                        return Err(VmError::HeapIntegrity);
                    };
                    #[cfg(test)]
                    crate::ext::count_in_window(ins, false);
                    let idx = ok!(u16::try_from(b.0).map_err(|_| VmError::HeapIntegrity));
                    // An open upvalue with a scalar content is read and written in the window (same steps,
                    // same value, same register effect); every other case runs the unchanged general body.
                    let fast = f.w_open_upval_scalar(usize::from(idx));
                    #[cfg(test)]
                    if fast.is_some() {
                        WIN_UPVAL_FAST.with(|c| c.set(c.get() + 1));
                    }
                    match fast {
                        Some(crate::frame::UpScalar::Int(x)) => f.w_write_int(a, x),
                        Some(crate::frame::UpScalar::Float(x)) => f.w_write_float(a, x),
                        Some(crate::frame::UpScalar::Bool(x)) => f.w_write_bool(a, x),
                        None => {
                            let fid = f.func.0;
                            ok!(get_upval(&mut f.plain(), a, idx, fid, pc as u32))
                        }
                    }
                    #[cfg(test)]
                    crate::ext::count_in_window(ins, true);
                    #[cfg(test)]
                    WIN_UPVAL.with(|c| c.set(c.get() + 1));
                    pc += 1;
                    ins = &code[pc];
                }
                CInstr::Ext { .. } => leave!(HotNext::Ext),
                // A load-time-resolved `NewRecord` leaves the window (with the integrity check point of every window exit);
                // the driver charges the same one step as the general dispatch, and its helper decodes the entry and performs
                // the general path's steps (out of line: the arm adds no state to this loop).
                // The driver's NewRec arm, in the loop (same integrity check point, step, pc and errors).
                CInstr::NewRecK { .. } => {
                    f.pc = pc;
                    if f.w_fault() {
                        pend!(0);
                        return Err(VmError::HeapIntegrity);
                    }
                    charge!();
                    ok!(new_record_k(&mut f.plain(), ins, pcu, limits));
                    pc += 1;
                    ins = &code[pc];
                }
                // A fused `Option` match leaves toward its own driver arm (the general dispatch is not involved).
                // The fused `Option` match runs inside the loop (no exit to the driver or
                // the stretch): the `CallNativeT`'s own step, then the unchanged body on the checked view; the body sets
                // the frame's pc (the branch taken, or the failing instruction's pc on an error).
                CInstr::OptMatch { .. } => {
                    pend!(0);
                    xcharge!();
                    #[cfg(test)]
                    WINDOW_OPT_MATCHES.with(|c| c.set(c.get() + 1));
                    f.pc = pc;
                    let fid = f.func.0;
                    // A copy of the counter, written back before the result is used.
                    if METERED {
                        let mut sc = *steps;
                        let r = opt_match_on::<METERED>(
                            &mut f.plain(),
                            &mut sc,
                            limits,
                            code,
                            orig,
                            fid,
                            pc,
                            step_max,
                        );
                        *steps = sc;
                        r?;
                    } else {
                        opt_match_on::<METERED>(
                            &mut f.plain(),
                            steps,
                            limits,
                            code,
                            orig,
                            fid,
                            pc,
                            step_max,
                        )?;
                    }
                    pc = f.pc;
                    block!();
                    ins = &code[pc];
                }
                CInstr::Return { .. } | CInstr::General => leave!(HotNext::General),
            }
        }
    }
}

/// The argument checks of a direct call (window initialized, count, types unless proven by verifier evidence; in shadow
/// mode always compared, a contradiction of evidence being a panic). Returns whether the boundary is proven.
#[inline]
fn check_call_args(
    state: &ExecState,
    verified: &Verified,
    func_id: u32,
    pcu: u32,
    func: FuncIdx,
    base: Reg,
    argc: u16,
) -> Result<bool, VmError> {
    // Every argument register checked initialized, in index order (one window slice).
    state.top().arg_window(base, argc, pcu)?;
    // Positive verifier evidence (experimental): the argument type comparisons of this exact boundary were proven
    // during verification of this module; without evidence they run as before. In shadow mode they always run, and a
    // contradiction of the evidence is a verifier defect that must not be silent.
    let proven = verified.boundary_proven(func_id, pcu);
    // The signature lookup and the arity guard run on every path (evidence covers only the type comparisons).
    let params = verified
        .closed_signature(func)
        .ok_or(VmError::InstanceNotFound {
            func: func_id,
            pc: pcu,
        })?
        .0;
    if params.len() != usize::from(argc) {
        return Err(VmError::InstanceNotFound {
            func: func_id,
            pc: pcu,
        });
    }
    if !proven || shadow() {
        let caller = state.top();
        let window = caller.arg_window(base, argc, pcu)?;
        for (i, (&expected, slot)) in params.iter().zip(window).enumerate() {
            // `params.len() == argc`, checked above; every slot is initialized.
            let crate::value::Slot::Value(v) = slot else {
                unreachable!("arg_window checked every slot initialized")
            };
            let found = v.vty_fast(caller.heap)?;
            if found != expected && !verified.conforms(found, expected) {
                assert!(
                    !proven,
                    "positive evidence contradicted at function {func_id} instruction {pcu} argument {i}: a verifier \
                     defect, or a value that violates the deep-typing trust assumption (an in-crate native or entry \
                     value whose nested contents are ill-typed)"
                );
                return Err(VmError::ArgTypeMismatch {
                    func: func_id,
                    pc: pcu,
                    arg: i as u16,
                    expected,
                    found,
                });
            }
        }
    }
    Ok(proven)
}

/// [`check_call_args`] on a given top frame (the switch window's shadow re-check; shadow builds only). The
/// body is `check_call_args`'s with `state.top()` replaced by `top`.
#[cfg(any(debug_assertions, feature = "shadow-evidence"))]
fn check_call_args_on(
    top: crate::frame::FrameRef<'_>,
    verified: &Verified,
    func_id: u32,
    pcu: u32,
    func: FuncIdx,
    base: Reg,
    argc: u16,
) -> Result<bool, VmError> {
    top.arg_window(base, argc, pcu)?;
    let proven = verified.boundary_proven(func_id, pcu);
    let params = verified
        .closed_signature(func)
        .ok_or(VmError::InstanceNotFound {
            func: func_id,
            pc: pcu,
        })?
        .0;
    if params.len() != usize::from(argc) {
        return Err(VmError::InstanceNotFound {
            func: func_id,
            pc: pcu,
        });
    }
    if !proven || shadow() {
        let window = top.arg_window(base, argc, pcu)?;
        for (i, (&expected, slot)) in params.iter().zip(window).enumerate() {
            let crate::value::Slot::Value(v) = slot else {
                unreachable!("arg_window checked every slot initialized")
            };
            let found = v.vty_fast(top.heap)?;
            if found != expected && !verified.conforms(found, expected) {
                assert!(
                    !proven,
                    "positive evidence contradicted at function {func_id} instruction {pcu} argument {i}"
                );
                return Err(VmError::ArgTypeMismatch {
                    func: func_id,
                    pc: pcu,
                    arg: i as u16,
                    expected,
                    found,
                });
            }
        }
    }
    Ok(proven)
}

/// [`check_return`] on a given top frame (shadow builds only; same body with `state.top()` replaced).
#[cfg(any(debug_assertions, feature = "shadow-evidence"))]
fn check_return_on(
    top: crate::frame::FrameRef<'_>,
    verified: &Verified,
    func_id: u32,
    pcu: u32,
    src: Option<Reg>,
) -> Result<bool, VmError> {
    let found = match src {
        Some(r) => top.read(r, pcu)?.vty_fast(top.heap)?,
        None => ValTy::Unit,
    };
    let proven = verified.boundary_proven(func_id, pcu);
    if !proven || shadow() {
        let expected = verified
            .closed_signature(FuncIdx(func_id))
            .ok_or(VmError::InstanceNotFound {
                func: func_id,
                pc: pcu,
            })?
            .1;
        if found != expected && !verified.conforms(found, expected) {
            assert!(
                !proven,
                "positive evidence contradicted at function {func_id} instruction {pcu} (return)"
            );
            return Err(VmError::ReturnTypeMismatch {
                func: func_id,
                pc: pcu,
                expected,
                found,
            });
        }
    }
    Ok(proven)
}

/// The return checks (result initialized; type unless proven by verifier evidence, always compared in shadow mode).
#[inline]
fn check_return(
    state: &ExecState,
    verified: &Verified,
    func_id: u32,
    pcu: u32,
    src: Option<Reg>,
) -> Result<bool, VmError> {
    // The returned register is read (its initialization is checked) on every path; its type comparison runs unless
    // positive verifier evidence covers this exact return (always in shadow mode).
    let found = match src {
        Some(r) => {
            let f = state.top();
            f.read(r, pcu)?.vty_fast(f.heap)?
        }
        None => ValTy::Unit,
    };
    let proven = verified.boundary_proven(func_id, pcu);
    if !proven || shadow() {
        let expected = verified
            .closed_signature(FuncIdx(func_id))
            .ok_or(VmError::InstanceNotFound {
                func: func_id,
                pc: pcu,
            })?
            .1;
        if found != expected && !verified.conforms(found, expected) {
            assert!(
                !proven,
                "positive evidence contradicted at function {func_id} instruction {pcu} (return): a verifier defect, \
                 or a value that violates the deep-typing trust assumption"
            );
            return Err(VmError::ReturnTypeMismatch {
                func: func_id,
                pc: pcu,
                expected,
                found,
            });
        }
    }
    Ok(proven)
}

/// The integrated call, out of line. `Ok(false)`: not eligible (nothing done).
#[inline]
#[allow(clippy::too_many_arguments)]
fn integrated_call<const METERED: bool>(
    state: &mut ExecState,
    hot: &Hot<'_>,
    func_id: u32,
    code: &[CInstr],
    step_max: u64,
) -> Result<bool, VmError> {
    let Hot {
        verified,
        module,
        limits,
        ..
    } = *hot;
    let pcu = state.stack.last().expect("a running frame").pc as u32;
    let (func, base, argc, dst) = match code[pcu as usize] {
        CInstr::Call {
            func,
            base,
            argc,
            dst,
        } => (func, base, argc, dst),
        CInstr::CallFast {
            func,
            base,
            argc,
            dst,
            ..
        } => (func, Reg(u32::from(base)), argc, Reg(u32::from(dst))),
        _ => unreachable!("the simple loop stops here only at a call"),
    };
    let callee = &module.functions[func.0 as usize];
    if callee.is_generic() {
        return Ok(false);
    }
    // The general path's order: the instruction's step, the argument window's steps, the arguments
    // checked initialized, then typed against the verified signature; the caller's pc advanced; admission.
    if METERED {
        charge_finite(&mut state.steps, step_max, 1)?;
    }
    // The ordinary instance keeps the policy-testing form (it charges nothing): its code is the reference one.
    if METERED {
        charge_finite(&mut state.steps, step_max, u64::from(argc))?;
    } else {
        charge_steps(&mut state.steps, limits, u64::from(argc))?;
    }
    #[cfg_attr(not(test), allow(unused_variables))]
    let proven = check_call_args(state, verified, func_id, pcu, func, base, argc)?;
    #[cfg(test)]
    if proven {
        PROVEN.with(|c| c.set((c.get().0 + 1, c.get().1)));
    }
    state.stack.last_mut().expect("a running frame").pc += 1;
    #[cfg(test)]
    INTEGRATED.with(|c| c.set((c.get().0 + 1, c.get().1)));
    state.enter_call_plain(func, callee.num_registers, dst, base, argc, limits)?;

    Ok(true)
}

/// `CallIndirect` (one implementation, run inside the simple-instruction loop), in the specified order with every step
/// before any count change, argument move or frame push: (1) the callee read (initialized, a
/// function value or closure instance), (2) the charge of `argc + n_targs` (the argument window plus the type
/// environment shared into the new frame), (3) the kind check (a plain value calls a plain function, a closure instance
/// its closure body), (4) the initialization reads of all arguments (index order), (5) the signature lookup, (6) arity,
/// (7) every argument's type (constant-time identity comparisons), (8) the declared signature identity (`sig_id(func)`,
/// or the frozen `instance_sig(func, targs)`; uncharged); then the caller's pc advanced, the callee
/// root duplicated (a root held by the frame, released when it ends), admission and the frame push. The failing
/// instruction's pc is on the frame for every error.
#[inline]
#[allow(clippy::too_many_arguments)]
fn call_indirect<const METERED: bool>(
    state: &mut ExecState,
    hot: &Hot<'_>,
    func_id: u32,
    pc: usize,
    base: Reg,
    argc: u16,
    callee: Reg,
    site_proven: bool,
    step_max: u64,
) -> Result<(), VmError> {
    let Hot {
        verified,
        module,
        limits,
        ..
    } = *hot;
    let pcu = pc as u32;
    let fv = {
        let f = state.top();
        let cv = f.read(callee, pcu)?;
        match cv.callee(f.heap) {
            Some(c) => c,
            None => {
                return Err(VmError::NotCallable {
                    func: func_id,
                    pc: pcu,
                    found: cv.vty(f.heap)?,
                })
            }
        }
    };
    // The ordinary instance keeps the policy-testing form (it charges nothing): its code is the reference one.
    if METERED {
        charge_finite(
            &mut state.steps,
            step_max,
            u64::from(argc) + state.tenvs.n_targs(fv.tenv) as u64,
        )?;
    } else {
        charge_steps(
            &mut state.steps,
            limits,
            u64::from(argc) + state.tenvs.n_targs(fv.tenv) as u64,
        )?;
    }
    let want = if fv.closure {
        FunctionKind::ClosureBody
    } else {
        FunctionKind::Plain
    };
    let target = module
        .functions
        .get(fv.func as usize)
        .filter(|t| t.kind == want)
        .ok_or(VmError::NotCallable {
            func: func_id,
            pc: pcu,
            found: ValTy::Func(fv.sig),
        })?;
    // With positive evidence for this site (argument initialization, arity and types
    // proven against the callee register's static function type), only the value-side checks remain: callability,
    // kind, and the signature identity below. Shadow mode takes the full path.
    #[cfg(test)]
    INDIRECT_SITES.with(|c| {
        let (n, bad, lean) = c.get();
        let disagree = site_proven != verified.boundary_proven(func_id, pcu);
        c.set((n + u64::from(site_proven), bad + u64::from(disagree), lean));
    });
    let proven = site_proven && !shadow();
    if !proven {
        let caller = state.top();
        let window = caller.arg_window(base, argc, pcu)?;
        let (eparams, _) = verified
            .func_type(fv.sig)
            .ok_or(VmError::InstanceNotFound {
                func: func_id,
                pc: pcu,
            })?;
        if eparams.len() != usize::from(argc) {
            return Err(VmError::NotCallable {
                func: func_id,
                pc: pcu,
                found: ValTy::Func(fv.sig),
            });
        }
        for (i, (expected, slot)) in eparams.iter().zip(window).enumerate() {
            let crate::value::Slot::Value(v) = slot else {
                unreachable!("arg_window checked every slot initialized")
            };
            let found = v.vty_fast(caller.heap)?;
            if found != *expected && !verified.conforms(found, *expected) {
                return Err(VmError::ArgTypeMismatch {
                    func: func_id,
                    pc: pcu,
                    arg: i as u16,
                    expected: *expected,
                    found,
                });
            }
        }
    }
    let declared = match state.tenvs.get(fv.tenv) {
        None => verified.sig_id(FuncIdx(fv.func)),
        Some(env) => verified.instance_sig(FuncIdx(fv.func), env),
    };
    if declared != Some(fv.sig) {
        return Err(VmError::NotCallable {
            func: func_id,
            pc: pcu,
            found: ValTy::Func(fv.sig),
        });
    }
    if proven && state.tenvs.get(fv.tenv).is_none() && callee.0 < base.0 {
        if target.num_registers > limits.max_frame_registers {
            return Err(VmError::FrameTooLarge {
                func: fv.func,
                requested: target.num_registers,
                max: limits.max_frame_registers,
            });
        }
        state.stack.last_mut().expect("a running frame").pc = pc + 1;
        if state.fast_enter_borrowing(
            FuncIdx(fv.func),
            target.num_registers,
            base,
            argc,
            callee,
            limits,
        )? {
            #[cfg(test)]
            INDIRECT_SITES.with(|c| c.set((c.get().0, c.get().1, c.get().2 + 1)));
            return Ok(());
        }
        state.stack.last_mut().expect("a running frame").pc = pc;
    }
    let tenv = state.tenvs.get(fv.tenv).cloned();
    state.stack.last_mut().expect("a running frame").pc = pc + 1;
    // A callee register below the argument window is borrowed by the activation (no count change, no
    // auxiliary entry); otherwise the activation holds an owned duplicate, released when it ends.
    if tenv.is_none()
        && state.enter_call_borrowing(
            FuncIdx(fv.func),
            target.num_registers,
            base,
            argc,
            pcu,
            callee,
            limits,
        )?
    {
        return Ok(());
    }
    let callee_ref = state.top_mut().dup_reg(callee, pcu)?;
    state.enter_call(
        FuncIdx(fv.func),
        target.num_registers,
        base,
        base,
        argc,
        pcu,
        tenv,
        Some(callee_ref),
        limits,
    )
}

/// The integrated return, out of line. `Ok(false)`: not eligible (nothing done).
#[inline]
fn integrated_return<const METERED: bool>(
    state: &mut ExecState,
    hot: &Hot<'_>,
    func_id: u32,
    code: &[CInstr],
    step_max: u64,
) -> Result<bool, VmError> {
    let Hot {
        verified, module, ..
    } = *hot;
    let pcu = state.stack.last().expect("a running frame").pc as u32;
    let (CInstr::Return { src } | CInstr::ReturnFast { src, .. }) = code[pcu as usize] else {
        unreachable!("the simple loop stops here only at a return");
    };
    // The entry frame's return ends the run, a cleanup frame's return goes to the cleanup machinery, and a
    // generic function's return type is resolved per activation: all three take the general path.
    if state.depth() < 2
        || !matches!(state.top().kind(), FrameKind::Ordinary)
        || module.functions[func_id as usize].is_generic()
    {
        return Ok(false);
    }
    if METERED {
        charge_finite(&mut state.steps, step_max, 1)?;
    }
    #[cfg_attr(not(test), allow(unused_variables))]
    let proven = check_return(state, verified, func_id, pcu, src)?;
    #[cfg(test)]
    if proven {
        PROVEN.with(|c| c.set((c.get().0, c.get().1 + 1)));
    }
    // Defense in depth, kept deliberately: the verifier's cleanup-shape analysis rejects any `Return` reachable with a
    // non-empty cleanup shape (`VerifyError::CleanupPendingAtReturn`), so verified code never reaches this error — which
    // is why mutation testing cannot kill its removal (no test of verified code can observe it). It guards the frame's
    // cleanup invariant against a verifier defect, exactly as the general `Return` arm does.
    if state.cleanups.len() > state.cleanup_base_at(state.stack.len() - 1) {
        return Err(VmError::CleanupStructure {
            func: func_id,
            pc: pcu,
            what: "return with registered cleanup entries",
        });
    }
    #[cfg(test)]
    INTEGRATED.with(|c| c.set((c.get().0, c.get().1 + 1)));
    state.return_to_caller(src);

    Ok(true)
}

/// Why the instruction loop stopped without an error (every other instruction continues inside the loop).
enum Flow {
    /// The entry function returned this value.
    Done(Value),
    /// A cleanup run while unwinding returned this value.
    UnwindReturned(Value),
}

/// One level of unwinding: where its detached entries start in the unwinding's pending store (they are run last
/// first), and the lowest frame index it may pop (inclusive). The outermost level has floor 0; a panic inside a cleanup
/// run while unwinding nests a level whose floor is that cleanup's own frame (see [`Unwind::nest`]).
struct Level {
    /// Index in [`Unwind::pending`] of this level's first detached entry; the entries from there up to the next
    /// level's `base` (or the end) are this level's.
    base: usize,
    floor: usize,
}

/// The state of an unwinding: its report, its levels and their detached entries.
///
/// Only the top level ever detaches, runs or discards entries, and an enclosing level resumes only when every level
/// above it is done, so the levels' pending entries form one stack: each level owns a contiguous run of `pending`,
/// starting at its `base`. Every pending entry is live (counted in `max_cleanup_entries`), so `pending` never holds
/// more than `max_cleanup_entries` entries, and its capacity — which, like any vector's, keeps its historical peak and
/// grows geometrically — is at most twice the peak of live entries. A level is nested only above a level that still has
/// pending entries, so there are at most `live entries + 1` levels.
struct Unwind {
    report: PanicReport,
    levels: Vec<Level>,
    /// Detached entries of every level, each with the function and position of the frame that registered it (for
    /// attribution).
    pending: Vec<(CleanupEntry, u32, u32)>,
}

impl Unwind {
    /// The cleanup entries still pending (teardown releases them).
    fn into_pending(self) -> Vec<CleanupEntry> {
        self.pending.into_iter().map(|(e, _, _)| e).collect()
    }

    fn new(primary: VmError, context: Option<Rc<ErrorObj>>) -> Self {
        Unwind {
            report: PanicReport {
                primary,
                context,
                secondaries: Vec::new(),
                omitted: 0,
                terminated_by: None,
            },
            levels: vec![Level { base: 0, floor: 0 }],
            pending: Vec::new(),
        }
    }

    /// The top level (the outermost is never removed).
    fn top(&self) -> &Level {
        self.levels
            .last()
            .expect("the outermost level is never removed")
    }

    /// Whether the top level has a pending entry.
    fn top_has_pending(&self) -> bool {
        self.pending.len() > self.top().base
    }

    /// A panic inside a cleanup run while unwinding, in the cleanup frame at index `floor`: that cleanup's own frames
    /// (from `floor`, inclusive) must be unwound before the current level continues. When the current level still has
    /// pending entries, a nested level with that floor does it. When it has none, its next steps are exactly the
    /// nested level's — pop the frames from the top down to `floor`, running each one's entries — followed by its own
    /// remaining frames below `floor` (its floor is at most `floor`, since the cleanup it ran sits at or above it), so
    /// it continues itself and no level is added.
    fn nest(&mut self, floor: usize) {
        if self.top_has_pending() {
            let base = self.pending.len();
            self.levels.push(Level { base, floor });
        }
        #[cfg(test)]
        note_unwind_peaks(self);
    }

    /// Records a secondary failure, or counts it once `max_report_secondaries` are stored (checked before storing).
    fn record(&mut self, s: Secondary, limits: &Limits) {
        if (self.report.secondaries.len() as u64) < u64::from(limits.max_report_secondaries) {
            self.report.secondaries.push(s);
        } else {
            self.report.omitted = self.report.omitted.saturating_add(1);
        }
    }

    /// The run's failure: the primary alone when nothing else was recorded, otherwise the whole report.
    /// The run's final error. Pending cleanup entries that never ran are released through the heap.
    fn finish(self, terminated_by: Option<VmError>, heap: &mut Heap) -> VmError {
        for (entry, _, _) in self.pending {
            entry.release(heap);
        }
        let mut r = self.report;
        r.terminated_by = terminated_by;
        if r.context.is_none()
            && r.secondaries.is_empty()
            && r.omitted == 0
            && r.terminated_by.is_none()
        {
            r.primary
        } else {
            VmError::Panicked(Box::new(r))
        }
    }
}

// Test instrumentation: the peaks, over the thread's unwindings since the last reset, of the number of levels, the
// pending store's length, its capacity, and the excess of levels over pending entries at the same moment.
#[cfg(test)]
thread_local! {
    pub(crate) static UNWIND_PEAKS: std::cell::Cell<(usize, usize, usize, usize)> =
        const { std::cell::Cell::new((0, 0, 0, 0)) };
}

#[cfg(test)]
fn note_unwind_peaks(u: &Unwind) {
    UNWIND_PEAKS.with(|c| {
        let (l, n, cap, excess) = c.get();
        c.set((
            l.max(u.levels.len()),
            n.max(u.pending.len()),
            cap.max(u.pending.capacity()),
            excess.max(u.levels.len().saturating_sub(u.pending.len())),
        ));
    });
}

/// The outcome of advancing an unwinding.
enum Drive {
    /// A cleanup closure was invoked: execution continues in its frame.
    Invoked,
    /// Every frame was popped and every entry ran: the run ends with the report.
    Finished,
}

/// The error of a fallible cleanup's result (`Err(e)` of the intrinsic `Result`), if it failed.
fn cleanup_error(v: &Value, heap: &Heap) -> Option<Rc<ErrorObj>> {
    match v.as_composite(heap) {
        Some((_, 1, fields)) => fields.first()?.as_error(heap),
        _ => None,
    }
}

/// Advances an unwinding: runs the top level's pending entries last first (a disposal synchronously; a closure by
/// pushing its frame and returning [`Drive::Invoked`]); when none is pending, pops the top frame if the level owns it
/// — popping it first, then detaching its cleanup segment into the level (one step per entry, charged before the
/// move); when the level owns no frame, closes a nested level, or reports [`Drive::Finished`]. A disposal's failure is
/// recorded; a resource-limit or integrity failure is returned (it ends the run).
#[allow(clippy::too_many_arguments)]
fn drive_unwind(
    u: &mut Unwind,
    state: &mut ExecState,
    host: &NativeHost,
    verified: &Verified,
    module: &BytecodeModule,
    instances: &[ClosedEntry],
    out: &mut dyn Write,
    limits: &Limits,
) -> Result<Drive, VmError> {
    loop {
        // One step is charged per pending entry, before it is popped, so that a refused charge leaves the entry pending
        // (released by `Unwind::finish`) instead of dropping its reference. The observable outcome is unchanged.
        if u.top_has_pending() {
            charge_steps(&mut state.steps, limits, 1)?;
        }
        let next = if u.top_has_pending() {
            u.pending.pop()
        } else {
            None
        };
        if let Some((entry, func, pc)) = next {
            // Integrity check point before running any further cleanup: after a latched fault no
            // cleanup closure or disposer runs; the entry stays pending and is released by `Unwind::finish`.
            if state.heap.fault() {
                u.pending.push((entry, func, pc));
                return Err(VmError::HeapIntegrity);
            }
            match entry {
                CleanupEntry::Closure(fv) => {
                    invoke_cleanup_closure(
                        module,
                        state,
                        fv,
                        FrameKind::CleanupUnwind,
                        Reg(0),
                        func,
                        pc,
                        limits,
                    )?;
                    return Ok(Drive::Invoked);
                }
                CleanupEntry::Dispose {
                    handle,
                    disposer,
                    fallible,
                } => {
                    let r = dispose_handle(
                        host, verified, module, instances, state, out, limits, handle, disposer,
                        func, pc,
                    );
                    state.live_entries = state.live_entries.saturating_sub(1);
                    match r {
                        Ok(v) => {
                            if fallible {
                                if let Some(e) = cleanup_error(&v, &state.heap) {
                                    u.record(Secondary::CleanupError(e), limits);
                                }
                            }
                            v.release(&mut state.heap);
                        }
                        Err(e) if e.class() == TerminationClass::ControlledPanic => {
                            u.record(Secondary::Panic(e), limits);
                        }
                        Err(e) => return Err(e),
                    }
                }
            }
            continue;
        }
        let floor = u.top().floor;
        if let Some(top) = state.stack.len().checked_sub(1).filter(|&t| t >= floor) {
            let base = state.cleanup_base_at(top);
            let n = state.cleanups.len().saturating_sub(base);
            charge_steps(&mut state.steps, limits, n as u64)?;
            let was_cleanup = !matches!(state.kind_at(top), FrameKind::Ordinary);
            let popped = state.pop().expect("the top frame exists");
            if was_cleanup {
                // The cleanup whose body was running when the panic happened has completed (failed).
                state.live_entries = state.live_entries.saturating_sub(1);
            }
            let (func, pc) = (popped.func.0, popped.pc as u32);
            // Its registers were released by the pop, before its cleanups run. The frame's segment moves (in order,
            // without an intermediate vector) to the top level's pending entries.
            u.pending
                .extend(state.cleanups.drain(base..).map(|e| (e, func, pc)));
            #[cfg(test)]
            note_unwind_peaks(u);
            continue;
        }
        if u.levels.len() > 1 {
            u.levels.pop();
            continue;
        }
        return Ok(Drive::Finished);
    }
}

/// Charges `n` execution steps under the run's step policy, before the work they account for. Finite mode: checked
/// addition — a charge that would pass the budget (or overflow the counter) is `StepBudgetExceeded`; never a saturated
/// or renewed budget. Ordinary mode: nothing is counted. Every charge is this function or [`charge_finite`] below it.
#[inline]
pub(crate) fn charge_steps(steps: &mut u64, limits: &Limits, n: u64) -> Result<(), VmError> {
    if let StepPolicy::Finite(budget) = limits.steps {
        charge_finite(steps, budget.get(), n)?;
    }
    Ok(())
}

/// The one step-charge arithmetic and the only writer of the counter: `n` steps against the finite budget `max`
/// (checked addition; the counter is stored before the comparison; a charge that passes the budget or overflows is
/// `StepBudgetExceeded`). Called directly only by code that exists under a finite policy alone (the metered instance,
/// with the budget it received where the mode was selected); everything else goes through [`charge_steps`].
#[inline(always)]
pub(crate) fn charge_finite(steps: &mut u64, max: u64, n: u64) -> Result<(), VmError> {
    // Fast path: with the counter at or below the budget and `n` within the remaining room, the sum neither
    // overflows nor passes the budget, so the general form below would store it and succeed. Same result for every
    // input; for a constant `n == 1` this is one comparison instead of an overflow test plus a budget test.
    let s = *steps;
    if s <= max && n <= max - s {
        *steps = s + n;
        return Ok(());
    }
    charge_finite_general(steps, max, n)
}

#[inline(always)]
fn charge_finite_general(steps: &mut u64, max: u64, n: u64) -> Result<(), VmError> {
    match steps.checked_add(n) {
        Some(total) => {
            *steps = total;
            if total > max {
                return Err(VmError::StepBudgetExceeded { max });
            }
            Ok(())
        }
        None => Err(VmError::StepBudgetExceeded { max }),
    }
}

/// The steps a finite budget still allows (`None` in ordinary mode, where no step budget caps any work).
fn step_room(steps: u64, limits: &Limits) -> Option<u64> {
    match limits.steps {
        StepPolicy::Ordinary => None,
        StepPolicy::Finite(budget) => Some(budget.get().saturating_sub(steps)),
    }
}

/// The finite budget, for reporting its exhaustion. Only finite charges can exhaust it; in ordinary mode no step
/// charge fails, so the `0` returned there is never reported.
fn step_budget_max(limits: &Limits) -> u64 {
    match limits.steps {
        StepPolicy::Ordinary => 0,
        StepPolicy::Finite(budget) => budget.get(),
    }
}

/// Invokes a removed cleanup closure entry: a zero-argument call of its instance (the type arguments it was created
/// with charged first), in a frame of the given kind whose result goes to `dst` (normal path) or to the report
/// (unwinding).
#[allow(clippy::too_many_arguments)]
fn invoke_cleanup_closure(
    module: &BytecodeModule,
    state: &mut ExecState,
    clo: Value,
    kind: FrameKind,
    dst: Reg,
    func_id: u32,
    pcu: u32,
    limits: &Limits,
) -> Result<(), VmError> {
    // The removed entry's closure reference is owned here: every exit below either moves it into the new frame (its
    // callee root) or releases it.
    let Some(fv) = clo.callee(&state.heap) else {
        clo.release(&mut state.heap);
        return Err(VmError::HeapIntegrity);
    };
    if let Err(e) = charge_steps(
        &mut state.steps,
        limits,
        state.tenvs.n_targs(fv.tenv) as u64,
    ) {
        clo.release(&mut state.heap);
        return Err(e);
    }
    let target = match module
        .functions
        .get(fv.func as usize)
        .filter(|t| t.kind == FunctionKind::ClosureBody && t.params_ty.is_empty())
    {
        Some(t) => t,
        None => {
            clo.release(&mut state.heap);
            return Err(VmError::CleanupStructure {
                func: func_id,
                pc: pcu,
                what: "cleanup entry is not a zero-parameter closure body",
            });
        }
    };
    let tenv = state.tenvs.get(fv.tenv).cloned();
    state.push_frame(
        FuncIdx(fv.func),
        target.num_registers,
        dst,
        std::iter::empty(),
        tenv,
        Some(clo),
        kind,
        limits,
    )
}

/// Argument windows up to this width are lent to a typed native without duplication (see `call_native_typed`).
const LENT_ARGS: usize = 4;

/// Executes `CallNativeT` (out of line from the general dispatch): as `CallNative` (argument window charged first),
/// with the return type the site declares, resolved for this activation (metered when open). A window of at most
/// [`LENT_ARGS`] registers is lent to the native (moved out and back, no count changes); a wider one is duplicated.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn call_native_typed(
    host: &NativeHost,
    verified: &Verified,
    module: &BytecodeModule,
    instances: &[ClosedEntry],
    resolver: &TypeResolver,
    state: &mut ExecState,
    out: &mut dyn Write,
    limits: &Limits,
    native: u32,
    base: Reg,
    argc: u16,
    dst: Reg,
    ret: TypeRef,
    func_id: u32,
    pcu: u32,
) -> Result<(), VmError> {
    charge_steps(&mut state.steps, limits, u64::from(argc))?;
    let declared = match ret {
        TypeRef::Instance(i) => arg_ty(&ClosedArg::Ref(i), resolver, func_id, pcu)?,
        TypeRef::Open(e) => {
            let te = module
                .functions
                .get(func_id as usize)
                .and_then(|f| f.type_exprs.get(e as usize))
                .ok_or(VmError::CompositeRuntime {
                    func: func_id,
                    pc: pcu,
                    what: "open-TypeExpr index out of range",
                })?;
            let (tenv, steps) = state.top_tenv_and_steps();
            let mut meter = ResolveMeter::new(func_id, pcu);
            let a = resolve_arg(te, tenv, resolver, &mut meter, steps, limits)?;
            arg_ty(&a, resolver, func_id, pcu)?
        }
    };
    let _ = verified;
    #[cfg(test)]
    test_hooks::stale_arg_before_native(state, base, argc);
    let result = if usize::from(argc) <= LENT_ARGS && host.is_leaf(native) {
        // The argument window is lent to the native, which is a leaf by contract (it cannot run program code, change
        // the frame stack, suspend or re-enter the VM, so nothing can observe the registers while they are empty): its
        // values are moved out of the registers into a fixed array and
        // moved back after the call, on success and on failure alike. No reference count changes and no allocation;
        // the registers own the arguments throughout (a native cannot observe or change registers).
        let mut lent: [Value; LENT_ARGS] = [Value::Unit, Value::Unit, Value::Unit, Value::Unit];
        let n = usize::from(argc);
        {
            let mut f = top(state);
            // Every check a duplication would make happens first; only then are the registers taken (infallibly), so
            // a refused window leaves every register as it was.
            f.check_window(base, u32::from(argc), pcu)?;
            for (i, slot) in lent.iter_mut().enumerate().take(n) {
                *slot = f.take_checked(Reg(base.0 + i as u32));
            }
        }
        #[cfg(test)]
        test_hooks::count_lent();
        let result = call_native_with_ret(
            host,
            module,
            instances,
            state,
            out,
            limits,
            native,
            &lent[..n],
            func_id,
            pcu,
            None,
            declared,
        );
        let mut f = top(state);
        for (j, v) in lent.iter_mut().enumerate().take(n) {
            f.put_back(Reg(base.0 + j as u32), std::mem::replace(v, Value::Unit));
        }
        result
    } else {
        let mut argvals: Vec<Value> = Vec::with_capacity(argc as usize);
        {
            let mut f = top(state);
            for i in 0..u32::from(argc) {
                match f.dup_reg(Reg(base.0 + i), pcu) {
                    Ok(v) => argvals.push(v),
                    Err(e) => {
                        for v in argvals {
                            v.release(f.heap);
                        }
                        return Err(e);
                    }
                }
            }
        }
        let result = call_native_with_ret(
            host, module, instances, state, out, limits, native, &argvals, func_id, pcu, None,
            declared,
        );
        for v in argvals {
            v.release(&mut state.heap);
        }
        result
    };
    let result = result?;
    let mut f = top(state);
    f.write(dst, result);
    f.pc += 1;
    Ok(())
}

/// The collection kind a `CollNew` type operand names: a closed collection entry, or an open expression resolved
/// under this activation's type environment (metered like any open construction).
#[inline(never)]
fn collection_type(
    verified: &pura_bytecode::Verified,
    resolver: &TypeResolver,
    state: &mut ExecState,
    ty: TypeRef,
    func_id: u32,
    pc: u32,
    limits: &Limits,
) -> Result<pura_bytecode::CollCtor, VmError> {
    let id = match ty {
        TypeRef::Instance(i) => i,
        TypeRef::Open(e) => {
            let te = verified
                .module()
                .functions
                .get(func_id as usize)
                .and_then(|f| f.type_exprs.get(e as usize))
                .ok_or(VmError::CompositeRuntime {
                    func: func_id,
                    pc,
                    what: "open-TypeExpr index out of range",
                })?;
            let (tenv, steps) = state.top_tenv_and_steps();
            let mut meter = ResolveMeter::new(func_id, pc);
            match resolve_arg(te, tenv, resolver, &mut meter, steps, limits)? {
                ClosedArg::Ref(id) => id,
                ClosedArg::Prim(_) => return Err(VmError::HeapIntegrity),
            }
        }
    };
    match verified.coll_ctor(id) {
        Some(c) if c.is_collection() => Ok(c),
        _ => Err(VmError::HeapIntegrity),
    }
}

/// The `TypeInstanceId` a construction operand names: a frozen instance directly, or the lookup of the
/// function's open expression under the current activation's environment (one L13 site, also charged to
/// a finite step budget). The result must be a composite instance.
#[allow(clippy::too_many_arguments)]
fn construction_type(
    module: &pura_bytecode::BytecodeModule,
    resolver: &TypeResolver,
    state: &mut ExecState,
    ty: TypeRef,
    func_id: u32,
    pc: u32,
    limits: &Limits,
) -> Result<u32, VmError> {
    match ty {
        TypeRef::Instance(i) => Ok(i),
        TypeRef::Open(e) => {
            let te = module
                .functions
                .get(func_id as usize)
                .and_then(|f| f.type_exprs.get(e as usize))
                .ok_or(VmError::CompositeRuntime {
                    func: func_id,
                    pc,
                    what: "open-TypeExpr index out of range",
                })?;
            let (tenv, steps) = state.top_tenv_and_steps();
            let mut meter = ResolveMeter::new(func_id, pc);
            let arg = resolve_arg(te, tenv, resolver, &mut meter, steps, limits)?;
            match resolver.arg_ty(&arg) {
                Some(ValTy::Composite(id)) => Ok(id),
                _ => Err(VmError::CompositeRuntime {
                    func: func_id,
                    pc,
                    what: "open construction does not name a composite type",
                }),
            }
        }
    }
}

/// The running frame and the step counter (used under a finite step policy), borrowed together (same invariant as [`top`]).
/// Calls native `idx` with `args` through the host, in a context carrying the native's return type resolved for this
/// module, the run's handle table, the limits and the step counter (v6). A missing implementation or an unresolved
/// return type is a controlled error, never a silent success.
#[allow(clippy::too_many_arguments)]
fn call_native(
    host: &NativeHost,
    verified: &Verified,
    module: &BytecodeModule,
    instances: &[ClosedEntry],
    state: &mut ExecState,
    out: &mut dyn Write,
    limits: &Limits,
    idx: u32,
    args: &[Value],
    func_id: u32,
    pcu: u32,
    disposing: Option<&mut Option<Box<dyn std::any::Any>>>,
) -> Result<Value, VmError> {
    let ret = verified
        .native_ret(idx as usize)
        .ok_or(VmError::NativeNotFound {
            func: func_id,
            pc: pcu,
            native: idx,
        })?;
    call_native_with_ret(
        host, module, instances, state, out, limits, idx, args, func_id, pcu, disposing, ret,
    )
}

/// [`call_native`] with the return contract already known: an ordinary native's registered return resolved for this
/// module, or a typed native call's declared return (verified against the native's parametric signature). Kept as
/// one body shared by both, with `call_native`'s signature unchanged (its call sites are on the native-call path of
/// every program).
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn call_native_with_ret(
    host: &NativeHost,
    module: &BytecodeModule,
    instances: &[ClosedEntry],
    state: &mut ExecState,
    out: &mut dyn Write,
    limits: &Limits,
    idx: u32,
    args: &[Value],
    func_id: u32,
    pcu: u32,
    disposing: Option<&mut Option<Box<dyn std::any::Any>>>,
    ret: ValTy,
) -> Result<Value, VmError> {
    // Integrity check point before any native effect: output, OS effects, disposal.
    if state.heap.fault() {
        return Err(VmError::HeapIntegrity);
    }
    let ExecState {
        handles,
        steps,
        heap,
        ..
    } = state;
    let mut ctx = NativeCtx::new(
        &module.type_defs,
        instances,
        out,
        ret,
        handles,
        limits,
        steps,
        disposing,
        heap,
    );
    match host.call(idx as usize, args, &mut ctx) {
        None => Err(VmError::NativeNotFound {
            func: func_id,
            pc: pcu,
            native: idx,
        }),
        Some(Err(fail)) => Err(native_fail_to_vm(fail, func_id, pcu, limits)),
        Some(Ok(v)) => {
            #[cfg(test)]
            test_hooks::after_native(state);
            Ok(v)
        }
    }
}

/// Disposes `handle` through `disposer` — the single path of every disposal (a direct disposer call, a registered
/// disposal entry, a disposal while unwinding). First, `disposer` must be exactly the registered disposer of the
/// handle's own type; otherwise nothing is released, transferred or called (`NativeArgumentContract`). Then the VM
/// releases the handle's slot (so the handle is stale for every later use or disposal) and calls the disposer with the
/// released state. A stale handle releases nothing: the disposer is called without a state and reports success without
/// reaching any resource.
#[allow(clippy::too_many_arguments)]
pub(crate) fn dispose_handle(
    host: &NativeHost,
    verified: &Verified,
    module: &BytecodeModule,
    instances: &[ClosedEntry],
    state: &mut ExecState,
    out: &mut dyn Write,
    limits: &Limits,
    handle: crate::resources::Handle,
    disposer: u32,
    func_id: u32,
    pcu: u32,
) -> Result<Value, VmError> {
    // The native must be exactly the registered disposer of the handle's own type. Otherwise nothing is released,
    // transferred or called: a controlled integrity failure. Defense in depth: no execution reaches it through the
    // verified route — the verifier admits a handle only for a native parameter of exactly its type and a disposal entry
    // only for its own handle type, and execution refuses a host whose catalog differs from the verified registry
    // (`NativeRegistryMismatch`).
    // Integrity check point before the handle slot is released: no resource state is taken after a
    // latched fault.
    if state.heap.fault() {
        return Err(VmError::HeapIntegrity);
    }
    if host.handle_type(handle.ty).map(|t| t.disposer) != Some(disposer) {
        return Err(VmError::NativeArgumentContract {
            func: func_id,
            pc: pcu,
        });
    }
    let mut released = state.handles.release(handle).ok();
    call_native(
        host,
        verified,
        module,
        instances,
        state,
        out,
        limits,
        disposer,
        &[Value::Handle(handle)],
        func_id,
        pcu,
        Some(&mut released),
    )
}

/// Builds a new closure instance of the closure body `func` (shared by `MakeClosure` and `CleanupPushClosure`):
/// charges `n_caps + n_targs` steps first, resolves a generic body's type arguments in the current environment (L13)
/// and looks its signature identity up (never created), then copies the capture operands.
#[allow(clippy::too_many_arguments)]
fn build_closure(
    verified: &Verified,
    module: &BytecodeModule,
    resolver: &TypeResolver,
    state: &mut ExecState,
    func: FuncIdx,
    targs: &[TypeExpr],
    caps: &[Reg],
    func_id: u32,
    pcu: u32,
    limits: &Limits,
) -> Result<Value, VmError> {
    // `1 + n_caps + n_targs` steps (the base step is already charged), checked before any work.
    charge_steps(
        &mut state.steps,
        limits,
        caps.len() as u64 + targs.len() as u64,
    )?;
    let body = module
        .functions
        .get(func.0 as usize)
        .expect("verified: make-closure target in range");
    if body.kind != FunctionKind::ClosureBody {
        return Err(VmError::NotCallable {
            func: func_id,
            pc: pcu,
            found: ValTy::Unit,
        });
    }
    // A generic closure body's type arguments are resolved once, at creation, in the current environment
    // (L13, charged to a finite step budget); they become the closure's stored environment, shared by
    // every activation of the instance. Its signature identity `Sig(b, σ)` was interned by verification
    // and is only looked up (an absent identity fails closed).
    let (sig, tenv) = if targs.is_empty() {
        let sig = verified.sig_id(func).ok_or(VmError::InstanceNotFound {
            func: func_id,
            pc: pcu,
        })?;
        (sig, None)
    } else {
        let mut meter = ResolveMeter::new(func_id, pcu);
        let (caller_tenv, steps) = state.top_tenv_and_steps();
        let mut env = Vec::with_capacity(targs.len());
        for t in targs {
            env.push(resolve_arg(
                t,
                caller_tenv,
                resolver,
                &mut meter,
                steps,
                limits,
            )?);
        }
        let sig = verified
            .instance_sig(func, &env)
            .ok_or(VmError::InstanceNotFound {
                func: func_id,
                pc: pcu,
            })?;
        (sig, Some(Rc::new(env)))
    };
    let tenv = state
        .tenvs
        .intern(tenv.as_ref())
        .map_err(|e| VmError::from_heap(e, limits))?;
    // The captured values, new owned references to definitely initialized registers (verified), in slot order.
    let captured = top(state).dup_regs(caps, pcu)?;
    // Every evaluation allocates a new instance, including the zero-capture case (a closure instance is always a
    // distinct object, so "is a closure object" holds for every instance).
    alloc_or_release(
        &mut state.heap,
        HObj::Closure {
            func: func.0,
            sig,
            tenv,
            caps: captured,
        },
    )
    .map_err(|e| VmError::from_heap(e, limits))
}

/// Registers a cleanup entry for the current frame (v6), after checking `max_cleanup_entries` — before anything is
/// allocated.
fn register_cleanup(
    state: &mut ExecState,
    entry: CleanupEntry,
    limits: &Limits,
) -> Result<(), VmError> {
    // A refused registration releases the entry (it owns a closure reference), so nothing is lost.
    if let Err(e) = check_cleanup_capacity(state, limits) {
        entry.release(&mut state.heap);
        return Err(e);
    }
    state.live_entries += 1;
    state.cleanups.push(entry);
    Ok(())
}

/// `max_cleanup_entries` bounds the live entries of the whole execution (registered or running), checked before an
/// entry — or anything it holds — is allocated.
fn check_cleanup_capacity(state: &ExecState, limits: &Limits) -> Result<(), VmError> {
    if state.live_entries >= u64::from(limits.max_cleanup_entries) {
        return Err(VmError::CleanupEntriesExceeded {
            max: limits.max_cleanup_entries,
        });
    }
    Ok(())
}

/// `GetUpval` (format v9; general dispatch, out of line): a copy of the content of the active closure's upvalue `idx`.
/// Not a simple-loop arm: new arms there were measured to change the loop's code generation (more instructions on
/// unrelated scalar workloads).
#[inline(never)]
pub(crate) fn get_upval(
    f: &mut crate::frame::FrameMut<'_>,
    dst: Reg,
    idx: u16,
    func_id: u32,
    pcu: u32,
) -> Result<(), VmError> {
    let Some(v) = f.upval_get(usize::from(idx))? else {
        return Err(VmError::TypeError {
            func: func_id,
            pc: pcu,
            expected: ValTy::Cell,
            found: ValTy::Unit,
        });
    };
    f.write(dst, v);
    Ok(())
}

/// `SetUpval` (format v9; general dispatch, out of line): replaces the content of the active closure's upvalue `idx`
/// with a copy of `src`.
#[inline(never)]
pub(crate) fn set_upval(
    f: &mut crate::frame::FrameMut<'_>,
    idx: u16,
    src: Reg,
    func_id: u32,
    pcu: u32,
) -> Result<(), VmError> {
    let v = f.dup_reg(src, pcu)?;
    if let Err(v) = f.upval_set(usize::from(idx), v)? {
        v.release(f.heap);
        return Err(VmError::TypeError {
            func: func_id,
            pc: pcu,
            expected: ValTy::Cell,
            found: ValTy::Unit,
        });
    }
    Ok(())
}

/// `GetField` (out of line: keeps the simple loop's register allocation independent of the field paths).
#[inline(never)]
fn get_field(
    f: &mut crate::frame::FrameMut<'_>,
    dst: Reg,
    src: Reg,
    field_idx: u16,
    func_id: u32,
    pcu: u32,
) -> Result<(), VmError> {
    match f.dup_field_of(src, field_idx as usize, pcu)? {
        Ok(v) => {
            f.write(dst, v);
            Ok(())
        }
        Err(non_composite) => Err(field_error(
            func_id,
            pcu,
            non_composite,
            "GetField on a non-composite",
        )),
    }
}

/// A load-time specialized `CallNativeT` of a collection member with an inline result (the extension tier's member family), out of line
/// (as `get_field`). The same sequence as `call_native_typed` → `call_native_with_ret` → `NativeHost::call` for such a
/// site: the argument steps; the return-type resolution step (`resolve`, one node: the resolve-work limit, then one
/// step); the arguments read (an uninitialized register faults); the integrity check point before any native effect;
/// the member's single implementation; the return-type check; the result written to `dst`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn member_call(
    cx: &mut crate::ext::OpCtx<'_, '_>,
    member: u8,
    argc: u8,
    resolve: u8,
    base: Reg,
    dst: Reg,
) -> Result<(), VmError> {
    let (f, steps, limits, func_id, pcu) = (&mut *cx.f, &mut *cx.steps, cx.limits, cx.func, cx.pc);
    charge_steps(steps, limits, u64::from(argc))?;
    if resolve != 0 {
        if limits.max_resolve_work < 1 {
            return Err(VmError::ResolveLimitExceeded {
                func: func_id,
                pc: pcu,
                max: limits.max_resolve_work,
            });
        }
        charge_steps(steps, limits, 1)?;
    }
    let m = crate::native::CollMember::from_code(member).ok_or(VmError::HeapIntegrity)?;
    #[cfg(test)]
    test_hooks::stale_arg_before_member(f, base, argc);
    let rb = (argc >= 2).then(|| Reg(base.0 + 1));
    member_apply(f, steps, limits, func_id, pcu, m, base, rb, dst)
}

/// `CollKey` (format 10): a collection member operation with its two operands read from the named registers `coll` and
/// `key`. Exactly [`member_call`] without the native-call protocol: no argument window (so no window copies before it),
/// no per-argument steps and no return-type resolution (the result type is closed: `Bool`, `Unit` for `List.push`).
/// Everything else is the same code ([`member_apply`]): the operand reads, the integrity check point, the member's
/// single implementation with its own step and all its key-work and table-work metering, the return contract and the
/// write of `dst`.
#[inline(never)]
pub(crate) fn coll_key(
    cx: &mut crate::ext::OpCtx<'_, '_>,
    member: u8,
    dst: Reg,
    coll: Reg,
    key: Reg,
) -> Result<(), VmError> {
    let (f, steps, limits, func_id, pcu) = (&mut *cx.f, &mut *cx.steps, cx.limits, cx.func, cx.pc);
    let m = crate::native::CollMember::from_code(member).ok_or(VmError::HeapIntegrity)?;
    #[cfg(test)]
    if m == crate::native::CollMember::ListPush {
        LIST_PUSH_KEYS.with(|c| c.set(c.get() + 1));
    }
    // Release point: when `dst` is not an operand, its previous content is released before the member
    // operation, where the generic form releases it (its first window copy overwrites the window base, which is the
    // register `dst` names). An operand held in `dst` (a temporary receiver, or a key) is released by the result write.
    if dst != coll && dst != key {
        f.write_bool(dst, false);
    }
    member_apply(f, steps, limits, func_id, pcu, m, coll, Some(key), dst)
}

/// [`member_apply`]'s tail — the return contract of the (possibly forged) result, then its write.
#[cfg(test)]
fn member_result_for_test(
    f: &mut crate::frame::FrameMut<'_>,
    func_id: u32,
    pcu: u32,
    limits: &Limits,
    m: crate::native::CollMember,
    v: Value,
    dst: Reg,
) -> Result<(), VmError> {
    // The return contract (an inline value: one tag test), with the failure the general call reports.
    match v.ty(f.heap) {
        Ok(t) if t == m.result() => {}
        Ok(found) => {
            v.release(f.heap);
            return Err(native_fail_to_vm(
                NativeFailure::ReturnContract {
                    expected: m.result(),
                    found,
                },
                func_id,
                pcu,
                limits,
            ));
        }
        Err(_) => {
            v.release(f.heap);
            return Err(native_fail_to_vm(
                NativeFailure::HeapIntegrity,
                func_id,
                pcu,
                limits,
            ));
        }
    }
    f.write(dst, v);
    Ok(())
}

/// The entry of `CollKey` in the general tier: a set's `contains` / `insert` goes to [`set_coll_key`], every
/// other member to [`coll_key`] (unchanged). The extension tier selects at load time instead (`ext::SLOT_SET_KEY`).
#[inline(always)]
pub(crate) fn coll_key_entry(
    cx: &mut crate::ext::OpCtx<'_, '_>,
    member: u8,
    dst: Reg,
    coll: Reg,
    key: Reg,
) -> Result<(), VmError> {
    use crate::native::CollMember as M;
    if (member == M::SetContains as u8 || member == M::SetInsert as u8)
        && crate::collections::table::set_key_int_on()
    {
        return set_coll_key(cx, member, dst, coll, key);
    }
    coll_key(cx, member, dst, coll, key)
}

/// [`coll_key`] of `SetContains` / `SetInsert`: the same member decoding and release point of `dst`, then
/// [`set_key_int`].
#[inline(never)]
pub(crate) fn set_coll_key(
    cx: &mut crate::ext::OpCtx<'_, '_>,
    member: u8,
    dst: Reg,
    coll: Reg,
    key: Reg,
) -> Result<(), VmError> {
    let (f, steps, limits, func_id, pcu) = (&mut *cx.f, &mut *cx.steps, cx.limits, cx.func, cx.pc);
    let m = crate::native::CollMember::from_code(member).ok_or(VmError::HeapIntegrity)?;
    // The release point of `dst` (see [`coll_key`]).
    if dst != coll && dst != key {
        f.write_bool(dst, false);
    }
    set_key_int(f, steps, limits, func_id, pcu, m, coll, key, dst)
}

/// [`member_apply`] of `SetContains` / `SetInsert` for an `Int` key: the same operand reads, integrity check
/// point and member work (`native::set_key_int`, the member's `Int`-key arm with a `bool` result), the same failure
/// mapping, then the `Bool` result written with [`crate::frame::FrameMut::write_bool`] (the return contract of a
/// `Bool` member holds by construction; test builds still run [`member_apply`]'s check after the result-forging hook).
/// A key of any other type runs [`member_apply`] from its start (the reads repeat with nothing in between).
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn set_key_int(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    func_id: u32,
    pcu: u32,
    m: crate::native::CollMember,
    coll: Reg,
    key: Reg,
    dst: Reg,
) -> Result<(), VmError> {
    let r = {
        let (a, b, heap) = f.regs2_and_heap(coll, Some(key), pcu)?;
        let Some(&Value::Int(k)) = b else {
            return member_apply(f, steps, limits, func_id, pcu, m, coll, Some(key), dst);
        };
        if heap.fault() {
            return Err(VmError::HeapIntegrity);
        }
        let insert = m == crate::native::CollMember::SetInsert;
        let r = crate::native::coll_set_key_int(insert, heap, steps, limits, a, k);
        #[cfg(test)]
        if r.is_ok() {
            test_hooks::after_member(heap);
        }
        r
    }
    .map_err(|e| native_fail_to_vm(e, func_id, pcu, limits))?;
    #[cfg(test)]
    {
        let v = test_hooks::forge_member_result(Value::Bool(r));
        member_result_for_test(f, func_id, pcu, limits, m, v, dst)
    }
    #[cfg(not(test))]
    {
        f.write_bool(dst, r);
        Ok(())
    }
}

#[cfg(test)]
thread_local! {
    /// `CollKey` `ListPush` operations entered on this thread (both tiers reach [`coll_key`]).
    pub(crate) static LIST_PUSH_KEYS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The member operation proper, shared by [`member_call`] and [`coll_key`]: operands `ra` (the collection) and `rb`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn member_apply(
    f: &mut crate::frame::FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    func_id: u32,
    pcu: u32,
    m: crate::native::CollMember,
    ra: Reg,
    rb: Option<Reg>,
    dst: Reg,
) -> Result<(), VmError> {
    let v = {
        let unit = Value::Unit;
        let (a, b, heap) = f.regs2_and_heap(ra, rb, pcu)?;
        // The general call checks that every heap argument of the window is live before the native runs (and so
        // before the member's own step). Here the receiver is resolved by the member itself before its step, with the
        // same `HeapIntegrity` when it is stale; the second argument is the one the member would only touch after
        // its step, so it is checked here. Both tiers then report a stale argument as the same error at the same
        // step count (`v8_tests::a_stale_member_argument_is_refused_before_the_members_step_in_both_tiers`).
        if let Some(Value::Obj(h)) = b {
            heap.index_of(h).map_err(|_| VmError::HeapIntegrity)?;
        }
        if heap.fault() {
            return Err(VmError::HeapIntegrity);
        }
        let r = crate::native::coll_member(m, heap, steps, limits, a, b.unwrap_or(&unit));
        #[cfg(test)]
        if r.is_ok() {
            test_hooks::after_member(heap);
        }
        r
    }
    .map_err(|e| native_fail_to_vm(e, func_id, pcu, limits))?;
    #[cfg(test)]
    let v = test_hooks::forge_member_result(v);
    // The return contract (an inline value: one tag test), with the failure the general call reports.
    match v.ty(f.heap) {
        Ok(t) if t == m.result() => {}
        Ok(found) => {
            v.release(f.heap);
            return Err(native_fail_to_vm(
                NativeFailure::ReturnContract {
                    expected: m.result(),
                    found,
                },
                func_id,
                pcu,
                limits,
            ));
        }
        Err(_) => {
            v.release(f.heap);
            return Err(native_fail_to_vm(
                NativeFailure::HeapIntegrity,
                func_id,
                pcu,
                limits,
            ));
        }
    }
    f.write(dst, v);
    Ok(())
}

/// `SetField` (out of line, as `get_field`).
#[inline(never)]
fn set_field(
    f: &mut crate::frame::FrameMut<'_>,
    target: Reg,
    field_idx: u16,
    value: Reg,
    func_id: u32,
    pcu: u32,
    limits: &Limits,
) -> Result<(), VmError> {
    match f.set_field(target, field_idx as usize, value, pcu, limits)? {
        Ok(()) => Ok(()),
        Err(non_composite) => Err(field_error(
            func_id,
            pcu,
            non_composite,
            "SetField on a non-composite",
        )),
    }
}

/// The error of a failed field access: `non_composite` (the operand is not a composite) or an index out of range.
#[cold]
#[inline(never)]
fn field_error(
    func: u32,
    pc: u32,
    non_composite: bool,
    what_non_composite: &'static str,
) -> VmError {
    VmError::CompositeRuntime {
        func,
        pc,
        what: if non_composite {
            what_non_composite
        } else {
            "field index out of range"
        },
    }
}

#[inline(always)]
fn top(state: &mut ExecState) -> crate::frame::FrameMut<'_> {
    state.top_mut()
}

fn eq_ne(equal: bool, ne: bool) -> bool {
    if ne {
        !equal
    } else {
        equal
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Limits, NativeHost};

    /// Whether `run_simple` executes the instruction (the single implementation of the simple instructions). Exhaustive
    /// on purpose: a new instruction does not compile until it is classified here.
    fn is_simple(i: &Instr) -> bool {
        match i {
            Instr::LoadConst { .. }
            | Instr::Move { .. }
            | Instr::IntArith { .. }
            | Instr::FloatArith { .. }
            | Instr::NegInt { .. }
            | Instr::NegFloat { .. }
            | Instr::Not { .. }
            | Instr::IntCmp { .. }
            | Instr::FloatCmp { .. }
            | Instr::BoolEq { .. }
            | Instr::IntBits { .. }
            | Instr::Jump { .. }
            | Instr::JumpIfFalse { .. }
            | Instr::GetField { .. }
            | Instr::SetField { .. } => true,
            Instr::StrEq { .. }
            | Instr::Call { .. }
            | Instr::CallNative { .. }
            | Instr::Return { .. }
            | Instr::NewRecord { .. }
            | Instr::NewEnum { .. }
            | Instr::GetTag { .. }
            | Instr::GetPayload { .. }
            | Instr::MatchDispatch { .. }
            | Instr::CompositeEq { .. }
            | Instr::ValueEq { .. }
            | Instr::ValueCmp { .. }
            | Instr::MakeFunc { .. }
            | Instr::MakeClosure { .. }
            | Instr::CallIndirect { .. }
            | Instr::GetCapture { .. }
            | Instr::CellNew { .. }
            | Instr::CellGet { .. }
            | Instr::CellSet { .. }
            | Instr::LoadSelf { .. }
            | Instr::UpvalOpen { .. }
            | Instr::UpvalClose { .. }
            | Instr::GetUpval { .. }
            | Instr::SetUpval { .. }
            | Instr::CleanupPushClosure { .. }
            | Instr::CleanupPushDispose { .. }
            | Instr::CleanupRun { .. }
            | Instr::ErrAppend { .. }
            | Instr::CollNew { .. }
            | Instr::CollExtend { .. }
            | Instr::IndexGet { .. }
            | Instr::IndexSet { .. }
            | Instr::Len { .. }
            | Instr::CollKey { .. }
            | Instr::IterInit { .. }
            | Instr::IterNext { .. }
            | Instr::MapMatch { .. }
            | Instr::MapSetInt { .. }
            | Instr::MakeWeak { .. }
            | Instr::Upgrade { .. }
            | Instr::CallNativeT { .. } => false,
        }
    }

    /// The dispatch partition cannot drift: `run_simple` executes every simple instruction (and returns, without
    /// advancing, at the first instruction it does not handle), and the general dispatch's unreachable arm names exactly
    /// the simple instructions.
    #[test]
    fn integrated_candidates_are_only_calls_without_type_arguments_and_returns_without_a_type_environment(
    ) {
        // A `Call` with type arguments stops as `General`; a `Return` of an activation with a type environment stops as
        // `General` (both go to the general dispatch, never to the integrated paths).
        let limits = Limits::default();
        let consts = [Value::Int(7)];
        let generic_call = Instr::Call {
            func: FuncIdx(0),
            base: Reg(0),
            argc: 0,
            dst: Reg(0),
            targs: vec![TypeExpr::Prim(PrimTy::Int)],
        };
        let ret = Instr::Return { src: None };
        for (code, tenv, want) in [
            (vec![generic_call.clone()], None, "general"),
            (vec![ret.clone()], Some(Rc::new(Vec::new())), "general"),
            (vec![ret.clone()], None, "return"),
        ] {
            let mut st = crate::frame::ExecState::with_handle_slots(0);
            st.push_frame(
                FuncIdx(0),
                2,
                Reg(0),
                std::iter::empty(),
                tenv,
                None,
                FrameKind::Ordinary,
                &limits,
            )
            .unwrap();
            let (mut f, steps) = st.top_mut_and_steps();
            let got = match run_window_any::<false>(
                &mut f,
                steps,
                &limits,
                step_budget_max(&limits),
                &crate::compact::lower_slice(&code),
                &consts,
            )
            .unwrap()
            {
                HotNext::General => "general",
                HotNext::Call => "call",
                HotNext::Return => "return",
                HotNext::CallIndirect => "call_indirect",
                HotNext::NewRec => "new_rec",
                // Only selected at load time with verifier evidence (`lower_slice` has none).
                HotNext::CallFast | HotNext::ReturnFast | HotNext::Ext => {
                    unreachable!("no evidence in this test")
                }
            };
            assert_eq!(got, want, "{code:?}");
            assert_eq!(f.pc, 0, "stopped at the instruction, nothing executed");
        }
    }

    #[test]
    fn the_simple_and_general_dispatch_partition_agrees() {
        use pura_bytecode::{CmpOp, NumBinOp};
        let (r, k) = (|n: u32| Reg(n), ConstIdx(0));
        let to1 = CodeOffset(1);
        let simple = [
            // Field access on the record placed in r(5) below.
            Instr::GetField {
                dst: r(1),
                src: r(5),
                field_idx: 0,
            },
            Instr::SetField {
                target: r(5),
                field_idx: 0,
                value: r(1),
            },
            Instr::LoadConst { dst: r(5), k },
            Instr::Move {
                dst: r(5),
                src: r(0),
            },
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: r(5),
                a: r(0),
                b: r(1),
            },
            Instr::FloatArith {
                op: NumBinOp::Mul,
                dst: r(5),
                a: r(2),
                b: r(3),
            },
            Instr::NegInt { dst: r(5), a: r(0) },
            Instr::NegFloat { dst: r(5), a: r(2) },
            Instr::Not { dst: r(5), a: r(4) },
            Instr::IntCmp {
                op: CmpOp::Lt,
                dst: r(5),
                a: r(0),
                b: r(1),
            },
            Instr::FloatCmp {
                op: CmpOp::Le,
                dst: r(5),
                a: r(2),
                b: r(3),
            },
            Instr::BoolEq {
                ne: false,
                dst: r(5),
                a: r(4),
                b: r(4),
            },
            Instr::IntBits {
                op: pura_bytecode::IntBitsOp::Xor,
                dst: r(5),
                a: r(0),
                b: r(1),
            },
            Instr::Jump { target: to1 },
            Instr::JumpIfFalse {
                cond: r(4),
                target: to1,
            },
        ];
        let general = Instr::Return { src: None };
        // One sample of every other instruction: `run_simple` must stop at each without executing it (so a general
        // instruction added to `run_simple` — leaving its general arm dead — is caught too). `Call` (no type
        // arguments) and `Return` stop as integrated-path candidates without being executed; the integrated paths
        // themselves are tested by execution (`integrated_call_tests`).
        let t = pura_bytecode::TypeRef::Instance(0);
        let others = [
            Instr::StrEq {
                ne: false,
                dst: r(5),
                a: r(0),
                b: r(1),
            },
            Instr::Call {
                func: FuncIdx(0),
                base: r(0),
                argc: 0,
                dst: r(5),
                targs: vec![],
            },
            Instr::CallNative {
                native: pura_bytecode::NativeIdx(0),
                base: r(0),
                argc: 0,
                dst: r(5),
            },
            general.clone(),
            Instr::NewRecord {
                dst: r(5),
                ty: t,
                field_regs: vec![],
            },
            Instr::NewEnum {
                dst: r(5),
                ty: t,
                variant: 0,
                arg_regs: vec![],
            },
            Instr::GetTag {
                dst: r(5),
                src: r(0),
            },
            Instr::GetPayload {
                dst: r(5),
                src: r(0),
                variant: 0,
                slot: 0,
            },
            Instr::MatchDispatch {
                scrutinee: r(0),
                arms: vec![],
                default: to1,
            },
            Instr::CompositeEq {
                ne: false,
                dst: r(5),
                a: r(0),
                b: r(1),
            },
            Instr::ValueEq {
                ne: false,
                dst: r(5),
                a: r(0),
                b: r(1),
            },
            Instr::ValueCmp {
                op: CmpOp::Lt,
                dst: r(5),
                a: r(0),
                b: r(1),
            },
            Instr::MakeFunc {
                dst: r(5),
                func: FuncIdx(0),
                targs: vec![],
            },
            Instr::MakeClosure {
                dst: r(5),
                func: FuncIdx(0),
                targs: vec![],
                caps: vec![],
            },
            Instr::CallIndirect {
                base: r(0),
                argc: 0,
                callee: r(1),
            },
            Instr::GetCapture { dst: r(5), idx: 0 },
            Instr::CellNew {
                dst: r(5),
                src: r(0),
                ty: t,
            },
            Instr::CellGet {
                dst: r(5),
                cell: r(0),
            },
            Instr::CellSet {
                cell: r(0),
                src: r(1),
            },
            Instr::LoadSelf { dst: r(5) },
            Instr::CleanupPushClosure {
                func: FuncIdx(0),
                targs: vec![],
                caps: vec![],
            },
            Instr::CleanupPushDispose {
                handle: r(0),
                ty: 0,
            },
            Instr::CleanupRun {
                dst: r(5),
                ctx: None,
            },
            Instr::ErrAppend {
                dst: r(5),
                primary: r(0),
                secondary: r(1),
            },
            Instr::UpvalOpen {
                dst: r(5),
                src: r(0),
                ty: t,
            },
            Instr::UpvalClose { reg: r(0) },
            Instr::GetUpval { dst: r(5), idx: 0 },
            Instr::SetUpval { idx: 0, src: r(0) },
        ];
        assert_eq!(
            simple.len() + others.len(),
            43,
            "every instruction has a sample"
        );
        // The classification agrees with the load-time lowering: an instruction `run_simple` executes lowers to an
        // entry the simple loop does not leave at, and every other sample to one it leaves at (a `NewRecord` lowers to
        // the loop's own allocation entry, which stops the loop for the driver's allocation path).
        for i in simple.iter().chain(others.iter()) {
            let leaves = crate::compact::leaves_simple_loop(&crate::compact::lower(i))
                || matches!(i, Instr::NewRecord { .. });
            assert_eq!(is_simple(i), !leaves, "classification of {i:?}");
        }
        // A finite budget, so that a step charged by `run_simple` is counted.
        let limits = Limits {
            steps: crate::StepPolicy::finite(1_000).unwrap(),
            ..Limits::default()
        };
        let consts = [Value::Int(7)];
        for i in simple.iter().chain(others.iter()) {
            let mut st = crate::frame::ExecState::with_handle_slots(0);
            // A closure callee whose slot 0 is a closed cell holding 3 (read and written by the upvalue samples).
            let callee = {
                let cell = crate::value::alloc_or_release(&mut st.heap, HObj::Cell(Value::Int(3)))
                    .unwrap();
                crate::value::alloc_or_release(
                    &mut st.heap,
                    HObj::Closure {
                        func: 0,
                        sig: 0,
                        tenv: 0,
                        caps: vec![cell],
                    },
                )
                .unwrap()
            };
            st.push_frame(
                FuncIdx(0),
                6,
                Reg(0),
                std::iter::empty(),
                None,
                Some(callee),
                crate::frame::FrameKind::Ordinary,
                &limits,
            )
            .unwrap();
            {
                let mut f = st.top_mut();
                f.write(r(0), Value::Int(1));
                f.write(r(1), Value::Int(2));
                f.write(r(2), Value::Float(1.5));
                f.write(r(3), Value::Float(2.5));
                f.write(r(4), Value::Bool(true));
                if matches!(i, Instr::GetField { .. } | Instr::SetField { .. }) {
                    f.alloc_into(
                        r(5),
                        HObj::Comp {
                            type_idx: 0,
                            variant: 0,
                            fields: vec![Value::Int(9)],
                        },
                        &limits,
                    )
                    .unwrap();
                }
            }
            let code = [i.clone(), general.clone()];
            let (mut f, steps) = st.top_mut_and_steps();
            let stop = run_window_any::<true>(
                &mut f,
                steps,
                &limits,
                step_budget_max(&limits),
                &crate::compact::lower_slice(&code),
                &consts,
            )
            .unwrap();
            // A direct call without type arguments and a return (this frame has no type environment) stop as
            // integrated-path candidates; every other non-simple instruction as `General` — none is executed.
            // A simple instruction runs and the loop stops at the following `Return` (a return candidate).
            let stopped_at = if is_simple(i) { &general } else { i };
            let expected_stop = match stopped_at {
                Instr::Call { targs, .. } if targs.is_empty() => "call",
                Instr::CallIndirect { .. } => "call_indirect",
                Instr::Return { .. } => "return",
                // A directly named record type with at most four field registers below 2^16.
                Instr::NewRecord {
                    dst,
                    ty: TypeRef::Instance(_),
                    field_regs,
                } if field_regs.len() <= 4
                    && dst.0 <= 0xFFFF
                    && field_regs.iter().all(|r| r.0 <= 0xFFFF) =>
                {
                    "new_rec"
                }
                _ => "general",
            };
            let got_stop = match stop {
                HotNext::General => "general",
                HotNext::NewRec => "new_rec",
                HotNext::Call => "call",
                HotNext::Return => "return",
                HotNext::CallIndirect => "call_indirect",
                // Only selected at load time with verifier evidence (`lower_slice` has none).
                HotNext::CallFast | HotNext::ReturnFast | HotNext::Ext => {
                    unreachable!("no evidence in this test")
                }
            };
            assert_eq!(got_stop, expected_stop, "{i:?}");
            let expected = usize::from(is_simple(i));
            assert_eq!(
                f.pc, expected,
                "{i:?}: run_simple must handle exactly the simple instructions"
            );
            if !is_simple(i) {
                // Stopped without executing it: nothing charged, no register changed.
                assert_eq!(*steps, 0, "{i:?}: no step charged");
                let regs: Vec<String> = (0..6)
                    .map(|n| match f.read(r(n), 0) {
                        Ok(v) => format!("{v:?}"),
                        Err(_) => "uninit".to_string(),
                    })
                    .collect();
                assert_eq!(
                    regs,
                    [
                        "Int(1)",
                        "Int(2)",
                        "Float(1.5)",
                        "Float(2.5)",
                        "Bool(true)",
                        "uninit"
                    ],
                    "{i:?}: registers unchanged"
                );
            }
        }
        assert_eq!(simple.iter().filter(|i| is_simple(i)).count(), simple.len());
        assert!(others.iter().all(|i| !is_simple(i)));
        // The general dispatch's unreachable arm lists exactly the simple instructions.
        let src = include_str!("exec.rs");
        let end = src
            .find("unreachable!(\"a simple instruction reached the general dispatch\")")
            .unwrap();
        let start = src[..end].rfind("match *instr {").unwrap();
        let mut arm: Vec<&str> = src[start..end]
            .split("Instr::")
            .skip(1)
            .map(|t| t.split(|c: char| !c.is_alphanumeric()).next().unwrap())
            .collect();
        arm.sort_unstable();
        let mut names: Vec<String> = simple
            .iter()
            .map(|i| {
                format!("{i:?}")
                    .split(|c: char| !c.is_alphanumeric())
                    .next()
                    .unwrap()
                    .to_string()
            })
            .collect();
        names.sort_unstable();
        assert_eq!(arm, names);
    }
    /// The two-register fused forms are produced at load time and run with the exact semantics, charges and error pcs
    /// of the instructions they replace, in both execution modes: `IntCmpJf` (`IntCmp` `<`/`<=` then `JumpIfFalse`;
    /// the `<` / `<=` choice at the equality boundary, the comparison flag written, the jump part's pc at a latched
    /// fault on a backward jump) and `Move2` (two consecutive `Move`s: both executed in order, and an error in the second
    /// reports the second's pc after charging both parts).
    #[test]
    fn two_register_fused_forms_keep_the_semantics_and_pcs_of_their_parts() {
        let r = Reg;
        // The fused forms as load-time fusion produces them (that the fusion happens is asserted in `compact::tests`),
        // followed by the original instructions, which stay in the stream.
        let cmp_jf = |le: bool, target: u32| {
            vec![
                CInstr::IntCmpJf {
                    le,
                    dst: 2,
                    a: 0,
                    b: 1,
                    target,
                },
                crate::compact::lower(&Instr::JumpIfFalse {
                    cond: r(2),
                    target: CodeOffset(target),
                }),
                crate::compact::lower(&Instr::Return { src: Some(r(0)) }),
                crate::compact::lower(&Instr::Return { src: Some(r(1)) }),
            ]
        };
        let moves = [
            CInstr::Move2 {
                d1: 2,
                s1: 0,
                d2: 3,
                s2: 1,
            },
            crate::compact::lower(&Instr::Move {
                dst: r(3),
                src: r(1),
            }),
            crate::compact::lower(&Instr::Return { src: Some(r(2)) }),
        ];
        for metered in [false, true] {
            let limits = if metered {
                Limits {
                    steps: crate::StepPolicy::finite(1_000).expect("supported step budget"),
                    ..Limits::default()
                }
            } else {
                Limits::default()
            };
            let frame = |st: &mut crate::frame::ExecState| {
                st.push_frame(
                    FuncIdx(0),
                    4,
                    Reg(0),
                    std::iter::empty(),
                    None,
                    None,
                    crate::frame::FrameKind::Ordinary,
                    &limits,
                )
                .unwrap();
            };
            let run = |st: &mut crate::frame::ExecState, code: &[CInstr]| {
                let (mut f, steps) = st.top_mut_and_steps();
                let r = if metered {
                    run_window_any::<true>(
                        &mut f,
                        steps,
                        &limits,
                        step_budget_max(&limits),
                        code,
                        &[],
                    )
                } else {
                    run_window_any::<false>(
                        &mut f,
                        steps,
                        &limits,
                        step_budget_max(&limits),
                        code,
                        &[],
                    )
                };
                (r.map(|_| ()), f.pc)
            };
            // IntCmpJf at the equality boundary: 3 < 3 is false (jump taken), 3 <= 3 is true (falls through to pc 2).
            for (le, taken) in [(false, true), (true, false)] {
                // A forward jump to pc 3, so a taken jump leaves the window at a general instruction.
                let code = cmp_jf(le, 3);
                let op = le;
                let mut st = crate::frame::ExecState::with_handle_slots(0);
                frame(&mut st);
                st.top_mut().write(r(0), Value::Int(3));
                st.top_mut().write(r(1), Value::Int(3));
                let (res, pc) = run(&mut st, &code);
                assert!(res.is_ok(), "metered={metered} le={op}");
                assert_eq!(
                    pc,
                    if taken { 3 } else { 2 },
                    "metered={metered} le={op}: the jump outcome at a == b"
                );
                assert_eq!(
                    st.top().read(r(2), 0),
                    Ok(&Value::Bool(!taken)),
                    "metered={metered} le={op}: the comparison flag is written"
                );
                assert_eq!(st.steps, if metered { 2 } else { 0 }, "two parts charged");
            }
            // IntCmpJf backward jump with a latched fault: stops at the jump part's pc (1), both parts charged.
            let mut st = crate::frame::ExecState::with_handle_slots(0);
            frame(&mut st);
            st.top_mut().write(r(0), Value::Int(5));
            st.top_mut().write(r(1), Value::Int(0));
            st.heap.latch_for_test();
            let (res, pc) = run(&mut st, &cmp_jf(false, 0));
            assert!(
                matches!(res, Err(VmError::HeapIntegrity)),
                "metered={metered}"
            );
            assert_eq!(
                pc, 1,
                "metered={metered}: the jump part's pc is on the frame"
            );
            assert_eq!(st.steps, if metered { 2 } else { 0 });
            // Move2: both moves run in order.
            let mut st = crate::frame::ExecState::with_handle_slots(0);
            frame(&mut st);
            st.top_mut().write(r(0), Value::Int(10));
            st.top_mut().write(r(1), Value::Int(11));
            let code = moves;
            let (res, pc) = run(&mut st, &code);
            assert!(res.is_ok(), "metered={metered}");
            assert_eq!(pc, 2, "metered={metered}: stops at the return");
            assert_eq!(st.top().read(r(2), 0), Ok(&Value::Int(10)));
            assert_eq!(st.top().read(r(3), 0), Ok(&Value::Int(11)));
            assert_eq!(st.steps, if metered { 2 } else { 0 });
            // Move2 whose second source is uninitialized: the error carries the second part's pc (1).
            let mut st = crate::frame::ExecState::with_handle_slots(0);
            frame(&mut st);
            st.top_mut().write(r(0), Value::Int(10));
            let (res, pc) = run(&mut st, &code);
            assert_eq!(
                res,
                Err(VmError::UninitializedRegister {
                    func: 0,
                    reg: 1,
                    pc: 1
                }),
                "metered={metered}"
            );
            assert_eq!(
                pc, 1,
                "metered={metered}: the failing part's pc is on the frame"
            );
            assert_eq!(
                st.top().read(r(2), 0),
                Ok(&Value::Int(10)),
                "the first move took effect"
            );
            assert_eq!(st.steps, if metered { 2 } else { 0 });
        }
    }

    /// The integer bit operation observes a latched heap integrity fault exactly as the integer arithmetic instruction,
    /// the other scalar instructions of the simple loop: with a fault already latched, the operation runs (it touches
    /// no heap object), and the fault stops the loop at its next integrity check point — here a backward jump — with
    /// the same pc, steps and effects for both instructions, in both execution modes; a refused operation leaves with
    /// its own error, as an arithmetic overflow does (the run still ends as an integrity error: a latched fault is
    /// checked again at teardown, fail closed). Defect injection through the test seam.
    #[test]
    fn a_latched_fault_is_observed_after_a_bit_operation_as_after_integer_arithmetic() {
        let r = Reg;
        let run = |op: Instr, b: i64, metered: bool| {
            let code = [
                crate::compact::lower(&op),
                crate::compact::lower(&Instr::Jump {
                    target: CodeOffset(0),
                }),
            ];
            let limits = if metered {
                Limits {
                    steps: crate::StepPolicy::finite(1_000).expect("supported step budget"),
                    ..Limits::default()
                }
            } else {
                Limits::default()
            };
            let mut st = crate::frame::ExecState::with_handle_slots(0);
            st.push_frame(
                FuncIdx(0),
                2,
                Reg(0),
                std::iter::empty(),
                None,
                None,
                crate::frame::FrameKind::Ordinary,
                &limits,
            )
            .unwrap();
            st.top_mut().write(r(0), Value::Int(i64::MAX - 1));
            st.top_mut().write(r(1), Value::Int(b));
            st.heap.latch_for_test();
            let (res, pc) = {
                let (mut f, steps) = st.top_mut_and_steps();
                let res = if metered {
                    run_window_any::<true>(
                        &mut f,
                        steps,
                        &limits,
                        step_budget_max(&limits),
                        &code,
                        &[],
                    )
                } else {
                    run_window_any::<false>(
                        &mut f,
                        steps,
                        &limits,
                        step_budget_max(&limits),
                        &code,
                        &[],
                    )
                };
                (res.map(|_| ()), f.pc)
            };
            let v = st.top().read_int(r(0), 0);
            (format!("{res:?}"), pc, st.steps, v)
        };
        for metered in [false, true] {
            // Succeeding operations: the fault is observed at the backward jump (pc 1), after the operation's write.
            let bits = run(
                Instr::IntBits {
                    op: pura_bytecode::IntBitsOp::Xor,
                    dst: r(0),
                    a: r(0),
                    b: r(1),
                },
                1,
                metered,
            );
            let arith = run(
                Instr::IntArith {
                    op: pura_bytecode::NumBinOp::Sub,
                    dst: r(0),
                    a: r(0),
                    b: r(1),
                },
                1,
                metered,
            );
            assert_eq!(bits.0, "Err(HeapIntegrity)", "metered={metered}");
            assert_eq!(
                (bits.1, bits.2),
                (arith.1, arith.2),
                "metered={metered}: pc and steps"
            );
            assert_eq!(
                (bits.1, bits.2),
                (1, if metered { 2 } else { 0 }),
                "metered={metered}"
            );
            assert_eq!(
                bits.3,
                Ok((i64::MAX - 1) ^ 1),
                "the bit operation took effect"
            );
            // Refused operations: each leaves with its own error at its pc, nothing written.
            let bits = run(
                Instr::IntBits {
                    op: pura_bytecode::IntBitsOp::Shl,
                    dst: r(0),
                    a: r(0),
                    b: r(1),
                },
                64,
                metered,
            );
            let arith = run(
                Instr::IntArith {
                    op: pura_bytecode::NumBinOp::Add,
                    dst: r(0),
                    a: r(0),
                    b: r(1),
                },
                64,
                metered,
            );
            assert!(
                bits.0.starts_with("Err(ShiftCount"),
                "metered={metered}: {}",
                bits.0
            );
            assert!(
                arith.0.starts_with("Err(IntOverflow"),
                "metered={metered}: {}",
                arith.0
            );
            assert_eq!(
                (bits.1, bits.2, &bits.3),
                (arith.1, arith.2, &arith.3),
                "metered={metered}"
            );
            assert_eq!(bits.1, 0, "the failing operation's pc");
        }
    }

    /// The loop latch `IntAddJ` whose jump is backward, with a heap integrity fault already latched, stops at
    /// the jump part's integrity check point with `HeapIntegrity` and the jump part's pc (1) on the frame, after the add
    /// took effect and both parts were charged, in both execution modes (defect injection through the test seam).
    #[test]
    fn a_latched_fault_at_the_loop_latch_stops_at_the_jump_parts_pc() {
        let r = Reg;
        let code = [
            CInstr::IntAddJ {
                dst: 0,
                a: 0,
                b: 1,
                target: 0,
            },
            crate::compact::lower(&Instr::Jump {
                target: CodeOffset(0),
            }),
        ];
        for metered in [false, true] {
            let limits = if metered {
                Limits {
                    steps: crate::StepPolicy::finite(1_000).expect("supported step budget"),
                    ..Limits::default()
                }
            } else {
                Limits::default()
            };
            let mut st = crate::frame::ExecState::with_handle_slots(0);
            st.push_frame(
                FuncIdx(0),
                2,
                Reg(0),
                std::iter::empty(),
                None,
                None,
                crate::frame::FrameKind::Ordinary,
                &limits,
            )
            .unwrap();
            st.top_mut().write(r(0), Value::Int(5));
            st.top_mut().write(r(1), Value::Int(2));
            st.heap.latch_for_test();
            let (res, pc) = {
                let (mut f, steps) = st.top_mut_and_steps();
                let res = if metered {
                    run_window_any::<true>(
                        &mut f,
                        steps,
                        &limits,
                        step_budget_max(&limits),
                        &code,
                        &[],
                    )
                } else {
                    run_window_any::<false>(
                        &mut f,
                        steps,
                        &limits,
                        step_budget_max(&limits),
                        &code,
                        &[],
                    )
                };
                (res.map(|_| ()), f.pc)
            };
            assert!(
                matches!(res, Err(VmError::HeapIntegrity)),
                "metered={metered}"
            );
            assert_eq!(
                pc, 1,
                "metered={metered}: the jump part's pc is on the frame"
            );
            assert_eq!(
                st.top().read(r(0), 0),
                Ok(&Value::Int(7)),
                "the add took effect"
            );
            assert_eq!(st.steps, if metered { 2 } else { 0 }, "both parts charged");
        }
    }

    /// A fused compare-and-jump (`IntCmpKJf`: `LoadConst`, `IntCmp`, `JumpIfFalse`, three instructions at pcs 0, 1, 2)
    /// whose jump is taken backward, with a heap integrity fault already latched: the run stops at the backward jump's
    /// integrity check point with `HeapIntegrity` and the jump part's own pc (2) on the frame — not the compare's (1) —
    /// after charging exactly the three parts, in both execution modes. Defect injection: a latched fault cannot occur
    /// in a correct run, so this reaches the check point only through the test seam.
    #[test]
    fn a_latched_fault_at_a_fused_backward_jump_stops_at_the_jump_parts_pc() {
        let r = Reg;
        // pc 0: kreg r1 <- 0; pc 1: r2 <- r0 < r1; pc 2: JumpIfFalse r2 -> 0 (backward); pc 3: Return.
        let code = [
            CInstr::IntCmpKJf {
                le: false,
                dst: 2,
                a: 0,
                kreg: 1,
                k: 0,
                target: 0,
            },
            crate::compact::lower(&Instr::IntCmp {
                op: pura_bytecode::CmpOp::Lt,
                dst: r(2),
                a: r(0),
                b: r(1),
            }),
            crate::compact::lower(&Instr::JumpIfFalse {
                cond: r(2),
                target: CodeOffset(0),
            }),
            crate::compact::lower(&Instr::Return { src: Some(r(0)) }),
        ];
        for metered in [false, true] {
            let limits = if metered {
                Limits {
                    steps: crate::StepPolicy::finite(1_000).expect("supported step budget"),
                    ..Limits::default()
                }
            } else {
                Limits::default()
            };
            let mut st = crate::frame::ExecState::with_handle_slots(0);
            st.push_frame(
                FuncIdx(0),
                3,
                Reg(0),
                std::iter::empty(),
                None,
                None,
                crate::frame::FrameKind::Ordinary,
                &limits,
            )
            .unwrap();
            // r0 = 5: `5 < 0` is false, so the jump is taken, to pc 0 (backward).
            st.top_mut().write(r(0), Value::Int(5));
            st.heap.latch_for_test();
            let (mut f, steps) = st.top_mut_and_steps();
            let e = if metered {
                run_window_any::<true>(&mut f, steps, &limits, step_budget_max(&limits), &code, &[])
            } else {
                run_window_any::<false>(
                    &mut f,
                    steps,
                    &limits,
                    step_budget_max(&limits),
                    &code,
                    &[],
                )
            };
            assert!(
                matches!(e, Err(VmError::HeapIntegrity)),
                "metered={metered}: the run must stop with HeapIntegrity"
            );
            assert_eq!(
                f.pc, 2,
                "metered={metered}: the jump part's pc is on the frame"
            );
            assert_eq!(
                st.steps,
                if metered { 3 } else { 0 },
                "metered={metered}: exactly the three parts were charged"
            );
        }
    }

    /// Reference values through the simple loop's `LoadConst`, `Move` and `Move2` paths keep exact ownership, effects,
    /// error pcs and step charges in both execution modes: a reference move or constant load duplicates (count + 1); an
    /// overwrite releases the old reference (its object freed when that was the last count); a self-move changes
    /// nothing; a `Move2` whose second part fails keeps the first part's effect and reports the second part's pc; a
    /// constant whose object is gone fails with `HeapIntegrity` at its pc with nothing written.
    #[test]
    fn reference_values_through_simple_moves_and_constants_keep_exact_ownership() {
        let r = Reg;
        let rec = |v: i64| HObj::Comp {
            type_idx: 0,
            variant: 0,
            fields: vec![Value::Int(v)],
        };
        // The count of the object a register references: two registers on one object share it.
        let rc_of = |st: &crate::frame::ExecState, reg: u32| match st.top().read(Reg(reg), 0) {
            Ok(Value::Obj(h)) => st.heap.rc(h).expect("a live object"),
            other => panic!("r{reg} holds no object: {other:?}"),
        };
        let mv = |dst: u32, src: u32| Instr::Move {
            dst: r(dst),
            src: r(src),
        };
        let ret = || Instr::Return { src: Some(r(0)) };
        for metered in [false, true] {
            let limits = if metered {
                Limits {
                    steps: crate::StepPolicy::finite(1_000).expect("supported step budget"),
                    ..Limits::default()
                }
            } else {
                Limits::default()
            };
            let charged = |n: u64| if metered { n } else { 0 };
            let setup = || {
                let mut st = crate::frame::ExecState::with_handle_slots(0);
                st.push_frame(
                    FuncIdx(0),
                    6,
                    Reg(0),
                    std::iter::empty(),
                    None,
                    None,
                    crate::frame::FrameKind::Ordinary,
                    &limits,
                )
                .unwrap();
                {
                    let mut f = st.top_mut();
                    f.alloc_into(r(1), rec(1), &limits).unwrap();
                    f.alloc_into(r(3), rec(3), &limits).unwrap();
                }
                st
            };
            let run = |st: &mut crate::frame::ExecState, code: &[CInstr], consts: &[Value]| {
                let (mut f, steps) = st.top_mut_and_steps();
                let res = if metered {
                    run_window_any::<true>(
                        &mut f,
                        steps,
                        &limits,
                        step_budget_max(&limits),
                        code,
                        consts,
                    )
                } else {
                    run_window_any::<false>(
                        &mut f,
                        steps,
                        &limits,
                        step_budget_max(&limits),
                        code,
                        consts,
                    )
                };
                (res.map(|_| ()), f.pc)
            };
            let low = |code: &[Instr]| crate::compact::lower_slice(code);

            // Move of a reference: duplicated; both registers share one object.
            let mut st = setup();
            let (res, pc) = run(&mut st, &low(&[mv(2, 1), ret()]), &[]);
            assert!(res.is_ok() && pc == 1, "metered={metered}");
            assert_eq!((rc_of(&st, 1), rc_of(&st, 2)), (2, 2), "metered={metered}");
            assert_eq!(st.steps, charged(1));

            // Overwrite: r3's object (its last count) is freed when r3 receives r1's reference.
            let mut st = setup();
            let live = st.heap.live();
            let (res, _) = run(&mut st, &low(&[mv(3, 1), ret()]), &[]);
            assert!(res.is_ok());
            assert_eq!((rc_of(&st, 1), rc_of(&st, 3)), (2, 2));
            assert_eq!(
                st.heap.live(),
                live - 1,
                "metered={metered}: the overwritten object was freed"
            );

            // Self-move: no count change, nothing freed.
            let mut st = setup();
            let live = st.heap.live();
            let (res, _) = run(&mut st, &low(&[mv(1, 1), ret()]), &[]);
            assert!(res.is_ok());
            assert_eq!(
                rc_of(&st, 1),
                1,
                "metered={metered}: a self-move keeps one count"
            );
            assert_eq!(st.heap.live(), live);

            // Move2 (as fused at load time from two Moves) whose second source is uninitialized: the first move took
            // effect, the error carries the second part's pc, both parts were charged.
            let mut st = setup();
            let mut code = low(&[mv(2, 1), mv(4, 5), ret()]);
            code[0] = CInstr::Move2 {
                d1: 2,
                s1: 1,
                d2: 4,
                s2: 5,
            };
            let (res, pc) = run(&mut st, &code, &[]);
            assert_eq!(
                (res, pc),
                (
                    Err(VmError::UninitializedRegister {
                        func: 0,
                        pc: 1,
                        reg: 5
                    }),
                    1
                ),
                "metered={metered}"
            );
            assert_eq!(
                (rc_of(&st, 1), rc_of(&st, 2)),
                (2, 2),
                "the first part's duplicate stays"
            );
            assert_eq!(st.steps, charged(2));

            // LoadConst of a reference constant: duplicated into the register (the constant keeps its own count).
            let mut st = setup();
            let k = st.top_mut().dup_reg(r(3), 0).unwrap();
            let lc = Instr::LoadConst {
                dst: r(2),
                k: ConstIdx(0),
            };
            let (res, pc) = run(
                &mut st,
                &low(&[lc.clone(), ret()]),
                std::slice::from_ref(&k),
            );
            assert!(res.is_ok() && pc == 1, "metered={metered}");
            assert_eq!(
                (rc_of(&st, 2), rc_of(&st, 3)),
                (3, 3),
                "r3, the constant and r2 share one object"
            );
            assert_eq!(st.steps, charged(1));
            k.release(&mut st.heap);
            assert_eq!(rc_of(&st, 2), 2);

            // Defect injection: the constant's object is freed while the constant still names it. LoadConst fails
            // with HeapIntegrity at its own pc (1), nothing written, both instructions charged.
            let mut st = setup();
            let stale = st.top_mut().dup_reg(r(3), 0).unwrap();
            if let Value::Obj(h) = &stale {
                st.heap.defect_decrement_for_test(h);
                st.heap.defect_decrement_for_test(h);
                assert!(st.heap.rc(h).is_err(), "the constant's object is gone");
            }
            let code = low(&[
                Instr::Jump {
                    target: CodeOffset(1),
                },
                lc.clone(),
                ret(),
            ]);
            let (res, pc) = run(&mut st, &code, std::slice::from_ref(&stale));
            assert_eq!(
                (res, pc),
                (Err(VmError::HeapIntegrity), 1),
                "metered={metered}"
            );
            assert!(st.top().read(r(2), 0).is_err(), "no destination written");
            assert_eq!(st.steps, charged(2));
            std::mem::forget(stale);
        }
    }

    /// Homogeneous regions marked at load time (`compact::mark_regions`: runs of at least `REGION_MIN_RUN` `LoadIntK`, or
    /// of `Move`-like entries) keep the dispatched semantics in both modes, with and without a step budget that runs out
    /// inside a region: each instruction is charged, written and advanced at its own pc; a budget failure stops at that
    /// instruction with earlier effects kept and nothing after; a jump into a run starts at its target; overwritten
    /// references are released; a reference or faulting `Move` is executed by the dispatch (also when it heads a marked
    /// run); `Move2` entries run one original `Move` per pc. The test-only `REGION` counter proves which path ran.
    #[test]
    fn homogeneous_regions_keep_per_instruction_charges_pcs_faults_and_releases() {
        use crate::compact::{mark_regions, REGION_MIN_RUN_K as T, REGION_MIN_RUN_MOVE as TM};
        let r = Reg;
        let t = u32::try_from(T).unwrap();
        let tm = u32::try_from(TM).unwrap();
        let k = |dst: u32, k: i32| CInstr::LoadIntK {
            dst: u16::try_from(dst).unwrap(),
            k,
        };
        let cmv = |dst: u32, src: u32| {
            crate::compact::lower(&Instr::Move {
                dst: r(dst),
                src: r(src),
            })
        };
        let m2 = |d1: u16, s1: u16, d2: u16, s2: u16| CInstr::Move2 { d1, s1, d2, s2 };
        let ret = crate::compact::lower(&Instr::Return { src: Some(r(0)) });
        let jump = |to: u32| {
            crate::compact::lower(&Instr::Jump {
                target: CodeOffset(to),
            })
        };
        let rec = || HObj::Comp {
            type_idx: 0,
            variant: 0,
            fields: vec![Value::Int(9)],
        };
        let prep = |mut c: Vec<CInstr>| {
            mark_regions(&mut c);
            c
        };
        let int_of = |st: &crate::frame::ExecState, reg: u32| match st.top().read(Reg(reg), 0) {
            Ok(Value::Int(x)) => Some(*x),
            Ok(other) => panic!("r{reg} holds {other:?}"),
            Err(_) => None,
        };
        for metered in [false, true] {
            for budget in [None, Some(2u64)] {
                if budget.is_some() && !metered {
                    continue;
                }
                let limits = match budget {
                    Some(b) => Limits {
                        steps: crate::StepPolicy::finite(b).unwrap(),
                        ..Limits::default()
                    },
                    None if metered => Limits {
                        steps: crate::StepPolicy::finite(10_000).unwrap(),
                        ..Limits::default()
                    },
                    None => Limits::default(),
                };
                let charged = |n: u64| if metered { n } else { 0 };
                let setup = || {
                    let mut st = crate::frame::ExecState::with_handle_slots(0);
                    st.push_frame(
                        FuncIdx(0),
                        2 * t + 12,
                        Reg(0),
                        std::iter::empty(),
                        None,
                        None,
                        crate::frame::FrameKind::Ordinary,
                        &limits,
                    )
                    .unwrap();
                    st
                };
                let run = |st: &mut crate::frame::ExecState, code: &[CInstr]| {
                    REGION.with(|c| c.set((0, 0)));
                    let (mut f, steps) = st.top_mut_and_steps();
                    let res = if metered {
                        run_window_any::<true>(
                            &mut f,
                            steps,
                            &limits,
                            step_budget_max(&limits),
                            code,
                            &[],
                        )
                    } else {
                        run_window_any::<false>(
                            &mut f,
                            steps,
                            &limits,
                            step_budget_max(&limits),
                            code,
                            &[],
                        )
                    };
                    ((res.map(|_| ()), f.pc), REGION.with(std::cell::Cell::get))
                };
                let ctx = format!("metered={metered} budget={budget:?}");
                let budget_err = Err(VmError::StepBudgetExceeded { max: 2 });

                // LoadIntK runs of T - 1 (dispatched) and T, T + 1 (one region from pc 0). Registers 1 and 2 held
                // records (their last counts), released when overwritten.
                for n in [t - 1, t, t + 1] {
                    let mut st = setup();
                    st.top_mut().alloc_into(r(1), rec(), &limits).unwrap();
                    st.top_mut().alloc_into(r(2), rec(), &limits).unwrap();
                    let live = st.heap.live();
                    let code = prep((1..=n).map(|j| k(j, 10 * j as i32)).chain([ret]).collect());
                    let (out, region) = run(&mut st, &code);
                    let ctx = format!("{ctx} n={n}");
                    let in_region = |x: u64| if n >= t { x } else { 0 };
                    if budget.is_some() {
                        // The third instruction (pc 2) fails: r1, r2 written, r3 not.
                        assert_eq!(out, (budget_err.clone(), 2), "{ctx}");
                        assert_eq!(
                            (int_of(&st, 1), int_of(&st, 2), int_of(&st, 3)),
                            (Some(10), Some(20), None),
                            "{ctx}"
                        );
                        assert_eq!(st.steps, 3, "{ctx}");
                        assert_eq!(region.0, in_region(2), "{ctx}");
                    } else {
                        assert_eq!(out, (Ok(()), n as usize), "{ctx}");
                        assert!(
                            (1..=n).all(|j| int_of(&st, j) == Some(10 * j as i64)),
                            "{ctx}"
                        );
                        assert_eq!(st.steps, charged(u64::from(n)), "{ctx}");
                        assert_eq!(region.0, in_region(u64::from(n)), "{ctx}");
                    }
                    assert_eq!(
                        st.heap.live(),
                        live - 2,
                        "{ctx}: both overwritten records freed"
                    );
                }

                // A jump into the interior of a long run: the region starts at the target (interior entries are
                // marked while T or more same-kind entries remain); a jump to where fewer remain is dispatched.
                for (to, from_region) in [(2u32, true), (t + 2, false)] {
                    let mut st = setup();
                    let code = prep(
                        std::iter::once(jump(to))
                            .chain((1..=t + 2).map(|j| k(j, 1)))
                            .chain([ret])
                            .collect(),
                    );
                    let (out, region) = run(&mut st, &code);
                    let ctx = format!("{ctx} to={to}");
                    let ran = u64::from(t + 3 - to);
                    if budget.is_some() && 1 + ran > 2 {
                        assert_eq!(out, (budget_err.clone(), to as usize + 1), "{ctx}");
                        continue;
                    }
                    assert_eq!(out, (Ok(()), t as usize + 3), "{ctx}");
                    assert_eq!(
                        (int_of(&st, to - 1), int_of(&st, to)),
                        (None, Some(1)),
                        "{ctx}: jumped-over entry did not run"
                    );
                    assert_eq!(st.steps, charged(1 + ran), "{ctx}");
                    assert_eq!(region.0, if from_region { ran } else { 0 }, "{ctx}");
                }

                // A marked Move run whose head moves a reference: the region does nothing at the head, the dispatch
                // moves it (duplicated); the remaining run (still >= T) runs in the region from pc 1.
                let mut st = setup();
                st.top_mut().alloc_into(r(1), rec(), &limits).unwrap();
                st.top_mut().write_int(r(2), 5);
                let code = prep(
                    std::iter::once(cmv(3, 1))
                        .chain((0..tm).map(|j| cmv(4 + j, 2)))
                        .chain([ret])
                        .collect(),
                );
                assert!(
                    matches!(code[0], CInstr::MoveR { .. }),
                    "{ctx}: the head is marked"
                );
                let (out, region) = run(&mut st, &code);
                if budget.is_some() {
                    assert_eq!(out, (budget_err.clone(), 2), "{ctx}");
                    assert_eq!(region.1, 1, "{ctx}");
                } else {
                    assert_eq!(out, (Ok(()), tm as usize + 1), "{ctx}");
                    match st.top().read(r(3), 0) {
                        Ok(Value::Obj(h)) => assert_eq!(st.heap.rc(h), Ok(2), "{ctx}: duplicated"),
                        other => panic!("{ctx}: {other:?}"),
                    }
                    assert!((0..tm).all(|j| int_of(&st, 4 + j) == Some(5)), "{ctx}");
                    assert_eq!(st.steps, charged(u64::from(tm) + 1), "{ctx}");
                    assert_eq!(region.1, u64::from(tm), "{ctx}");
                }

                // A marked Move run whose head reads an uninitialized register: charged once at the dispatch, fails
                // at its pc with nothing written.
                let mut st = setup();
                st.top_mut().write_int(r(2), 5);
                let code = prep(
                    std::iter::once(cmv(3, 11))
                        .chain((0..tm).map(|j| cmv(4 + j, 2)))
                        .chain([ret])
                        .collect(),
                );
                let (out, region) = run(&mut st, &code);
                assert_eq!(
                    out,
                    (
                        Err(VmError::UninitializedRegister {
                            func: 0,
                            pc: 0,
                            reg: 11
                        }),
                        0
                    ),
                    "{ctx}"
                );
                assert_eq!(
                    (int_of(&st, 3), st.steps, region.1),
                    (None, charged(1), 0),
                    "{ctx}"
                );

                // A reference / uninitialized source inside a region ends it before any charge; the dispatch executes
                // it at its own pc.
                for faulting in [false, true] {
                    let mut st = setup();
                    st.top_mut().write_int(r(2), 8);
                    st.top_mut().alloc_into(r(1), rec(), &limits).unwrap();
                    let src = if faulting { 11 } else { 1 };
                    let mut c: Vec<CInstr> = (0..tm).map(|j| cmv(4 + j, 2)).collect();
                    c.push(cmv(3, src));
                    c.push(ret);
                    let code = prep(c);
                    let (out, region) = run(&mut st, &code);
                    let ctx = format!("{ctx} faulting={faulting}");
                    if budget.is_some() {
                        assert_eq!(out, (budget_err.clone(), 2), "{ctx}");
                        continue;
                    }
                    let at = tm as usize;
                    if faulting {
                        assert_eq!(
                            out,
                            (
                                Err(VmError::UninitializedRegister {
                                    func: 0,
                                    pc: tm,
                                    reg: 11
                                }),
                                at
                            ),
                            "{ctx}"
                        );
                    } else {
                        assert_eq!(out, (Ok(()), at + 1), "{ctx}");
                        assert!(matches!(st.top().read(r(3), 0), Ok(Value::Obj(_))), "{ctx}");
                    }
                    assert_eq!(
                        st.steps,
                        charged(u64::from(tm) + 1),
                        "{ctx}: the ending Move charged once"
                    );
                    assert_eq!(region.1, u64::from(tm), "{ctx}");
                }

                // Fused Move2 chain (each entry begins with its own pc's Move), long enough to be marked: one original
                // Move per pc. A jump into the second half of the first Move2 runs from that pc only.
                for jumped in [false, true] {
                    let mut st = setup();
                    st.top_mut().write_int(r(1), 7);
                    st.top_mut().write_int(r(2), 1);
                    let chain = [
                        m2(2, 1, 3, 2),
                        cmv(3, 2),
                        m2(4, 3, 5, 4),
                        cmv(5, 4),
                        m2(6, 5, 7, 6),
                        cmv(7, 6),
                    ];
                    let mut c: Vec<CInstr> = if jumped { vec![jump(2)] } else { vec![] };
                    c.extend(chain);
                    c.push(ret);
                    let code = prep(c);
                    let (out, region) = run(&mut st, &code);
                    let ctx = format!("{ctx} jumped={jumped}");
                    if budget.is_some() {
                        assert!(
                            matches!(out.0, Err(VmError::StepBudgetExceeded { max: 2 })),
                            "{ctx}"
                        );
                        continue;
                    }
                    assert_eq!(out, (Ok(()), code.len() - 1), "{ctx}");
                    let x = if jumped { 1 } else { 7 };
                    assert!((2..=7).all(|j| int_of(&st, j) == Some(x)), "{ctx}");
                    let moves = if jumped { 5 } else { 6 };
                    assert_eq!(st.steps, charged(moves + u64::from(jumped)), "{ctx}");
                    let marked = moves >= u64::from(tm);
                    assert_eq!(region.1, if marked { moves } else { 0 }, "{ctx}");
                }
            }
        }
    }

    /// `dup_field_of` (one handle resolution for kind, range and inline fields): an inline field is copied, a heap
    /// field duplicated (+1), an index past the end is `Err(false)`, a non-composite or a handle whose object is gone
    /// (generation check) is `Err(true)`, a non-object value is `Err(true)`; nothing changes counts on refusal.
    #[test]
    fn field_reads_resolve_once_and_keep_every_outcome() {
        let limits = Limits::default();
        let mut st = crate::frame::ExecState::with_handle_slots(0);
        st.push_frame(
            FuncIdx(0),
            6,
            Reg(0),
            std::iter::empty(),
            None,
            None,
            crate::frame::FrameKind::Ordinary,
            &limits,
        )
        .unwrap();
        let mut f = st.top_mut();
        f.alloc_into(Reg(1), HObj::Str("child".into()), &limits)
            .unwrap();
        let child = f.dup_reg(Reg(1), 0).unwrap();
        f.alloc_into(
            Reg(2),
            HObj::Comp {
                type_idx: 0,
                variant: 0,
                fields: vec![Value::Int(4), child],
            },
            &limits,
        )
        .unwrap();
        f.write_int(Reg(3), 9);
        assert!(matches!(
            f.dup_field_of(Reg(2), 0, 0),
            Ok(Ok(Value::Int(4)))
        ));
        let rc_child = |f: &crate::frame::FrameMut<'_>| match f.read(Reg(1), 0) {
            Ok(Value::Obj(h)) => f.heap.rc(h).unwrap(),
            _ => unreachable!(),
        };
        assert_eq!(rc_child(&f), 2);
        let got = f.dup_field_of(Reg(2), 1, 0).unwrap().unwrap();
        assert_eq!(rc_child(&f), 3, "heap field duplicated");
        got.release(f.heap);
        assert_eq!(
            f.dup_field_of(Reg(2), 2, 0),
            Ok(Err(false)),
            "index past the end"
        );
        assert_eq!(
            f.dup_field_of(Reg(1), 0, 0),
            Ok(Err(true)),
            "not a composite"
        );
        assert_eq!(f.dup_field_of(Reg(3), 0, 0), Ok(Err(true)), "not an object");
        assert_eq!(rc_child(&f), 2, "refusals change no count");
        // The composite's object freed while r2 still names it (defect injection): the generation check refuses.
        if let Ok(Value::Obj(h)) = f.read(Reg(2), 0) {
            let h = h.clone_for_test();
            f.heap.defect_decrement_for_test(&h);
            assert_eq!(f.dup_field_of(Reg(2), 0, 0), Ok(Err(true)), "stale handle");
            std::mem::forget(h);
        }
    }

    /// Field access in the simple loop: a non-composite operand or an out-of-range index is the same
    /// `CompositeRuntime` error as before, at the failing instruction's pc (written back to the frame), with nothing
    /// changed and no reference lost (defense in depth: the verifier rejects both statically).
    #[test]
    fn field_access_in_the_simple_loop_fails_closed_at_its_pc() {
        let r = Reg;
        // Both execution modes: the failing pc must be on the frame whichever way the instance advances its pc.
        for metered in [false, true] {
            let limits = if metered {
                Limits {
                    steps: crate::StepPolicy::finite(1_000).expect("supported step budget"),
                    ..Limits::default()
                }
            } else {
                Limits::default()
            };
            let cases: [(Instr, &str); 4] = [
                (
                    Instr::GetField {
                        dst: r(2),
                        src: r(0),
                        field_idx: 0,
                    },
                    "GetField on a non-composite",
                ),
                (
                    Instr::GetField {
                        dst: r(2),
                        src: r(1),
                        field_idx: 1,
                    },
                    "field index out of range",
                ),
                (
                    Instr::SetField {
                        target: r(0),
                        field_idx: 0,
                        value: r(1),
                    },
                    "SetField on a non-composite",
                ),
                (
                    Instr::SetField {
                        target: r(1),
                        field_idx: 1,
                        value: r(1),
                    },
                    "field index out of range",
                ),
            ];
            for (instr, what) in cases {
                let mut st = crate::frame::ExecState::with_handle_slots(0);
                st.push_frame(
                    FuncIdx(0),
                    3,
                    Reg(0),
                    std::iter::empty(),
                    None,
                    None,
                    crate::frame::FrameKind::Ordinary,
                    &limits,
                )
                .unwrap();
                {
                    let mut f = st.top_mut();
                    f.write(r(0), Value::Int(1));
                    f.alloc_into(
                        r(1),
                        HObj::Comp {
                            type_idx: 0,
                            variant: 0,
                            fields: vec![Value::Int(9)],
                        },
                        &limits,
                    )
                    .unwrap();
                }
                let live = st.heap.live();
                // The failing instruction is the second one (pc 1).
                let code = [
                    Instr::Jump {
                        target: CodeOffset(1),
                    },
                    instr.clone(),
                ];
                {
                    let (mut f, steps) = st.top_mut_and_steps();
                    let lowered = crate::compact::lower_slice(&code);
                    let run = if metered {
                        run_window_any::<true>(
                            &mut f,
                            steps,
                            &limits,
                            step_budget_max(&limits),
                            &lowered,
                            &[],
                        )
                    } else {
                        run_window_any::<false>(
                            &mut f,
                            steps,
                            &limits,
                            step_budget_max(&limits),
                            &lowered,
                            &[],
                        )
                    };
                    let Err(e) = run else {
                        panic!("{instr:?}: must fail")
                    };
                    assert_eq!(
                        e,
                        VmError::CompositeRuntime {
                            func: 0,
                            pc: 1,
                            what
                        },
                        "{instr:?}"
                    );
                    assert_eq!(
                        f.pc, 1,
                        "{instr:?} (metered={metered}): the failing pc is on the frame"
                    );
                    assert!(
                        f.read(r(2), 0).is_err(),
                        "{instr:?}: no destination written"
                    );
                }
                assert_eq!(st.heap.live(), live, "{instr:?}: no object created or lost");
                let top = st.top();
                let Ok(Value::Obj(h)) = top.read(r(1), 0) else {
                    panic!("the record is still in r1")
                };
                assert_eq!(
                top.heap.rc(h),
                Ok(1),
                "{instr:?}: the record's count is unchanged (the duplicated value was released)"
            );
            }
        }
    }

    use pura_bytecode::{
        verify, BytecodeModule, CodeOffset, Const, ConstIdx, FuncIdx, FunctionChunk, InstanceEntry,
        NativeRegistry,
    };

    /// Seeds the v4 module instance table: one canonical `App(i, [])` per (non-generic) type def, so a
    /// `TypeRef::Instance(i)` construction resolves (instance id == type-def index). Idempotent; a no-op
    /// for a module with no type defs. Call it after the type defs are pushed and before verify.
    fn seed_instances(m: &mut BytecodeModule) {
        if !m.closed.is_empty() {
            return;
        }
        for i in 0..m.type_defs.len() as u32 {
            m.closed
                .push(pura_bytecode::ClosedEntry::from(InstanceEntry {
                    base: i,
                    args: vec![],
                }));
        }
    }

    fn verified_run(m: &BytecodeModule, limits: &Limits) -> Result<Value, VmError> {
        let host = NativeHost::new();
        let reg = host.registry();
        let __imp1 = crate::test_imported(m, &reg);
        let v = verify(&__imp1, &reg).expect("module verifies");
        let mut out = std::io::sink();
        run(&v, &host, &mut out, limits)
    }

    fn main_only(code: Vec<Instr>, num_registers: u32) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = num_registers;
        f.code = code;
        seed_instances(&mut m);
        m.functions.push(f);
        m
    }

    fn ret_unit_chunk(name: &str, kind: FunctionKind) -> FunctionChunk {
        let mut f = FunctionChunk::new(name, 0);
        f.num_registers = 0;
        f.kind = kind;
        f.code = vec![Instr::Return { src: None }];
        f
    }

    fn module_of(chunks: Vec<FunctionChunk>) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        seed_instances(&mut m);
        m.functions = chunks;
        m
    }

    /// The typed register window: a frame of at most `frame::WIN` registers runs the simple loop's typed instantiation,
    /// a larger one the checked instantiation (counted), and both reach the frame's last register: `i64::MAX` stored in
    /// register `n - 1` plus one fails with the overflow of the `IntArith` at pc 2, for `n` = 255, 256 (typed, below and at
    /// the bound) and 257 (checked, one above).
    #[test]
    fn frames_above_the_typed_window_run_the_checked_loop() {
        for (n, big) in [(255u32, false), (256, false), (257, true)] {
            let mut m = BytecodeModule::new();
            seed_instances(&mut m);
            let kmax = m.consts.intern(pura_bytecode::Const::Int(i64::MAX));
            let kone = m.consts.intern(pura_bytecode::Const::Int(1));
            let mut f = FunctionChunk::new("main", 0);
            f.num_registers = n;
            let last = Reg(n - 1);
            f.code = vec![
                Instr::LoadConst { dst: last, k: kmax },
                Instr::LoadConst {
                    dst: Reg(0),
                    k: kone,
                },
                Instr::IntArith {
                    op: pura_bytecode::NumBinOp::Add,
                    dst: last,
                    a: last,
                    b: Reg(0),
                },
                Instr::Return { src: None },
            ];
            m.functions = vec![f];
            let before = WINDOW_BIG.with(std::cell::Cell::get);
            assert_eq!(
                verified_run(&m, &Limits::default()),
                Err(VmError::IntOverflow { func: 0, pc: 2 }),
                "{n} registers"
            );
            let ran_big = WINDOW_BIG.with(std::cell::Cell::get) > before;
            assert_eq!(ran_big, big, "{n} registers: checked instantiation");
        }
    }

    #[test]
    fn executable_admission_considers_only_plain_functions_named_main() {
        // Exactly one plain `main`: admitted, wherever it is and whatever else is named `main`.
        for chunks in [
            vec![ret_unit_chunk("main", FunctionKind::Plain)],
            vec![
                ret_unit_chunk("$app:m.main", FunctionKind::Plain),
                ret_unit_chunk("main", FunctionKind::Plain),
            ],
        ] {
            assert_eq!(
                verified_run(&module_of(chunks), &Limits::default()),
                Ok(Value::Unit)
            );
        }
        // None.
        assert_eq!(
            verified_run(
                &module_of(vec![ret_unit_chunk("other", FunctionKind::Plain)]),
                &Limits::default()
            ),
            Err(VmError::NoEntryPoint)
        );
        // Two or three plain `main`: ambiguous, never "the first one".
        for n in [2u32, 3] {
            let chunks = (0..n)
                .map(|_| ret_unit_chunk("main", FunctionKind::Plain))
                .collect();
            assert_eq!(
                verified_run(&module_of(chunks), &Limits::default()),
                Err(VmError::AmbiguousEntryPoint { count: n })
            );
        }
    }

    #[test]
    fn a_closure_body_named_main_is_never_the_entry_point() {
        // Alone: not admitted (a closure body runs only through a closure instance).
        assert_eq!(
            verified_run(
                &module_of(vec![ret_unit_chunk("main", FunctionKind::ClosureBody)]),
                &Limits::default()
            ),
            Err(VmError::BadEntryPointKind)
        );
        // Next to a plain `main`: the plain one is the entry point, not an ambiguity.
        assert_eq!(
            verified_run(
                &module_of(vec![
                    ret_unit_chunk("main", FunctionKind::ClosureBody),
                    ret_unit_chunk("main", FunctionKind::Plain),
                ]),
                &Limits::default()
            ),
            Ok(Value::Unit)
        );
    }

    #[test]
    fn a_generic_main_is_a_bad_entry_signature() {
        let mut f = ret_unit_chunk("main", FunctionKind::Plain);
        f.generic_params = vec![pura_bytecode::CapabilityBits::default()];
        assert_eq!(
            verified_run(&module_of(vec![f]), &Limits::default()),
            Err(VmError::BadEntryPointSignature {
                arity: 0,
                ret: ValTy::Unit,
                generic: true
            })
        );
    }

    #[test]
    fn trivial_main_runs_to_unit() {
        let m = main_only(vec![Instr::Return { src: None }], 0);
        assert_eq!(verified_run(&m, &Limits::default()).unwrap(), Value::Unit);
    }

    /// Runs `main` with a `print`-capable host and returns the captured stdout.
    fn run_capturing(m: &BytecodeModule) -> String {
        let host = NativeHost::with_print();
        let reg = host.registry();
        let __imp2 = crate::test_imported(m, &reg);
        let v = verify(&__imp2, &reg).expect("module verifies");
        let mut out: Vec<u8> = Vec::new();
        run(&v, &host, &mut out, &Limits::default()).expect("runs");
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn record_cow_preserves_value_semantics_end_to_end() {
        use pura_bytecode::{Reg, TypeDef};
        // record Point { x: Int }; main: build p{x:10}; q = p (alias); p.x = 50;
        // print(q.x, p.x) ⇒ "10 50" — the alias is unaffected by the COW mutation.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        });
        let k10 = m.consts.intern(Const::Int(10));
        let k50 = m.consts.intern(Const::Int(50));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 6;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(1),
                k: k10,
            },
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1)],
            },
            Instr::Move {
                dst: Reg(2),
                src: Reg(0),
            }, // alias: shares the same Obj
            Instr::LoadConst {
                dst: Reg(3),
                k: k50,
            },
            Instr::SetField {
                target: Reg(0),
                field_idx: 0,
                value: Reg(3),
            }, // COW
            Instr::GetField {
                dst: Reg(4),
                src: Reg(2),
                field_idx: 0,
            }, // alias's x ⇒ 10
            Instr::GetField {
                dst: Reg(5),
                src: Reg(0),
                field_idx: 0,
            }, // mutated x ⇒ 50
            Instr::CallNative {
                native: pura_bytecode::NativeIdx(0),
                base: Reg(4),
                argc: 2,
                dst: Reg(1),
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert_eq!(run_capturing(&m), "10 50\n");
    }

    #[test]
    fn composite_values_are_released_after_step_budget_exhaustion() {
        use pura_bytecode::{CodeOffset, Reg, TypeDef};
        // A program that builds a composite, then spins forever. With a small step budget the VM stops
        // with StepBudgetExceeded; returning cleanly (no crash, no leak-driven abort) is the evidence
        // that the live composite in a register is released when the exec state drops — budget
        // exhaustion does NOT abandon reclamation.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "P".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        });
        let k = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 2;
        f.code = vec![
            Instr::LoadConst { dst: Reg(1), k },
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1)],
            },
            Instr::Jump {
                target: CodeOffset(2),
            }, // spin
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        let host = NativeHost::new();
        let reg = host.registry();
        let __imp3 = crate::test_imported(&m, &reg);
        let v = verify(&__imp3, &reg).expect("verifies");
        let mut out = std::io::sink();
        let limits = Limits {
            steps: crate::StepPolicy::finite(1000).expect("supported step budget"),
            ..Limits::default()
        };
        assert_eq!(
            run(&v, &host, &mut out, &limits).unwrap_err(),
            VmError::StepBudgetExceeded { max: 1000 }
        );
        // Reaching here (the exec state, holding the composite, dropped without crashing) is the proof.
    }

    #[test]
    fn composite_eq_budget_exhaustion_through_vm_for_eq_and_ne() {
        use pura_bytecode::{Reg, TypeDef};
        // Through actual VM execution: a CompositeEq whose comparison exceeds `max_eq_work` fails with a
        // controlled EqLimitExceeded — for BOTH `==` (ne=false) and `!=` (ne=true), so resource exhaustion
        // is never silently turned into a Bool. Record with 3 fields ⇒ required work = 1 + 3 = 4; budget 2.
        for ne in [false, true] {
            let mut m = BytecodeModule::new();
            m.type_defs.push(TypeDef::Record {
                name: "P".to_string(),
                params: vec![],
                fields: vec![
                    ("a".to_string(), TypeExpr::Prim(PrimTy::Int)),
                    ("b".to_string(), TypeExpr::Prim(PrimTy::Int)),
                    ("c".to_string(), TypeExpr::Prim(PrimTy::Int)),
                ],
                visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
            });
            let k = m.consts.intern(Const::Int(1));
            let mut f = FunctionChunk::new("main", 0);
            f.num_registers = 4;
            f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
            f.code = vec![
                Instr::LoadConst { dst: Reg(0), k },
                Instr::NewRecord {
                    dst: Reg(1),
                    ty: TypeRef::Instance(0),
                    field_regs: vec![Reg(0), Reg(0), Reg(0)],
                },
                Instr::NewRecord {
                    dst: Reg(2),
                    ty: TypeRef::Instance(0),
                    field_regs: vec![Reg(0), Reg(0), Reg(0)],
                },
                Instr::CompositeEq {
                    ne,
                    dst: Reg(3),
                    a: Reg(1),
                    b: Reg(2),
                },
                Instr::Return { src: None },
            ];
            seed_instances(&mut m);
            m.functions.push(f);
            let host = NativeHost::new();
            let reg = host.registry();
            let __imp4 = crate::test_imported(&m, &reg);
            let v = verify(&__imp4, &reg).expect("verifies");
            let mut out = std::io::sink();
            let limits = Limits {
                max_eq_work: 2,
                ..Limits::default()
            };
            assert!(
                matches!(
                    run(&v, &host, &mut out, &limits).unwrap_err(),
                    VmError::EqLimitExceeded { .. }
                ),
                "ne={ne}: budget exhaustion must be a controlled EqLimitExceeded"
            );
        }
    }

    #[test]
    fn composite_eq_dst_aliases_operand_register() {
        use pura_bytecode::{Reg, TypeDef};
        // Register aliasing: `dst == a` (the result overwrites an operand register). Both operands are
        // read before `dst` is written, so the comparison is well-defined — two equal records compare true.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "P".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        });
        let k = m.consts.intern(Const::Int(5));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 3;
        f.code = vec![
            Instr::LoadConst { dst: Reg(0), k },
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
                dst: Reg(1), // dst aliases operand a
                a: Reg(1),
                b: Reg(2),
            },
            Instr::CallNative {
                native: pura_bytecode::NativeIdx(0),
                base: Reg(1),
                argc: 1,
                dst: Reg(0),
            }, // print(result) ⇒ "true"
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert_eq!(run_capturing(&m), "true\n");
    }

    #[test]
    fn composite_eq_within_budget_runs_through_vm() {
        use pura_bytecode::{Reg, TypeDef};
        // The same comparison with an ample budget returns normally (sanity that the tiny-budget failure
        // above is the budget, not a structural error).
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "P".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        });
        let k = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 4;
        f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f.code = vec![
            Instr::LoadConst { dst: Reg(0), k },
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
        assert_eq!(verified_run(&m, &Limits::default()).unwrap(), Value::Unit);
    }

    #[test]
    fn nested_field_mutation_preserves_value_semantics() {
        use pura_bytecode::{Reg, TypeDef};
        // record Point { x: Int }; record Line { from: Point }.
        // a = Line{from: Point{x:10}}; b = a; b.from.x = 50; print(a.from.x, b.from.x) ⇒ "10 50".
        // Nested mutation: make b.from unique, set x, write back into b — a (and its Point) untouched.
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        });
        m.type_defs.push(TypeDef::Record {
            name: "Line".to_string(),
            params: vec![],
            fields: vec![(
                "from".to_string(),
                TypeExpr::App {
                    base: 0,
                    args: vec![],
                },
            )],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        });
        let k10 = m.consts.intern(Const::Int(10));
        let k50 = m.consts.intern(Const::Int(50));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 8;
        f.code = vec![
            Instr::LoadConst {
                dst: Reg(1),
                k: k10,
            },
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1)],
            }, // Point{x:10}
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(1),
                field_regs: vec![Reg(2)],
            }, // a = Line{from: Point}
            Instr::Move {
                dst: Reg(3),
                src: Reg(0),
            }, // b = a (alias)
            // b.from.x = 50:
            Instr::GetField {
                dst: Reg(4),
                src: Reg(3),
                field_idx: 0,
            }, // tmp = b.from
            Instr::LoadConst {
                dst: Reg(5),
                k: k50,
            },
            Instr::SetField {
                target: Reg(4),
                field_idx: 0,
                value: Reg(5),
            }, // tmp.x = 50 (COW)
            Instr::SetField {
                target: Reg(3),
                field_idx: 0,
                value: Reg(4),
            }, // b.from = tmp (COW)
            // read a.from.x and b.from.x into contiguous regs r6, r7
            Instr::GetField {
                dst: Reg(5),
                src: Reg(0),
                field_idx: 0,
            }, // a.from
            Instr::GetField {
                dst: Reg(6),
                src: Reg(5),
                field_idx: 0,
            }, // a.from.x ⇒ 10
            Instr::GetField {
                dst: Reg(5),
                src: Reg(3),
                field_idx: 0,
            }, // b.from
            Instr::GetField {
                dst: Reg(7),
                src: Reg(5),
                field_idx: 0,
            }, // b.from.x ⇒ 50
            Instr::CallNative {
                native: pura_bytecode::NativeIdx(0),
                base: Reg(6),
                argc: 2,
                dst: Reg(1),
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert_eq!(run_capturing(&m), "10 50\n");
    }

    #[test]
    fn pass_by_value_isolates_callee_mutation() {
        use pura_bytecode::{Reg, TypeDef};
        // fn bump(p: Point) -> Int { p.x = 50; return p.x }  // mutates its own copy
        // main: a = Point{x:10}; r = bump(a); print(a.x, r) ⇒ "10 50" (caller's a unchanged).
        // v7: `a` lives in r0, below the call's argument window; the argument is a copy of it placed in the window r1
        // (as the compiler lowers an argument), so the callee's mutation must not reach r0 (copy-on-write).
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        });
        let k10 = m.consts.intern(Const::Int(10));
        let k50 = m.consts.intern(Const::Int(50));
        // function 0: main
        let mut main_f = FunctionChunk::new("main", 0);
        main_f.num_registers = 3;
        main_f.code = vec![
            Instr::LoadConst {
                dst: Reg(1),
                k: k10,
            },
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1)],
            },
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(1),
                argc: 1,
                dst: Reg(2),

                targs: Vec::new(),
            }, // r2 = bump(a)
            Instr::GetField {
                dst: Reg(1),
                src: Reg(0),
                field_idx: 0,
            }, // a.x ⇒ 10 (unchanged)
            Instr::CallNative {
                native: pura_bytecode::NativeIdx(0),
                base: Reg(1),
                argc: 2,
                dst: Reg(0),
            },
            Instr::Return { src: None },
        ];
        // function 1: bump(p: Point) -> Int
        let mut bump = FunctionChunk::new("bump", 1);
        bump.params_ty = vec![TypeExpr::App {
            base: 0,
            args: vec![],
        }];
        bump.ret_ty = TypeExpr::Prim(PrimTy::Int);
        bump.num_registers = 3;
        bump.code = vec![
            Instr::LoadConst {
                dst: Reg(1),
                k: k50,
            },
            Instr::SetField {
                target: Reg(0),
                field_idx: 0,
                value: Reg(1),
            }, // p.x = 50 (COW — caller still holds the record)
            Instr::GetField {
                dst: Reg(2),
                src: Reg(0),
                field_idx: 0,
            }, // p.x ⇒ 50
            Instr::Return { src: Some(Reg(2)) },
        ];
        seed_instances(&mut m);
        m.functions.push(main_f);
        m.functions.push(bump);
        assert_eq!(run_capturing(&m), "10 50\n");
    }

    #[test]
    fn enum_match_and_payload_end_to_end() {
        use pura_bytecode::{EnumVariant, Reg, TypeDef};
        // enum E { A, B(Int) }; main: e = B(7); match e { A => print(0), B(n) => print(n) } ⇒ "7".
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Enum {
            name: "E".to_string(),
            params: vec![],
            variants: vec![
                EnumVariant {
                    name: "A".to_string(),
                    payloads: vec![],
                },
                EnumVariant {
                    name: "B".to_string(),
                    payloads: vec![TypeExpr::Prim(PrimTy::Int)],
                },
            ],
            intrinsic: None,
        });
        let k7 = m.consts.intern(Const::Int(7));
        let k0 = m.consts.intern(Const::Int(0));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 4;
        f.code = vec![
            Instr::LoadConst { dst: Reg(1), k: k7 }, // 0
            Instr::NewEnum {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                variant: 1,
                arg_regs: vec![Reg(1)],
            }, // 1: e = B(7)
            Instr::MatchDispatch {
                scrutinee: Reg(0),
                arms: vec![(0, CodeOffset(3)), (1, CodeOffset(5))],
                default: CodeOffset(3),
            }, // 2
            // arm A (tag 0) at pc 3..=4: print(0); jump to end
            Instr::LoadConst { dst: Reg(2), k: k0 }, // 3
            Instr::Jump {
                target: CodeOffset(7),
            }, // 4 -> print
            // arm B (tag 1) at pc 5..=6: n = payload(1,0); fallthrough to print
            Instr::GetPayload {
                dst: Reg(2),
                src: Reg(0),
                variant: 1,
                slot: 0,
            }, // 5
            Instr::Jump {
                target: CodeOffset(7),
            }, // 6
            Instr::CallNative {
                native: pura_bytecode::NativeIdx(0),
                base: Reg(2),
                argc: 1,
                dst: Reg(3),
            }, // 7: print(r2)
            Instr::Return { src: None }, // 8
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        assert_eq!(run_capturing(&m), "7\n");
    }

    #[test]
    fn missing_main_is_no_entry_point() {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("notmain", 0);
        f.num_registers = 0;
        f.code = vec![Instr::Return { src: None }];
        seed_instances(&mut m);
        m.functions.push(f);
        assert_eq!(
            verified_run(&m, &Limits::default()).unwrap_err(),
            VmError::NoEntryPoint
        );
    }

    #[test]
    fn oversized_frame_is_rejected_before_allocation() {
        let m = main_only(vec![Instr::Return { src: None }], u32::MAX);
        let limits = Limits {
            max_frame_registers: 16,
            ..Limits::default()
        };
        assert_eq!(
            verified_run(&m, &limits).unwrap_err(),
            VmError::FrameTooLarge {
                func: 0,
                requested: u32::MAX,
                max: 16
            }
        );
    }

    #[test]
    fn callnative_dispatches_print_and_writes_output() {
        // print(1) now executes via the host, writing "1\n" to the sink and returning Unit.
        let host = NativeHost::with_print();
        let mut m = BytecodeModule::new();
        let k = m.consts.intern(pura_bytecode::Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 2;
        f.code = vec![
            Instr::LoadConst { dst: Reg(0), k },
            Instr::CallNative {
                native: pura_bytecode::NativeIdx(0),
                base: Reg(0),
                argc: 1,
                dst: Reg(1),
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        let reg = host.registry();
        let __imp5 = crate::test_imported(&m, &reg);
        let v = verify(&__imp5, &reg).expect("verifies");
        let mut out: Vec<u8> = Vec::new();
        assert_eq!(
            run(&v, &host, &mut out, &Limits::default()).unwrap(),
            Value::Unit
        );
        assert_eq!(String::from_utf8(out).unwrap(), "1\n");
    }

    #[test]
    fn native_returning_wrong_type_is_rejected_r7() {
        // A native declares `ret: Unit` but its Rust implementation returns an `Int`. Registry
        // equality holds, yet the implementation violates its contract → controlled rejection.
        let mut host = NativeHost::new();
        host.push(
            "bad",
            pura_bytecode::NativeSig {
                arity: pura_bytecode::NativeArity::AtLeast(0),
                ret: pura_bytecode::NativeRet::Val(pura_bytecode::ValTy::Unit),
                arg_caps: pura_bytecode::CapabilityBits::empty(),
            },
            |_args, _ctx: &mut crate::native::NativeCtx<'_>| Ok(Value::Int(1)), // returns Int, contract says Unit
        );
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 1;
        f.code = vec![
            Instr::CallNative {
                native: pura_bytecode::NativeIdx(0),
                base: Reg(0),
                argc: 0,
                dst: Reg(0),
            },
            Instr::Return { src: None },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        let reg = host.registry();
        let __imp6 = crate::test_imported(&m, &reg);
        let v = verify(&__imp6, &reg).expect("verifies");
        let mut out = std::io::sink();
        assert_eq!(
            run(&v, &host, &mut out, &Limits::default()).unwrap_err(),
            VmError::NativeReturnContract {
                func: 0,
                pc: 0,
                expected: pura_bytecode::ValTy::Unit,
                found: pura_bytecode::ValTy::Int,
            }
        );
    }

    #[test]
    fn native_registry_mismatch_is_rejected_before_execution() {
        // Verified against an empty registry, but run with a host that declares a native: mismatch.
        let m = main_only(vec![Instr::Return { src: None }], 0);
        let empty = NativeRegistry::new();
        let __imp7 = crate::test_imported(&m, &empty);
        let v = verify(&__imp7, &empty).expect("verifies");
        let host = NativeHost::with_print();
        let mut out = std::io::sink();
        assert_eq!(
            run(&v, &host, &mut out, &Limits::default()).unwrap_err(),
            VmError::NativeRegistryMismatch
        );
    }

    // ---- call/return boundary enforcement (v2, ADR-0025) ---------------------------

    #[test]
    fn bad_entry_point_signature_is_rejected() {
        // `main` must be `() -> Unit`. A `main(x: Int)` is rejected before execution.
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("main", 1);
        f.params_ty = vec![TypeExpr::Prim(PrimTy::Int)];
        f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f.num_registers = 1;
        f.code = vec![Instr::Return { src: None }];
        seed_instances(&mut m);
        m.functions.push(f);
        let host = NativeHost::new();
        let reg = host.registry();
        let __imp8 = crate::test_imported(&m, &reg);
        let v = verify(&__imp8, &reg).expect("verifies");
        let mut out = std::io::sink();
        assert_eq!(
            run(&v, &host, &mut out, &Limits::default()).unwrap_err(),
            VmError::BadEntryPointSignature {
                arity: 1,
                ret: ValTy::Unit,
                generic: false
            }
        );
    }

    /// Builds `fn f(cond: Bool) -> Int { if cond { r1 := Int } else { r1 := Str }; return r1 }` — the
    /// return value is a *join* of Int and Str, which the verifier records as an obligation (it cannot
    /// prove the type statically). The VM must enforce the declared return type at runtime.
    fn join_return_module() -> BytecodeModule {
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // 0: Int
        m.consts.intern(Const::Str("s".to_string())); // 1: Str
        let mut f = FunctionChunk::new("f", 1);
        f.params_ty = vec![TypeExpr::Prim(PrimTy::Bool)];
        f.ret_ty = TypeExpr::Prim(PrimTy::Int);
        f.num_registers = 2;
        f.code = vec![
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
                k: ConstIdx(1),
            },
            Instr::Return { src: Some(Reg(1)) },
        ];
        seed_instances(&mut m);
        m.functions.push(f);
        m
    }

    #[test]
    fn return_type_is_enforced_at_runtime_for_unprovable_value() {
        let m = join_return_module();
        let host = NativeHost::new();
        let reg = host.registry();
        let __imp9 = crate::test_imported(&m, &reg);
        let v = verify(&__imp9, &reg).expect("verifies (return type is a VM obligation)");
        // cond = true → returns the Int branch: accepted.
        let mut out = std::io::sink();
        assert_eq!(
            execute_value(
                &v,
                &host,
                FuncIdx(0),
                &[Value::Bool(true)],
                &mut out,
                &Limits::default()
            )
            .unwrap(),
            Value::Int(1)
        );
        // cond = false → the Str branch violates the declared Int return: rejected at the boundary.
        let err = execute_value(
            &v,
            &host,
            FuncIdx(0),
            &[Value::Bool(false)],
            &mut out,
            &Limits::default(),
        )
        .unwrap_err();
        assert!(
            matches!(
                err,
                VmError::ReturnTypeMismatch {
                    expected: ValTy::Int,
                    found: ValTy::Str,
                    ..
                }
            ),
            "got {err:?}"
        );
    }

    #[test]
    fn native_call_argument_window_is_charged_to_the_step_budget() {
        // BC-04: a native call with many arguments charges its argument count to the step
        // budget, so it cannot escape accounting by being "one instruction". With a budget that admits
        // the K load instructions plus the call/return instruction steps but NOT the +K argument-window
        // charge, execution is rejected with a controlled StepBudgetExceeded.
        const K: u32 = 20;
        let host = NativeHost::with_print();
        let mut m = BytecodeModule::new();
        let k = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f.num_registers = K + 1;
        let mut code: Vec<Instr> = (0..K)
            .map(|i| Instr::LoadConst { dst: Reg(i), k })
            .collect();
        code.push(Instr::CallNative {
            native: pura_bytecode::NativeIdx(0),
            base: Reg(0),
            argc: K as u16,
            dst: Reg(K),
        });
        code.push(Instr::Return { src: None });
        f.code = code;
        seed_instances(&mut m);
        m.functions.push(f);
        let reg = host.registry();
        let __imp10 = crate::test_imported(&m, &reg);
        let v = verify(&__imp10, &reg).expect("verifies");
        // Budget admits K loads + the call instruction + return (K + 3), but not the +K arg-window
        // charge; without that charge this would run to completion.
        let limits = Limits {
            steps: crate::StepPolicy::finite(u64::from(K) + 3).expect("supported step budget"),
            ..Limits::default()
        };
        let mut out = std::io::sink();
        assert_eq!(
            run(&v, &host, &mut out, &limits).unwrap_err(),
            VmError::StepBudgetExceeded {
                max: u64::from(K) + 3
            }
        );
        // The same program runs to completion under a budget that includes the arg-window work.
        let ok_limits = Limits {
            steps: crate::StepPolicy::finite(1_000).expect("supported step budget"),
            ..Limits::default()
        };
        let mut out2 = std::io::sink();
        assert!(run(&v, &host, &mut out2, &ok_limits).is_ok());
    }

    #[test]
    fn over_budget_native_call_invokes_no_host_and_emits_no_output() {
        // A native call rejected by the step budget must be rejected BEFORE invoking the host,
        // so it produces no external effects (no host call, no output). Uses a tracking native that
        // records invocations and would write a side-effect marker if ever called.
        use std::cell::Cell;
        use std::rc::Rc;
        const K: u32 = 5;
        let calls = Rc::new(Cell::new(0u32));
        let calls_c = Rc::clone(&calls);
        let mut host = NativeHost::new();
        host.push(
            "track",
            pura_bytecode::NativeSig {
                arity: pura_bytecode::NativeArity::AtLeast(0),
                ret: pura_bytecode::NativeRet::Val(pura_bytecode::ValTy::Unit),
                arg_caps: pura_bytecode::CapabilityBits::empty(),
            },
            move |_args, ctx: &mut crate::native::NativeCtx<'_>| {
                calls_c.set(calls_c.get() + 1);
                ctx.out()
                    .write_all(b"SIDE_EFFECT")
                    .map_err(|_| crate::native::NativeFailure::OutputWrite)?;
                Ok(Value::Unit)
            },
        );
        let mut m = BytecodeModule::new();
        let k = m.consts.intern(Const::Int(1));
        let mut f = FunctionChunk::new("main", 0);
        f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f.num_registers = K + 1;
        let mut code: Vec<Instr> = (0..K)
            .map(|i| Instr::LoadConst { dst: Reg(i), k })
            .collect();
        code.push(Instr::CallNative {
            native: pura_bytecode::NativeIdx(0),
            base: Reg(0),
            argc: K as u16,
            dst: Reg(K),
        });
        code.push(Instr::Return { src: None });
        f.code = code;
        seed_instances(&mut m);
        m.functions.push(f);
        let reg = host.registry();
        let __imp11 = crate::test_imported(&m, &reg);
        let v = verify(&__imp11, &reg).expect("verifies");
        // Admits the K loads + the call instruction's base step, but not the +K arg-window charge.
        let limits = Limits {
            steps: crate::StepPolicy::finite(u64::from(K) + 1).expect("supported step budget"),
            ..Limits::default()
        };
        let mut out: Vec<u8> = Vec::new();
        assert_eq!(
            run(&v, &host, &mut out, &limits).unwrap_err(),
            VmError::StepBudgetExceeded {
                max: u64::from(K) + 1
            }
        );
        assert_eq!(
            calls.get(),
            0,
            "the host native must NOT be invoked over budget"
        );
        assert!(out.is_empty(), "no output is emitted over budget: {out:?}");
    }

    #[test]
    fn call_argument_type_is_enforced_at_runtime_for_unprovable_value() {
        // caller(cond) picks Int or Str into r1 (a join → unprovable), then calls callee(x: Int) with
        // it. The verifier records a CallArgumentTypes obligation; the VM enforces it at the call.
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1)); // 0: Int
        m.consts.intern(Const::Str("s".to_string())); // 1: Str
        let mut caller = FunctionChunk::new("caller", 1);
        caller.params_ty = vec![TypeExpr::Prim(PrimTy::Bool)];
        caller.ret_ty = TypeExpr::Prim(PrimTy::Int);
        caller.num_registers = 2;
        caller.code = vec![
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
                k: ConstIdx(1),
            },
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(1),
                argc: 1,
                dst: Reg(1),

                targs: Vec::new(),
            },
            Instr::Return { src: Some(Reg(1)) },
        ];
        let mut callee = FunctionChunk::new("callee", 1);
        callee.params_ty = vec![TypeExpr::Prim(PrimTy::Int)];
        callee.ret_ty = TypeExpr::Prim(PrimTy::Int);
        callee.num_registers = 1;
        callee.code = vec![Instr::Return { src: Some(Reg(0)) }];
        m.functions.push(caller);
        m.functions.push(callee);

        let host = NativeHost::new();
        let reg = host.registry();
        let __imp12 = crate::test_imported(&m, &reg);
        let v = verify(&__imp12, &reg).expect("verifies (call arg type is a VM obligation)");
        let mut out = std::io::sink();
        // cond = true → Int argument: the call succeeds and the identity callee returns it.
        assert_eq!(
            execute_value(
                &v,
                &host,
                FuncIdx(0),
                &[Value::Bool(true)],
                &mut out,
                &Limits::default()
            )
            .unwrap(),
            Value::Int(1)
        );
        // cond = false → Str argument into an Int parameter: rejected at the call boundary.
        let err = execute_value(
            &v,
            &host,
            FuncIdx(0),
            &[Value::Bool(false)],
            &mut out,
            &Limits::default(),
        )
        .unwrap_err();
        assert!(
            matches!(
                err,
                VmError::ArgTypeMismatch {
                    arg: 0,
                    expected: ValTy::Int,
                    found: ValTy::Str,
                    ..
                }
            ),
            "got {err:?}"
        );
    }

    // ---- generic modules at the execution boundary --------------------------------------------

    /// Verify with the standard host registry and run, returning the run result.
    fn verify_then_run(m: &BytecodeModule) -> Result<Value, VmError> {
        let host = NativeHost::with_print();
        let reg = host.registry();
        let __imp13 = crate::test_imported(m, &reg);
        let v = verify(&__imp13, &reg).expect("the module verifies");
        let mut out = std::io::sink();
        run(&v, &host, &mut out, &Limits::default())
    }

    #[test]
    fn verified_generic_module_executes() {
        // id<T>(x: T) -> T; main calls id::<Int>(1). (Before runtime generic support this module was refused
        // before execution; it now runs to completion.)
        let mut m = BytecodeModule::new();
        m.consts.intern(Const::Int(1));
        let mut id = FunctionChunk::new("id", 1);
        id.generic_params = vec![pura_bytecode::CapabilityBits::empty()];
        id.params_ty = vec![TypeExpr::Param(0)];
        id.ret_ty = TypeExpr::Param(0);
        id.num_registers = 1;
        id.code = vec![Instr::Return { src: Some(Reg(0)) }];
        let mut main = FunctionChunk::new("main", 0);
        main.num_registers = 2;
        main.code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::Call {
                func: FuncIdx(0),
                base: Reg(0),
                argc: 1,
                dst: Reg(1),
                targs: vec![TypeExpr::Prim(PrimTy::Int)],
            },
            Instr::Return { src: None },
        ];
        m.functions = vec![id, main];
        assert_eq!(verify_then_run(&m), Ok(Value::Unit));
    }

    #[test]
    fn generic_entry_point_is_refused_before_execution() {
        // An entry activation has no caller to supply type arguments: refused, never run with no tenv. Executable
        // admission rejects a generic `main` as a bad entry signature; the executor's own guard stays for its other
        // callers.
        let mut m = BytecodeModule::new();
        let mut main = FunctionChunk::new("main", 0);
        main.generic_params = vec![pura_bytecode::CapabilityBits::empty()];
        main.num_registers = 1;
        main.code = vec![Instr::Return { src: None }];
        m.functions = vec![main];
        assert_eq!(
            verify_then_run(&m).unwrap_err(),
            VmError::BadEntryPointSignature {
                arity: 0,
                ret: ValTy::Unit,
                generic: true
            }
        );
        let host = NativeHost::new();
        let reg = host.registry();
        let __imp14 = crate::test_imported(&m, &reg);
        let v = verify(&__imp14, &reg).expect("verifies");
        assert_eq!(
            execute_value(
                &v,
                &host,
                FuncIdx(0),
                &[],
                &mut std::io::sink(),
                &Limits::default()
            )
            .unwrap_err(),
            VmError::UnsupportedGenerics {
                what: "generic entry point"
            }
        );
    }

    #[test]
    fn closure_generated_instances_are_executable() {
        // A non-generic record `Foo` named only through a helper's signature, with an empty serialized
        // instance table: the verifier's closure generates `Foo`'s instance. The executor resolves types
        // against the verified frozen universe, so the module runs. (Previously refused.)
        let mut m = BytecodeModule::new();
        m.type_defs = vec![pura_bytecode::TypeDef::Record {
            name: "Foo".into(),
            params: vec![],
            fields: vec![],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        }];
        let mut helper = FunctionChunk::new("helper", 1);
        helper.params_ty = vec![TypeExpr::App {
            base: 0,
            args: vec![],
        }];
        helper.num_registers = 1;
        helper.code = vec![Instr::Return { src: None }];
        let mut main = FunctionChunk::new("main", 0);
        main.num_registers = 1;
        main.code = vec![Instr::Return { src: None }];
        m.functions = vec![helper, main];
        assert!(pura_bytecode::first_generic_construct(&m).is_none());
        assert_eq!(verify_then_run(&m), Ok(Value::Unit));
    }

    #[test]
    fn value_eq_in_non_generic_code_executes() {
        // ValueEq on two Ints verifies (same type, Equatable) and executes. (Previously refused.)
        let mut m = main_only(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::ValueEq {
                    ne: false,
                    dst: Reg(1),
                    a: Reg(0),
                    b: Reg(0),
                },
                Instr::Return { src: None },
            ],
            2,
        );
        m.consts.intern(Const::Int(7));
        assert_eq!(verify_then_run(&m), Ok(Value::Unit));
    }
}

/// The length a preparation reservation asks for: `n`, except under test when this is the reservation point selected
/// by `test_hooks::fail_prep_reservation` — then an impossible length, so the REAL `try_reserve_exact` is refused by the
/// allocator API and the caller's own error mapping runs (not a simulated early return).
#[inline(always)]
pub(crate) fn prep_len(n: usize) -> usize {
    #[cfg(test)]
    {
        if test_hooks::prep_reserve_point() {
            return usize::MAX;
        }
    }
    n
}

/// Preparation fault point for the type-resolver phase (its own reservations live in pura-bytecode and are fault-tested
/// there; this point checks the VM's mapping and rollback): in test builds, the `k`-th preparation reservation of a
/// run can be made to fail (`test_hooks::fail_prep_reservation`), exercising the controlled
/// `VmError::HeapStorageUnavailable` path; in every other build this is the constant `false`.
#[inline(always)]
pub(crate) fn prep_reserve_fails() -> bool {
    #[cfg(test)]
    {
        test_hooks::prep_reserve_point()
    }
    #[cfg(not(test))]
    {
        false
    }
}

/// Test-only seams (`#[cfg(test)]`): inspection of a heap-valued entry result before teardown (only inline values are
/// exported from a run) and the number of objects still live after the last run's teardown on this thread.
#[cfg(test)]
pub(crate) mod test_hooks {
    use super::*;
    use std::cell::{Cell, RefCell};

    /// A value of evidence kind `k`, as the region sees it.
    pub(crate) fn region_witness(k: pura_bytecode::InlineScalar) -> Value {
        match region_handles(k) {
            Scalar::Int(x) => Value::Int(x),
            Scalar::Float(x) => Value::Float(x),
            Scalar::Bool(x) => Value::Bool(x),
            Scalar::Unit => Value::Unit,
        }
    }
    /// The evidence kind of `v` as a region element (`None`: not one).
    pub(crate) fn region_kind(v: &Value) -> Option<pura_bytecode::InlineScalar> {
        Scalar::of_value(v).map(|s| s.kind())
    }

    thread_local! {
        /// (points reached in this run, the point that must fail).
        static PREP_RESERVE: Cell<(u32, Option<u32>)> = const { Cell::new((0, None)) };
    }
    /// The `k`-th (1-based) preparation reservation of the next run fails; `None` disables. Resets the point counter.
    pub(crate) fn fail_prep_reservation(k: Option<u32>) {
        PREP_RESERVE.with(|c| c.set((0, k)));
    }
    /// Preparation reservation points reached since the last `fail_prep_reservation`.
    pub(crate) fn prep_points() -> u32 {
        PREP_RESERVE.with(|c| c.get().0)
    }
    pub(crate) fn prep_reserve_point() -> bool {
        PREP_RESERVE.with(|c| {
            let (n, k) = c.get();
            c.set((n + 1, k));
            k == Some(n + 1)
        })
    }

    type Inspector = Box<dyn FnOnce(&Value, &mut ExecState)>;
    thread_local! {
        static INSPECT: RefCell<Option<Inspector>> = RefCell::new(None);
        pub(crate) static LAST_LIVE: Cell<Option<u32>> = const { Cell::new(None) };
        /// The last run's decoded bytes charged and the compact stream's retained bytes.
        pub(crate) static LAST_DECODED: Cell<Option<(u64, u64)>> = const { Cell::new(None) };
    }

    /// Installs an inspector for the next run's result on this thread.
    pub(crate) fn on_result(f: impl FnOnce(&Value, &mut ExecState) + 'static) {
        INSPECT.with(|i| *i.borrow_mut() = Some(Box::new(f)));
    }

    /// Runs `run` with an inspector that extracts `T` from the (heap-valued) result before teardown; an inline result
    /// is inspected too. Returns the run's error if it failed.
    pub(crate) fn capture<T: 'static>(
        run: impl FnOnce() -> Result<Value, VmError>,
        f: impl FnOnce(&Value, &mut ExecState) -> T + 'static,
    ) -> Result<T, VmError> {
        let slot: std::rc::Rc<RefCell<Option<T>>> = std::rc::Rc::new(RefCell::new(None));
        let s2 = std::rc::Rc::clone(&slot);
        on_result(move |v, st| *s2.borrow_mut() = Some(f(v, st)));
        let r = run();
        INSPECT.with(|i| i.borrow_mut().take());
        r.map(|_| slot.borrow_mut().take().expect("inspected"))
    }

    /// The string a run returned.
    pub(crate) fn string_result(
        run: impl FnOnce() -> Result<Value, VmError>,
    ) -> Result<String, VmError> {
        capture(run, |v, st| {
            v.as_str(&st.heap).expect("a String result").to_string()
        })
    }

    thread_local! {
        static LATCH_AFTER_NATIVE: Cell<bool> = const { Cell::new(false) };
    }
    /// Defect injection: the next run latches an integrity fault right after its first native call returns.
    pub(crate) fn latch_after_first_native() {
        LATCH_AFTER_NATIVE.with(|c| c.set(true));
    }
    thread_local! {
        static LATCH_AFTER_CLEANUP: Cell<bool> = const { Cell::new(false) };
    }
    /// Defect injection: latch a fault when the next unwinding cleanup returns (as its window release finding a
    /// stale reference would), i.e. between two unwinding steps.
    pub(crate) fn latch_after_next_cleanup_return() {
        LATCH_AFTER_CLEANUP.with(|c| c.set(true));
    }
    pub(super) fn after_cleanup_return(state: &ExecState) {
        if LATCH_AFTER_CLEANUP.with(|c| c.replace(false)) {
            state.heap.latch_for_test();
        }
    }
    thread_local! {
        static LATCH_IN_TEARDOWN: Cell<bool> = const { Cell::new(false) };
    }
    /// Defect injection: the next run's teardown latches an integrity fault (as a stale reference found while
    /// releasing the run's last values would).
    pub(crate) fn latch_in_next_teardown() {
        LATCH_IN_TEARDOWN.with(|c| c.set(true));
    }
    thread_local! {
        static STALE_IN_TEARDOWN: Cell<bool> = const { Cell::new(false) };
    }
    /// Defect injection: before the next run's teardown, one constant's object loses an unaccounted reference, so the
    /// teardown's own release loop meets a stale handle (a fault that arises inside teardown).
    pub(crate) fn stale_register_in_next_teardown() {
        STALE_IN_TEARDOWN.with(|c| c.set(true));
    }
    pub(crate) fn teardown_hook(state: &mut ExecState, consts: &[Value]) {
        if LATCH_IN_TEARDOWN.with(|c| c.replace(false)) {
            state.heap.latch_for_test();
        }
        if STALE_IN_TEARDOWN.with(|c| c.replace(false)) {
            state.defect_decrement_first_object(consts);
        }
    }
    thread_local! {
        /// Fused `Option` matches executed on this thread (proof that the fused path runs).
        pub(crate) static OPT_MATCHES: Cell<u64> = const { Cell::new(0) };
        /// Format 11: compiled map matches executed on this thread (proof that `map_match` runs).
        pub(crate) static MAP_MATCHES: Cell<u64> = const { Cell::new(0) };
        /// Mutant seam: the fused natives skip the admission of the `Option` they do not build.
        pub(crate) static SKIP_OPT_ADMISSION: Cell<bool> = const { Cell::new(false) };
    }
    pub(crate) fn skip_opt_admission() -> bool {
        SKIP_OPT_ADMISSION.with(Cell::get)
    }
    thread_local! {
        static STALE_ARG: Cell<Option<u32>> = const { Cell::new(None) };
        pub(crate) static LENT_CALLS: Cell<u64> = const { Cell::new(0) };
    }
    /// Defect injection: at the next typed native call, the object of argument `j` loses its register's reference
    /// (an unaccounted release), so that register holds a stale handle when the window is lent or duplicated.
    pub(crate) fn stale_arg_at_next_native(j: u32) {
        STALE_ARG.with(|c| c.set(Some(j)));
    }
    pub(super) fn stale_arg_before_native(state: &mut ExecState, base: Reg, argc: u16) {
        if let Some(j) = STALE_ARG.with(|c| c.take()) {
            assert!(j < u32::from(argc), "stale argument outside the window");
            let f = super::top(state);
            let h = match f.read(Reg(base.0 + j), 0) {
                Ok(Value::Obj(h)) => h.clone_for_test(),
                other => panic!("argument {j} is not a heap value: {other:?}"),
            };
            f.heap.defect_decrement_for_test(&h);
            crate::rheap::discard_handle(h);
        }
    }
    /// One error as the interpreter raised it, before unwinding, cleanup or teardown could replace it: the error,
    /// the step counter, the innermost frame's function and pc, and the live objects at that instant.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(crate) struct Raised {
        pub(crate) error: String,
        pub(crate) steps: u64,
        pub(crate) func: u32,
        pub(crate) pc: usize,
        pub(crate) live: u32,
    }
    thread_local! {
        static RAISED: RefCell<Vec<Raised>> = const { RefCell::new(Vec::new()) };
    }
    pub(super) fn note_raised(e: &VmError, state: &ExecState) {
        let (func, pc) = if state.stack.is_empty() {
            (u32::MAX, usize::MAX)
        } else {
            let f = state.top();
            (f.func.0, f.pc)
        };
        RAISED.with(|r| {
            r.borrow_mut().push(Raised {
                error: format!("{e:?}"),
                steps: state.steps,
                func,
                pc,
                live: state.heap.live(),
            });
        });
    }
    /// The errors raised since the last call, in order (the first is the one the failing instruction raised).
    pub(crate) fn take_raised() -> Vec<Raised> {
        RAISED.with(|r| std::mem::take(&mut *r.borrow_mut()))
    }
    thread_local! {
        static PREPARE: RefCell<Vec<(super::PreparePhase, u64, bool)>> = const { RefCell::new(Vec::new()) };
    }
    pub(super) fn note_prepare(phase: super::PreparePhase, units: u64, admitted: bool) {
        PREPARE.with(|p| p.borrow_mut().push((phase, units, admitted)));
    }
    /// The preparation charges since the last call, in order: (phase, units, admitted).
    pub(crate) fn take_prepare() -> Vec<(super::PreparePhase, u64, bool)> {
        PREPARE.with(|p| std::mem::take(&mut *p.borrow_mut()))
    }
    thread_local! {
        static FORGE_MEMBER: Cell<bool> = const { Cell::new(false) };
    }
    /// The next extension-tier member call sees an `Int` where its member returned its declared (inline) value.
    pub(crate) fn forge_next_member_result() {
        FORGE_MEMBER.with(|c| c.set(true));
    }
    pub(super) fn forge_member_result(v: Value) -> Value {
        if FORGE_MEMBER.with(|c| c.replace(false)) {
            Value::Int(7)
        } else {
            v
        }
    }
    /// Disarms a pending [`stale_arg_at_next_native`] (a run that was refused before reaching a native leaves it armed).
    pub(crate) fn take_stale_arg_for_test() -> Option<u32> {
        STALE_ARG.with(|c| c.take())
    }
    /// [`stale_arg_before_native`] for the extension tier's member call (the same injection, on the same window).
    pub(super) fn stale_arg_before_member(f: &mut crate::frame::FrameMut<'_>, base: Reg, argc: u8) {
        if let Some(j) = STALE_ARG.with(|c| c.take()) {
            assert!(j < u32::from(argc), "stale argument outside the window");
            let h = match f.read(Reg(base.0 + j), 0) {
                Ok(Value::Obj(h)) => h.clone_for_test(),
                other => panic!("argument {j} is not a heap value: {other:?}"),
            };
            f.heap.defect_decrement_for_test(&h);
            crate::rheap::discard_handle(h);
        }
    }
    /// [`after_native`] for the extension tier's member call.
    pub(super) fn after_member(heap: &Heap) {
        if LATCH_AFTER_NATIVE.with(|c| c.replace(false)) {
            heap.latch_for_test();
        }
    }
    pub(super) fn count_lent() {
        LENT_CALLS.with(|c| c.set(c.get() + 1));
    }
    pub(super) fn after_native(state: &ExecState) {
        if LATCH_AFTER_NATIVE.with(|c| c.replace(false)) {
            state.heap.latch_for_test();
        }
    }

    thread_local! {
        static FORGE_SIG: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
    }
    /// Defect injection: the next `MakeFunc`s on this thread record the given signature identities (in order) instead
    /// of their functions' own — a mis-signed function value, as only a defective native or host could otherwise
    /// produce.
    pub(crate) fn forge_func_sigs(sigs: Vec<u32>) {
        FORGE_SIG.with(|c| *c.borrow_mut() = sigs.into_iter().rev().collect());
    }
    pub(super) fn forged_sig(sig: u32) -> u32 {
        FORGE_SIG.with(|c| c.borrow_mut().pop()).unwrap_or(sig)
    }

    thread_local! {
        pub(crate) static LAST_STEPS: Cell<Option<u64>> = const { Cell::new(None) };
    }
    /// Steps consumed by the last run on this thread (recorded at teardown).
    pub(crate) fn last_steps() -> u64 {
        LAST_STEPS.with(Cell::get).expect("a run completed")
    }

    /// Objects live after the last teardown on this thread (`0` = everything released).
    pub(crate) fn last_live() -> u32 {
        LAST_LIVE.with(Cell::get).expect("a run completed")
    }

    pub(super) fn inspect(v: Value, state: &mut ExecState) -> Value {
        match INSPECT.with(|i| i.borrow_mut().take()) {
            Some(f) => {
                f(&v, state);
                v.release(&mut state.heap);
                Value::Unit
            }
            None => v,
        }
    }
}
