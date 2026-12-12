//! Execution boundary and the instruction dispatcher (M0.4 Batches 1–2).
//!
//! [`run`] is the **only public** entry to execution and takes a [`Verified`] witness — there is **no
//! public path to execute unverified bytecode**. The witness binds the
//! [`NativeRegistry`](pura_bytecode::NativeRegistry) it was verified against, so execution uses
//! `verified.natives()` directly (single authority, no second registry).
//!
//! The core interpreter is the private [`execute`] — an **internal** entry that runs a given function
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

use crate::error::{PanicReport, Secondary, TerminationClass, VmError};
use crate::frame::{CleanupEntry, ExecState, Frame, FrameKind};
use crate::heap::Obj;
use crate::limits::{Limits, StepPolicy};
use crate::native::{NativeCtx, NativeFailure, NativeHost};
use crate::resources::ErrorObj;
use crate::value::{
    extra_steps, max_units_for_room, structural_eq_metered, CmpBudget, CmpFail, Composite,
    FuncValue, Value,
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
fn metered_structural_eq(
    av: &Value,
    bv: &Value,
    steps: &mut u64,
    limits: &Limits,
    func: u32,
    pc: u32,
) -> Result<bool, VmError> {
    let mut budget = CmpBudget::new(limits.max_eq_work, step_room(*steps, limits));
    match structural_eq_metered(av, bv, &mut budget) {
        Ok(equal) => {
            // Within the room the budget was capped to (finite mode); the checked charge fails closed otherwise.
            charge_steps(steps, limits, extra_steps(budget.consumed()))?;
            Ok(equal)
        }
        Err(CmpFail::EqWork) => Err(VmError::EqLimitExceeded { func, pc }),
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
                .type_resolver()
                .resolve(&main_fn.ret_ty)
                .unwrap_or(ValTy::Unit),
            generic: false,
        });
    }
    execute(verified, host, FuncIdx(main_idx as u32), &[], out, limits)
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
) -> Result<Value, VmError> {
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
        StepPolicy::Ordinary => execute_mode::<false>(verified, host, entry, args, out, limits),
        StepPolicy::Finite(_) => execute_mode::<true>(verified, host, entry, args, out, limits),
    }
}

/// The interpreter body. `METERED` is `true` exactly under a finite step policy.
#[allow(clippy::too_many_arguments)]
fn execute_mode<const METERED: bool>(
    verified: &Verified,
    host: &NativeHost,
    entry: FuncIdx,
    args: &[Value],
    out: &mut dyn Write,
    limits: &Limits,
) -> Result<Value, VmError> {
    let module = verified.module();
    // One lookup-only resolver over the **verified frozen universe** taken from the same witness (the
    // serialized table plus the closure-generated instances): it resolves closed types at the call/return/
    // entry boundaries and every runtime generic resolution. The witness borrows the module immutably, so
    // this universe belongs to exactly this module; it cannot be extended during execution.
    let resolver = verified.type_resolver();
    let instances = verified.frozen_instances();
    // The host's contracts must match the registry the module was verified against — the executed
    // native implementation and the verified contract are then provably the same (no divergence).
    if host.registry() != *verified.natives() {
        return Err(VmError::NativeRegistryMismatch);
    }
    // Materialize the constant pool once: `LoadConst` then clones a value (an `Rc` bump for a
    // string, a `Copy` for scalars) rather than re-allocating per execution of the instruction.
    let consts: Vec<Value> = module
        .consts
        .entries()
        .iter()
        .map(Value::from_const)
        .collect();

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
    for (i, v) in args.iter().enumerate() {
        if let Some(&expected) = entry_params.get(i) {
            if v.ty() != expected {
                return Err(VmError::ArgTypeMismatch {
                    func: entry.0,
                    pc: 0,
                    arg: i as u16,
                    expected,
                    found: v.ty(),
                });
            }
        }
    }

    // The limits were validated in `execute`, before any of the work above.
    let mut state = ExecState::with_handle_slots(limits.max_handle_slots);
    let mut frame0 = admitted_frame(&state, entry, entry_fn.num_registers, Reg(0), limits)?;
    for (i, v) in args.iter().enumerate() {
        frame0.write(Reg(i as u32), v.clone());
    }
    state.push(frame0, limits)?;

    // The unwinding state of a controlled panic (owned here, outside every frame, so popping frames and running
    // cleanups cannot drop it). `None` while executing normally.
    let mut unwind: Option<Unwind> = None;
    loop {
        // One instruction. Its failure is classified below: a controlled panic unwinds (running the registered
        // cleanups); a resource-limit or integrity failure ends the run at once.
        let flow = (|| -> Result<Flow, VmError> {
            if METERED {
                charge_steps(&mut state.steps, limits, 1)?;
            }
            let (func_id, pc) = {
                let f = state.stack.last().expect("non-empty stack while running");
                (f.func.0, f.pc)
            };
            let pcu = pc as u32;
            // The instruction is borrowed from the verified module, which is immutable for the whole run: `Copy`
            // operands are copied out by the patterns and vector operands are read in place (no per-dispatch clone).
            let instr = &module.functions[func_id as usize].code[pc];

            match *instr {
                Instr::LoadConst { dst, k } => {
                    // Verified: `k` is in range. Clone the pre-materialized value (Rc bump / Copy).
                    let v = consts[k.0 as usize].clone();
                    let f = top(&mut state);
                    f.write(dst, v);
                    f.pc += 1;
                }
                Instr::Move { dst, src } => {
                    let f = top(&mut state);
                    let v = f.read(src, pcu)?.clone();
                    f.write(dst, v);
                    f.pc += 1;
                }
                Instr::IntArith { op, dst, a, b } => {
                    let f = top(&mut state);
                    let (av, bv) = (f.read_int(a, pcu)?, f.read_int(b, pcu)?);
                    let r = ops::int_arith(op, av, bv).map_err(|e| arith_to_vm(e, func_id, pcu))?;
                    f.write(dst, Value::Int(r));
                    f.pc += 1;
                }
                Instr::FloatArith { op, dst, a, b } => {
                    let f = top(&mut state);
                    let (av, bv) = (f.read_float(a, pcu)?, f.read_float(b, pcu)?);
                    f.write(dst, Value::Float(ops::float_arith(op, av, bv)));
                    f.pc += 1;
                }
                Instr::NegInt { dst, a } => {
                    let f = top(&mut state);
                    let av = f.read_int(a, pcu)?;
                    let r = ops::int_neg(av).map_err(|e| arith_to_vm(e, func_id, pcu))?;
                    f.write(dst, Value::Int(r));
                    f.pc += 1;
                }
                Instr::NegFloat { dst, a } => {
                    let f = top(&mut state);
                    let av = f.read_float(a, pcu)?;
                    f.write(dst, Value::Float(ops::float_neg(av)));
                    f.pc += 1;
                }
                Instr::Not { dst, a } => {
                    let f = top(&mut state);
                    let av = f.read_bool(a, pcu)?;
                    f.write(dst, Value::Bool(!av));
                    f.pc += 1;
                }
                Instr::IntCmp { op, dst, a, b } => {
                    let f = top(&mut state);
                    let (av, bv) = (f.read_int(a, pcu)?, f.read_int(b, pcu)?);
                    f.write(dst, Value::Bool(ops::int_cmp(op, av, bv)));
                    f.pc += 1;
                }
                Instr::FloatCmp { op, dst, a, b } => {
                    let f = top(&mut state);
                    let (av, bv) = (f.read_float(a, pcu)?, f.read_float(b, pcu)?);
                    f.write(dst, Value::Bool(ops::float_cmp(op, av, bv)));
                    f.pc += 1;
                }
                Instr::BoolEq { ne, dst, a, b } => {
                    let f = top(&mut state);
                    let (av, bv) = (f.read_bool(a, pcu)?, f.read_bool(b, pcu)?);
                    f.write(dst, Value::Bool(eq_ne(av == bv, ne)));
                    f.pc += 1;
                }
                Instr::StrEq { ne, dst, a, b } => {
                    let f = top(&mut state);
                    let (av, bv) = (f.read_str(a, pcu)?, f.read_str(b, pcu)?);
                    charge_comparison(&mut state.steps, limits, string_pair_units(&av, &bv))?;
                    let f = top(&mut state);
                    f.write(dst, Value::Bool(eq_ne(*av == *bv, ne)));
                    f.pc += 1;
                }
                Instr::CompositeEq { ne, dst, a, b } => {
                    // Read both operands before writing `dst` (aliasing-safe: `dst==a`, `dst==b`, `a==b` all
                    // well-defined). The single fallible engine computes structural equality; a budget exhaust
                    // is a controlled error for BOTH `==` and `!=`, never a silent result.
                    let (f, steps) = top_and_steps(&mut state);
                    let av = f.read(a, pcu)?;
                    let bv = f.read(b, pcu)?;
                    let equal = metered_structural_eq(av, bv, steps, limits, func_id, pcu)?;
                    f.write(dst, Value::Bool(eq_ne(equal, ne)));
                    f.pc += 1;
                }
                Instr::ValueEq { ne, dst, a, b } => {
                    // Value-polymorphic structural equality through the single resource-bounded engine (IEEE
                    // `NaN != NaN`, no allocation-identity shortcut); a budget exhaust is a controlled error for
                    // both `==` and `!=`. The verifier guarantees one static operand type; differing runtime
                    // types are a controlled error (defense in depth). Both operands are read before `dst`.
                    let (f, steps) = top_and_steps(&mut state);
                    let av = f.read(a, pcu)?;
                    let bv = f.read(b, pcu)?;
                    if av.ty() != bv.ty() {
                        return Err(VmError::TypeError {
                            func: func_id,
                            pc: pcu,
                            expected: av.ty(),
                            found: bv.ty(),
                        });
                    }
                    let equal = metered_structural_eq(av, bv, steps, limits, func_id, pcu)?;
                    f.write(dst, Value::Bool(eq_ne(equal, ne)));
                    f.pc += 1;
                }
                Instr::ValueCmp { op, dst, a, b } => {
                    // Ordering over {Int, Float, String}: `Int` signed; `Float` IEEE-754 (any ordered comparison
                    // with `NaN` is false, `NaN != x` is true — the same rule as `FloatCmp`); `String`
                    // lexicographic by Unicode scalar value. Any other operand pair is a controlled error.
                    let (f, steps) = top_and_steps(&mut state);
                    let r = match (f.read(a, pcu)?, f.read(b, pcu)?) {
                        (Value::Int(x), Value::Int(y)) => ops::int_cmp(op, *x, *y),
                        (Value::Float(x), Value::Float(y)) => ops::float_cmp(op, *x, *y),
                        (Value::Str(x), Value::Str(y)) => {
                            charge_comparison(steps, limits, string_pair_units(x, y))?;
                            str_cmp(op, x, y)
                        }
                        (x, y) => {
                            return Err(VmError::TypeError {
                                func: func_id,
                                pc: pcu,
                                expected: if x.ty() == y.ty() { ValTy::Int } else { x.ty() },
                                found: y.ty(),
                            })
                        }
                    };
                    f.write(dst, Value::Bool(r));
                    f.pc += 1;
                }
                Instr::Jump { target } => {
                    top(&mut state).pc = target.0 as usize;
                }
                Instr::JumpIfFalse { cond, target } => {
                    let f = top(&mut state);
                    let c = f.read_bool(cond, pcu)?;
                    f.pc = if c { pc + 1 } else { target.0 as usize };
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
                    // Evaluate arguments left to right from the caller's window [base, base+argc).
                    let mut argvals = Vec::with_capacity(argc as usize);
                    {
                        let caller = state.stack.last().expect("caller frame");
                        for i in 0..u32::from(argc) {
                            argvals.push(caller.read(Reg(base.0 + i), pcu)?.clone());
                        }
                    }
                    // A generic callee: resolve the call's type arguments in the caller's activation
                    // environment — the callee's environment — and its declared parameter types under it. One
                    // resolution site (L13), every unit also charged to a finite step budget, all before the
                    // callee frame exists.
                    let mut callee_tenv: Vec<ClosedArg> = Vec::new();
                    let mut generic_params: Option<Vec<ValTy>> = None;
                    if callee.is_generic() || !targs.is_empty() {
                        let mut meter = ResolveMeter::new(func_id, pcu);
                        if targs.len() != callee.generic_params.len() {
                            return Err(meter.not_found());
                        }
                        // Borrow the caller's environment (no copy: copying it would be uncharged work
                        // proportional to its type-parameter count) alongside the step counter.
                        let ExecState { stack, steps, .. } = &mut state;
                        let caller_tenv = stack.last().map_or(&[][..], |f| f.tenv_slice());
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
                        generic_params = Some(ps);
                    }
                    // Call boundary: each argument's runtime type must match the callee's declared
                    // parameter type (v2, ADR-0025). The verifier accepts statically-unprovable arguments
                    // as an obligation; the VM discharges it here, so a value of the wrong type cannot pass
                    // through `Move`/`Return` untyped (closes the C13 / KL-0014 gap). `callee.params.len()`
                    // equals `argc` (arity verified; signature/arity consistency verified).
                    // A non-generic callee's concrete parameter types were resolved once by verification in the
                    // frozen universe: each argument check is a constant-time comparison, with no per-call
                    // resolution work (the argument window itself is charged to a finite step budget above).
                    let closed_params = match &generic_params {
                        Some(_) => None,
                        None => Some(
                            verified
                                .closed_signature(func)
                                .ok_or(VmError::InstanceNotFound {
                                    func: func_id,
                                    pc: pcu,
                                })?
                                .0,
                        ),
                    };
                    for (i, v) in argvals.iter().enumerate() {
                        // A generic callee's parameter types were substituted above; a non-generic callee's come
                        // from its verified signature. Both are always checked.
                        let expected = match (&generic_params, closed_params) {
                            (Some(ps), _) => Some(*ps.get(i).ok_or(VmError::InstanceNotFound {
                                func: func_id,
                                pc: pcu,
                            })?),
                            (None, Some(ps)) => {
                                Some(*ps.get(i).ok_or(VmError::InstanceNotFound {
                                    func: func_id,
                                    pc: pcu,
                                })?)
                            }
                            (None, None) => None,
                        };
                        if let Some(expected) = expected {
                            if v.ty() != expected {
                                return Err(VmError::ArgTypeMismatch {
                                    func: func_id,
                                    pc: pcu,
                                    arg: i as u16,
                                    expected,
                                    found: v.ty(),
                                });
                            }
                        }
                    }
                    // The caller resumes after the call; advance its pc before entering the callee.
                    top(&mut state).pc = pc + 1;
                    // Admit the callee frame (size, depth, aggregate) before allocating it; `dst` is where its result lands.
                    let mut callee_frame =
                        admitted_frame(&state, func, callee.num_registers, dst, limits)?;
                    if !callee_tenv.is_empty() {
                        callee_frame.tenv = Some(Rc::new(callee_tenv));
                    }
                    for (i, v) in argvals.into_iter().enumerate() {
                        callee_frame.write(Reg(i as u32), v);
                    }
                    // Aggregate-register and call-depth limits are enforced here, before execution.
                    state.push(callee_frame, limits)?;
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
                    let mut argvals = Vec::with_capacity(argc as usize);
                    {
                        let f = state.stack.last().expect("calling frame");
                        for i in 0..u32::from(argc) {
                            argvals.push(f.read(Reg(base.0 + i), pcu)?.clone());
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
                        )?,
                        _ => call_native(
                            host, verified, module, instances, &mut state, out, limits, native.0,
                            &argvals, func_id, pcu, None,
                        )?,
                    };
                    let f = top(&mut state);
                    f.write(dst, result);
                    f.pc += 1;
                }
                Instr::Return { src } => {
                    let result = {
                        let f = state.stack.last().expect("returning frame");
                        match src {
                            Some(r) => f.read(r, pcu)?.clone(),
                            None => Value::Unit,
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
                        .ok_or(VmError::NoEntryPoint)?;
                    // A generic function's declared return type is resolved under this activation's
                    // environment (its own L13 site, charged to a finite step budget too) and always checked.
                    let generic_ret = if this_fn.is_generic() {
                        let ExecState { stack, steps, .. } = &mut state;
                        let tenv = stack.last().map_or(&[][..], |f| f.tenv_slice());
                        let mut meter = ResolveMeter::new(func_id, pcu);
                        Some(arg_ty(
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
                        )?)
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
                                .ok_or(VmError::InstanceNotFound {
                                    func: func_id,
                                    pc: pcu,
                                })?
                                .1,
                        ),
                    };
                    if let Some(ret_ty) = ret_ty {
                        if result.ty() != ret_ty {
                            return Err(VmError::ReturnTypeMismatch {
                                func: func_id,
                                pc: pcu,
                                expected: ret_ty,
                                found: result.ty(),
                            });
                        }
                    }
                    // A frame never returns with registered cleanup entries (verified; checked defensively).
                    let base = state.stack.last().map_or(0, |f| f.cleanup_base);
                    if state.cleanups.len() > base {
                        return Err(VmError::CleanupStructure {
                            func: func_id,
                            pc: pcu,
                            what: "return with registered cleanup entries",
                        });
                    }
                    let finished = state.pop().expect("returning frame"); // releases its references
                    if !matches!(finished.kind, FrameKind::Ordinary) {
                        // A cleanup closure completed: its entry is no longer live.
                        state.live_entries = state.live_entries.saturating_sub(1);
                    }
                    if matches!(finished.kind, FrameKind::CleanupUnwind) {
                        // A cleanup run while unwinding: its result goes to the report, not to a caller.
                        return Ok(Flow::UnwindReturned(result));
                    }
                    if state.stack.is_empty() {
                        // The entry frame returned → execution ends with its result.
                        return Ok(Flow::Done(result));
                    }
                    // Write the result into the caller's return destination (its pc was already advanced).
                    state
                        .stack
                        .last_mut()
                        .expect("caller frame")
                        .write(finished.return_dst, result);
                }
                // ---- Composite types (v4) ------------------------------------------------------------
                Instr::NewRecord {
                    dst,
                    ty,
                    ref field_regs,
                } => {
                    // v4: the value's runtime type tag is a `TypeInstanceId` of the frozen universe — named
                    // directly (`Instance`) or resolved by lookup under this activation's environment (`Open`).
                    let type_idx =
                        construction_type(module, &resolver, &mut state, ty, func_id, pcu, limits)?;
                    let f = top(&mut state);
                    let mut fields = Vec::with_capacity(field_regs.len());
                    for r in field_regs {
                        fields.push(f.read(*r, pcu)?.clone());
                    }
                    let obj = Obj::new(fields);
                    f.write(
                        dst,
                        Value::Composite(Composite {
                            type_idx,
                            variant: 0,
                            obj,
                        }),
                    );
                    f.pc += 1;
                }
                Instr::GetField {
                    dst,
                    src,
                    field_idx,
                } => {
                    let f = top(&mut state);
                    let v = {
                        let sv = f.read(src, pcu)?;
                        let c = sv.as_composite().ok_or(VmError::CompositeRuntime {
                            func: func_id,
                            pc: pcu,
                            what: "GetField on a non-composite",
                        })?;
                        c.obj
                            .field(field_idx as usize)
                            .ok_or(VmError::CompositeRuntime {
                                func: func_id,
                                pc: pcu,
                                what: "field index out of range",
                            })?
                    };
                    f.write(dst, v);
                    f.pc += 1;
                }
                Instr::SetField {
                    target,
                    field_idx,
                    value,
                } => {
                    let f = top(&mut state);
                    let newval = f.read(value, pcu)?.clone();
                    let idx = field_idx as usize;
                    // Decide copy-on-write vs in-place while borrowing the target; capture rebuild data.
                    let cow = {
                        let tv = f.read(target, pcu)?;
                        let c = tv.as_composite().ok_or(VmError::CompositeRuntime {
                            func: func_id,
                            pc: pcu,
                            what: "SetField on a non-composite",
                        })?;
                        if idx >= c.obj.field_count() {
                            return Err(VmError::CompositeRuntime {
                                func: func_id,
                                pc: pcu,
                                what: "field index out of range",
                            });
                        }
                        if c.obj.strong_count() > 1 {
                            // Aliased: clone the value portion into a fresh allocation (new ObjId) and
                            // write it back below, leaving every other binding's value unchanged.
                            Some((c.type_idx, c.variant, c.obj.fields_ref().clone()))
                        } else {
                            // Uniquely owned: mutate in place via interior mutability (no new allocation).
                            c.obj.set_field(idx, newval.clone());
                            None
                        }
                    };
                    if let Some((type_idx, variant, mut fields)) = cow {
                        fields[idx] = newval;
                        f.write(
                            target,
                            Value::Composite(Composite {
                                type_idx,
                                variant,
                                obj: Obj::new(fields),
                            }),
                        );
                    }
                    f.pc += 1;
                }
                Instr::NewEnum {
                    dst,
                    ty,
                    variant,
                    ref arg_regs,
                } => {
                    let type_idx =
                        construction_type(module, &resolver, &mut state, ty, func_id, pcu, limits)?;
                    let f = top(&mut state);
                    let mut payload = Vec::with_capacity(arg_regs.len());
                    for r in arg_regs {
                        payload.push(f.read(*r, pcu)?.clone());
                    }
                    let obj = Obj::new(payload);
                    f.write(
                        dst,
                        Value::Composite(Composite {
                            type_idx,
                            variant: u32::from(variant),
                            obj,
                        }),
                    );
                    f.pc += 1;
                }
                Instr::GetTag { dst, src } => {
                    let f = top(&mut state);
                    let tag = {
                        let sv = f.read(src, pcu)?;
                        let c = sv.as_composite().ok_or(VmError::CompositeRuntime {
                            func: func_id,
                            pc: pcu,
                            what: "GetTag on a non-composite",
                        })?;
                        i64::from(c.variant)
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
                    let f = top(&mut state);
                    let v = {
                        let sv = f.read(src, pcu)?;
                        let c = sv.as_composite().ok_or(VmError::CompositeRuntime {
                            func: func_id,
                            pc: pcu,
                            what: "GetPayload on a non-composite",
                        })?;
                        // Runtime guard: the value must actually hold the named variant.
                        if c.variant != u32::from(variant) {
                            return Err(VmError::CompositeRuntime {
                                func: func_id,
                                pc: pcu,
                                what: "GetPayload variant tag mismatch",
                            });
                        }
                        c.obj
                            .field(slot as usize)
                            .ok_or(VmError::CompositeRuntime {
                                func: func_id,
                                pc: pcu,
                                what: "payload slot out of range",
                            })?
                    };
                    f.write(dst, v);
                    f.pc += 1;
                }
                Instr::MatchDispatch {
                    scrutinee,
                    ref arms,
                    default,
                } => {
                    let f = top(&mut state);
                    let tag = {
                        let sv = f.read(scrutinee, pcu)?;
                        let c = sv.as_composite().ok_or(VmError::CompositeRuntime {
                            func: func_id,
                            pc: pcu,
                            what: "match on a non-composite",
                        })?;
                        c.variant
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
                        let sig = verified.sig_id(func).ok_or(VmError::InstanceNotFound {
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
                        let ExecState { stack, steps, .. } = &mut state;
                        let caller_tenv = stack.last().map_or(&[][..], |f| f.tenv_slice());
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
                        let sig =
                            verified
                                .instance_sig(func, &env)
                                .ok_or(VmError::InstanceNotFound {
                                    func: func_id,
                                    pc: pcu,
                                })?;
                        (sig, Some(Rc::new(env)))
                    };
                    let f = top(&mut state);
                    f.write(
                        dst,
                        Value::Func(FuncValue {
                            func: func.0,
                            sig,
                            targs: env,
                            env: None,
                        }),
                    );
                    f.pc += 1;
                }
                Instr::CallIndirect { base, argc, callee } => {
                    let fv = match top(&mut state).read(callee, pcu)? {
                        Value::Func(fv) => fv.clone(),
                        other => {
                            return Err(VmError::NotCallable {
                                func: func_id,
                                pc: pcu,
                                found: other.ty(),
                            })
                        }
                    };
                    // As `Call`: the argument window, plus the callee environment copied into the new frame, are
                    // charged before any argument is read.
                    charge_steps(
                        &mut state.steps,
                        limits,
                        u64::from(argc) + fv.n_targs() as u64,
                    )?;
                    // A plain function value calls a plain function; a closure instance runs its closure body.
                    let want = if fv.env.is_some() {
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
                    let mut argvals = Vec::with_capacity(argc as usize);
                    {
                        let caller = state.stack.last().expect("caller frame");
                        for i in 0..u32::from(argc) {
                            argvals.push(caller.read(Reg(base.0 + i), pcu)?.clone());
                        }
                    }
                    // Call boundary against the callee's signature identity: constant-time id comparisons.
                    let (eparams, _) =
                        verified
                            .func_type(fv.sig)
                            .ok_or(VmError::InstanceNotFound {
                                func: func_id,
                                pc: pcu,
                            })?;
                    if eparams.len() != argvals.len() {
                        return Err(VmError::NotCallable {
                            func: func_id,
                            pc: pcu,
                            found: ValTy::Func(fv.sig),
                        });
                    }
                    for (i, (v, expected)) in argvals.iter().zip(eparams).enumerate() {
                        if v.ty() != *expected {
                            return Err(VmError::ArgTypeMismatch {
                                func: func_id,
                                pc: pcu,
                                arg: i as u16,
                                expected: *expected,
                                found: v.ty(),
                            });
                        }
                    }
                    top(&mut state).pc = pc + 1;
                    let mut callee_frame = admitted_frame(
                        &state,
                        FuncIdx(fv.func),
                        target.num_registers,
                        base,
                        limits,
                    )?;
                    // The value's closed type environment becomes the activation's, shared (charged above as `n_targs`).
                    callee_frame.tenv = fv.targs.clone();
                    for (i, v) in argvals.into_iter().enumerate() {
                        callee_frame.write(Reg(i as u32), v);
                    }
                    // The called value is the activation's callee (a root held by the frame, never a heap edge).
                    callee_frame.callee = Some(fv);
                    state.push(callee_frame, limits)?;
                }
                Instr::LoadSelf { dst } => {
                    // The active callee: the value this activation was called through (for a closure body, the
                    // closure instance itself — no copy, no heap edge); for a direct call of a plain function `f`
                    // under `τ`, the plain function value (`f`, `τ`), typed by the signature identity verification
                    // interned for that executable instance and sharing the frame's environment (no copy). Never
                    // fabricates an identity.
                    let f = top(&mut state);
                    if let Some(me) = f.callee.clone() {
                        f.write(dst, Value::Func(me));
                        f.pc += 1;
                        return Ok(Flow::Continue);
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
                    let sig = match &f.tenv {
                        None => verified.sig_id(f.func),
                        Some(env) => verified.instance_sig(f.func, env),
                    }
                    .ok_or(VmError::InstanceNotFound {
                        func: func_id,
                        pc: pcu,
                    })?;
                    let me = f.func.0;
                    let targs = f.tenv.clone();
                    f.write(
                        dst,
                        Value::Func(FuncValue {
                            func: me,
                            sig,
                            targs,
                            env: None,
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
                        verified, module, &resolver, &mut state, func, targs, caps, func_id, pcu,
                        limits,
                    )?;
                    let f = top(&mut state);
                    f.write(dst, Value::Func(fv));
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
                        verified, module, &resolver, &mut state, func, targs, caps, func_id, pcu,
                        limits,
                    )?;
                    register_cleanup(&mut state, CleanupEntry::Closure(fv), limits)?;
                    top(&mut state).pc += 1;
                }
                Instr::CleanupPushDispose { handle, ty } => {
                    let h = match top(&mut state).read(handle, pcu)? {
                        Value::Handle(h) if h.ty == ty => *h,
                        _ => {
                            return Err(VmError::CleanupStructure {
                                func: func_id,
                                pc: pcu,
                                what: "disposal operand is not a handle of the entry's type",
                            })
                        }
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
                    let base = state.stack.last().map_or(0, |f| f.cleanup_base);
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
                        Some(r) => match top(&mut state).read(r, pcu)? {
                            Value::Error(e) => Some(Rc::clone(e)),
                            _ => {
                                return Err(VmError::CleanupStructure {
                                    func: func_id,
                                    pc: pcu,
                                    what: "cleanup-run context is not an Error",
                                })
                            }
                        },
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
                                host, verified, module, instances, &mut state, out, limits, handle,
                                disposer, func_id, pcu,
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
                            let f = top(&mut state);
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
                    let f = state.stack.last().expect("current frame");
                    let (Value::Error(p), Value::Error(c)) =
                        (f.read(primary, pcu)?, f.read(secondary, pcu)?)
                    else {
                        return Err(VmError::CleanupStructure {
                            func: func_id,
                            pc: pcu,
                            what: "error aggregation operand is not an Error",
                        });
                    };
                    let (p, c) = (Rc::clone(p), Rc::clone(c));
                    // `1 + s` steps (the secondaries copied), charged before the allocation.
                    charge_steps(&mut state.steps, limits, p.copy_cost())?;
                    let v = crate::resources::ErrorObj::append(
                        &p,
                        &c,
                        limits.max_error_secondaries,
                        limits.max_error_weight,
                    );
                    let f = top(&mut state);
                    f.write(dst, Value::Error(Rc::new(v)));
                    f.pc += 1;
                }
                Instr::GetCapture { dst, idx } => {
                    // A copy of the active closure's capture slot `idx` (range-checked by verification).
                    let f = top(&mut state);
                    let v = f
                        .callee
                        .as_ref()
                        .and_then(|c| c.env.as_ref())
                        .and_then(|env| env.field(usize::from(idx)))
                        .ok_or(VmError::InstanceNotFound {
                            func: func_id,
                            pc: pcu,
                        })?;
                    f.write(dst, v);
                    f.pc += 1;
                }
                // A new cell holding a copy of `src` (one step, the base step; a fresh identity-bearing object).
                Instr::CellNew { dst, src, .. } => {
                    let f = top(&mut state);
                    let v = f.read(src, pcu)?.clone();
                    f.write(dst, Value::Cell(Obj::new(vec![v])));
                    f.pc += 1;
                }
                // A copy of the cell's content.
                Instr::CellGet { dst, cell } => {
                    let f = top(&mut state);
                    let Value::Cell(c) = f.read(cell, pcu)? else {
                        return Err(VmError::TypeError {
                            func: func_id,
                            pc: pcu,
                            expected: ValTy::Cell,
                            found: f.read(cell, pcu)?.ty(),
                        });
                    };
                    let v = c.field(0).ok_or(VmError::InstanceNotFound {
                        func: func_id,
                        pc: pcu,
                    })?;
                    f.write(dst, v);
                    f.pc += 1;
                }
                // Replaces the cell's content with a copy of `src`. The previous content is released after the write (its
                // release is iterative, like every other).
                Instr::CellSet { cell, src } => {
                    let f = top(&mut state);
                    let v = f.read(src, pcu)?.clone();
                    let Value::Cell(c) = f.read(cell, pcu)?.clone() else {
                        return Err(VmError::TypeError {
                            func: func_id,
                            pc: pcu,
                            expected: ValTy::Cell,
                            found: f.read(cell, pcu)?.ty(),
                        });
                    };
                    let old = c.set_field(0, v);
                    f.pc += 1;
                    drop(old);
                }
            }
            Ok(Flow::Continue)
        })();
        // The unwinding advances only when it starts or continues (a panic) or when a cleanup it invoked returns; a
        // cleanup it invoked otherwise runs like any code.
        match flow {
            Ok(Flow::Continue) => continue,
            Ok(Flow::Done(v)) => {
                if unwind.is_some() {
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
                    return Err(VmError::CleanupStructure {
                        func: entry.0,
                        pc: 0,
                        what: "an unwinding cleanup frame returned outside unwinding",
                    });
                };
                if let Some(e) = cleanup_error(&v) {
                    u.record(Secondary::CleanupError(e), limits);
                }
            }
            Err(e) if e.class() == TerminationClass::ControlledPanic => match unwind.as_mut() {
                None => {
                    // The cleanup on an exit path whose body (or disposer) panicked tells what error was in flight.
                    let context = state.panic_context.take().or_else(|| {
                        state.stack.iter().rev().find_map(|f| match &f.kind {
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
                    let Some(floor) = state
                        .stack
                        .iter()
                        .rposition(|f| matches!(f.kind, FrameKind::CleanupUnwind))
                    else {
                        let u = unwind.take().expect("unwinding");
                        return Err(u.finish(Some(VmError::CleanupStructure {
                            func: entry.0,
                            pc: 0,
                            what: "a panic while unwinding outside an unwinding cleanup",
                        })));
                    };
                    u.nest(floor);
                }
            },
            Err(e) => {
                // Resource-limit or integrity failure: the run ends now; no further cleanup runs.
                return Err(match unwind.take() {
                    Some(u) => u.finish(Some(e)),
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
                    return Err(u.finish(None));
                }
                Err(e) => {
                    let u = unwind.take().expect("unwinding");
                    return Err(u.finish(Some(e)));
                }
            }
        }
    }
}

/// What one interpreted instruction leads to.
enum Flow {
    /// Execution continues with the next instruction.
    Continue,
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
    fn finish(self, terminated_by: Option<VmError>) -> VmError {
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
fn cleanup_error(v: &Value) -> Option<Rc<ErrorObj>> {
    match v {
        Value::Composite(c) if c.variant == 1 => match c.obj.field(0) {
            Some(Value::Error(e)) => Some(e),
            _ => None,
        },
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
        let next = if u.top_has_pending() {
            u.pending.pop()
        } else {
            None
        };
        if let Some((entry, func, pc)) = next {
            charge_steps(&mut state.steps, limits, 1)?;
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
                                if let Some(e) = cleanup_error(&v) {
                                    u.record(Secondary::CleanupError(e), limits);
                                }
                            }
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
            let base = state.stack[top].cleanup_base;
            let n = state.cleanups.len().saturating_sub(base);
            charge_steps(&mut state.steps, limits, n as u64)?;
            let popped = state.pop().expect("the top frame exists");
            if !matches!(popped.kind, FrameKind::Ordinary) {
                // The cleanup whose body was running when the panic happened has completed (failed).
                state.live_entries = state.live_entries.saturating_sub(1);
            }
            let (func, pc) = (popped.func.0, popped.pc as u32);
            drop(popped); // its registers are released before its cleanups run
                          // The frame's segment moves (in order, without an intermediate vector) to the top level's pending entries.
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

/// Builds a frame only after admitting it: frame size, call depth and the aggregate of active registers are checked
/// before the frame's registers are allocated (every frame of a run is built here).
fn admitted_frame(
    state: &ExecState,
    func: FuncIdx,
    num_registers: u32,
    return_dst: Reg,
    limits: &Limits,
) -> Result<Frame, VmError> {
    state.admit_frame(func, num_registers, limits)?;
    Frame::new(func, num_registers, return_dst, limits)
}

/// Charges `n` execution steps under the run's step policy, before the work they account for. Finite mode: checked
/// addition — a charge that would pass the budget (or overflow the counter) is `StepBudgetExceeded`; never a saturated
/// or renewed budget. Ordinary mode: nothing is counted. Every step charge of the VM goes through this function.
#[inline]
pub(crate) fn charge_steps(steps: &mut u64, limits: &Limits, n: u64) -> Result<(), VmError> {
    if let StepPolicy::Finite(budget) = limits.steps {
        let max = budget.get();
        match steps.checked_add(n) {
            Some(total) => {
                *steps = total;
                if total > max {
                    return Err(VmError::StepBudgetExceeded { max });
                }
            }
            None => return Err(VmError::StepBudgetExceeded { max }),
        }
    }
    Ok(())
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
    fv: FuncValue,
    kind: FrameKind,
    dst: Reg,
    func_id: u32,
    pcu: u32,
    limits: &Limits,
) -> Result<(), VmError> {
    charge_steps(&mut state.steps, limits, fv.n_targs() as u64)?;
    let target = module
        .functions
        .get(fv.func as usize)
        .filter(|t| t.kind == FunctionKind::ClosureBody && t.params_ty.is_empty())
        .ok_or(VmError::CleanupStructure {
            func: func_id,
            pc: pcu,
            what: "cleanup entry is not a zero-parameter closure body",
        })?;
    let mut frame = admitted_frame(state, FuncIdx(fv.func), target.num_registers, dst, limits)?;
    frame.tenv = fv.targs.clone();
    frame.callee = Some(fv);
    frame.kind = kind;
    state.push(frame, limits)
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
            let ExecState { stack, steps, .. } = state;
            let tenv = stack.last().map_or(&[][..], |f| f.tenv_slice());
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
    disposing: Option<Box<dyn std::any::Any>>,
) -> Result<Value, VmError> {
    let ret = verified
        .native_ret(idx as usize)
        .ok_or(VmError::NativeNotFound {
            func: func_id,
            pc: pcu,
            native: idx,
        })?;
    let ExecState { handles, steps, .. } = state;
    let mut ctx = NativeCtx {
        type_defs: &module.type_defs,
        instances,
        out,
        ret,
        handles,
        limits,
        steps,
        disposing,
    };
    match host.call(idx as usize, args, &mut ctx) {
        None => Err(VmError::NativeNotFound {
            func: func_id,
            pc: pcu,
            native: idx,
        }),
        Some(Err(fail)) => Err(native_fail_to_vm(fail, func_id, pcu, limits)),
        Some(Ok(v)) => Ok(v),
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
    if host.handle_type(handle.ty).map(|t| t.disposer) != Some(disposer) {
        return Err(VmError::NativeArgumentContract {
            func: func_id,
            pc: pcu,
        });
    }
    let released = state.handles.release(handle).ok();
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
        released,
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
) -> Result<FuncValue, VmError> {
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
        let ExecState { stack, steps, .. } = state;
        let caller_tenv = stack.last().map_or(&[][..], |f| f.tenv_slice());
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
    // The captured values, copied from definitely initialized registers (verified), in slot order.
    let mut captured = Vec::with_capacity(caps.len());
    {
        let f = state.stack.last().expect("current frame");
        for r in caps {
            captured.push(f.read(*r, pcu)?.clone());
        }
    }
    // Every evaluation allocates a new instance, including the zero-capture case (the object-id space
    // is exhausted only after 2^64 allocations, as for composites).
    let env = Obj::new(captured);
    Ok(FuncValue {
        func: func.0,
        sig,
        targs: tenv,
        env: Some(env),
    })
}

/// Registers a cleanup entry for the current frame (v6), after checking `max_cleanup_entries` — before anything is
/// allocated.
fn register_cleanup(
    state: &mut ExecState,
    entry: CleanupEntry,
    limits: &Limits,
) -> Result<(), VmError> {
    check_cleanup_capacity(state, limits)?;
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

fn top_and_steps(state: &mut ExecState) -> (&mut Frame, &mut u64) {
    let ExecState { stack, steps, .. } = state;
    (
        stack.last_mut().expect("non-empty stack while running"),
        steps,
    )
}

fn top(state: &mut ExecState) -> &mut Frame {
    state
        .stack
        .last_mut()
        .expect("non-empty stack while running")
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
        let v = verify(m, &reg).expect("module verifies");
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
        let v = verify(m, &reg).expect("module verifies");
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
        let v = verify(&m, &reg).expect("verifies");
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
            let v = verify(&m, &reg).expect("verifies");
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
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "Point".to_string(),
            params: vec![],
            fields: vec![("x".to_string(), TypeExpr::Prim(PrimTy::Int))],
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
            Instr::Call {
                func: FuncIdx(1),
                base: Reg(0),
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
        let v = verify(&m, &reg).expect("verifies");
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
        let v = verify(&m, &reg).expect("verifies");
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
        let v = verify(&m, &empty).expect("verifies");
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
        let v = verify(&m, &reg).expect("verifies");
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
        let v = verify(&m, &reg).expect("verifies (return type is a VM obligation)");
        // cond = true → returns the Int branch: accepted.
        let mut out = std::io::sink();
        assert_eq!(
            execute(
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
        let err = execute(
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
        let v = verify(&m, &reg).expect("verifies");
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
                ctx.out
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
        let v = verify(&m, &reg).expect("verifies");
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
        let v = verify(&m, &reg).expect("verifies (call arg type is a VM obligation)");
        let mut out = std::io::sink();
        // cond = true → Int argument: the call succeeds and the identity callee returns it.
        assert_eq!(
            execute(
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
        let err = execute(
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
        let v = verify(m, &reg).expect("the module verifies");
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
        let v = verify(&m, &reg).expect("verifies");
        assert_eq!(
            execute(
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
