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

use pura_bytecode::{ops, ops::ArithError, FuncIdx, Instr, Reg, Verified};

use crate::error::VmError;
use crate::frame::{ExecState, Frame};
use crate::limits::Limits;
use crate::native::{NativeFailure, NativeHost};
use crate::value::Value;

fn arith_to_vm(e: ArithError, func: u32, pc: u32) -> VmError {
    match e {
        ArithError::IntOverflow => VmError::IntOverflow { func, pc },
        ArithError::DivByZero => VmError::DivByZero { func, pc },
        ArithError::RemByZero => VmError::RemByZero { func, pc },
    }
}

fn native_fail_to_vm(e: NativeFailure, func: u32, pc: u32) -> VmError {
    match e {
        NativeFailure::OutputWrite => VmError::OutputWriteFailed { func, pc },
        NativeFailure::NotPrintable { found } => VmError::NotPrintable { func, pc, found },
        NativeFailure::ReturnContract { expected, found } => VmError::NativeReturnContract {
            func,
            pc,
            expected,
            found,
        },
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
    let main_idx = module
        .functions
        .iter()
        .position(|f| f.name == "main")
        .ok_or(VmError::NoEntryPoint)?;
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
    let module = verified.module();
    // The host's contracts must match the registry the module was verified against — the executed
    // native implementation and the verified contract are then provably the same (no divergence).
    if host.registry() != *verified.natives() {
        return Err(VmError::NativeRegistryMismatch);
    }
    // Materialize the constant pool once (R5): `LoadConst` then clones a value (an `Rc` bump for a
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

    let mut state = ExecState::new();
    let mut frame0 = Frame::new(entry, entry_fn.num_registers, Reg(0), limits)?;
    for (i, v) in args.iter().enumerate() {
        frame0.write(Reg(i as u32), v.clone());
    }
    state.push(frame0, limits)?;

    loop {
        state.steps += 1;
        if state.steps > limits.max_steps {
            return Err(VmError::StepBudgetExceeded {
                max: limits.max_steps,
            });
        }
        let (func_id, pc) = {
            let f = state.stack.last().expect("non-empty stack while running");
            (f.func.0, f.pc)
        };
        let pcu = pc as u32;
        let instr = module.functions[func_id as usize].code[pc]; // `Instr` is Copy

        match instr {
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
                f.write(dst, Value::Bool(eq_ne(*av == *bv, ne)));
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
            } => {
                let callee = module
                    .functions
                    .get(func.0 as usize)
                    .expect("verified: callee index in range");
                // Evaluate arguments left to right from the caller's window [base, base+argc).
                let mut argvals = Vec::with_capacity(argc as usize);
                {
                    let caller = state.stack.last().expect("caller frame");
                    for i in 0..u32::from(argc) {
                        argvals.push(caller.read(Reg(base.0 + i), pcu)?.clone());
                    }
                }
                // The caller resumes after the call; advance its pc before entering the callee.
                top(&mut state).pc = pc + 1;
                // Validate the callee frame size before allocation; `dst` is where its result lands.
                let mut callee_frame = Frame::new(func, callee.num_registers, dst, limits)?;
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
                let result = match host.call(native.0 as usize, &argvals, out) {
                    None => {
                        return Err(VmError::NativeNotFound {
                            func: func_id,
                            pc: pcu,
                            native: native.0,
                        })
                    }
                    Some(Err(fail)) => return Err(native_fail_to_vm(fail, func_id, pcu)),
                    Some(Ok(v)) => v,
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
                let finished = state.pop().expect("returning frame"); // releases its references
                if state.stack.is_empty() {
                    // The entry frame returned → execution ends with its result.
                    return Ok(result);
                }
                // Write the result into the caller's return destination (its pc was already advanced).
                state
                    .stack
                    .last_mut()
                    .expect("caller frame")
                    .write(finished.return_dst, result);
            }
        }
    }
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
    use pura_bytecode::{verify, BytecodeModule, FunctionChunk, NativeRegistry};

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
        m.functions.push(f);
        m
    }

    #[test]
    fn trivial_main_runs_to_unit() {
        let m = main_only(vec![Instr::Return { src: None }], 0);
        assert_eq!(verified_run(&m, &Limits::default()).unwrap(), Value::Unit);
    }

    #[test]
    fn missing_main_is_no_entry_point() {
        let mut m = BytecodeModule::new();
        let mut f = FunctionChunk::new("notmain", 0);
        f.num_registers = 0;
        f.code = vec![Instr::Return { src: None }];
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
                ret: pura_bytecode::ValTy::Unit,
            },
            |_args, _out| Ok(Value::Int(1)), // returns Int, contract says Unit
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
}
