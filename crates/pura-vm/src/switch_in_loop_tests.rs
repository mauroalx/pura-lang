//! Proven calls and returns switched inside the simple loop (the window over the whole register storage).
//! Each test runs the same module with shadow mode off (release behaviour: the in-loop switch is eligible; path probe
//! `IN_LOOP_SWITCHES` non-zero) and on (the switch is never eligible: the driver's arms run, probe zero), and requires the
//! same outcome and the same final step counter at every budget and limit — the in-loop switch performs the driver's
//! charges, checks and effects in the same order.

use pura_bytecode::{
    verify, BytecodeModule, CmpOp, CodeOffset, Const, ConstIdx, FuncIdx, FunctionChunk, Instr,
    NumBinOp, PrimTy, Reg, TypeExpr,
};

use crate::error::VmError;
use crate::exec::{
    IN_LOOP_SWITCHES, NO_SHADOW, SELF_CALL_ENTRIES, SHADOW_CHECKS, SWITCH_WINDOW_ENTRIES,
};
use crate::limits::Limits;
use crate::native::NativeHost;
use crate::value::Value;

fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
}
fn call(f: u32, base: u32, argc: u16, dst: u32) -> Instr {
    Instr::Call {
        func: FuncIdx(f),
        base: Reg(base),
        argc,
        dst: Reg(dst),
        targs: vec![],
    }
}
fn func(name: &str, params: usize, regs: u32, code: Vec<Instr>) -> FunctionChunk {
    let mut f = FunctionChunk::new(name, params as u16);
    f.params_ty = vec![int(); params];
    f.ret_ty = int();
    f.num_registers = regs;
    f.code = code;
    f
}
fn ret(r: u32) -> Instr {
    Instr::Return { src: Some(Reg(r)) }
}

/// main() { r0 = 7; r0 = a(r0); r0 = a(r0); return r0 } ; a(x) { r1 = x; r0 = b(r1); return r0 } ; b(y) { return y }
/// Steps: LoadConst 1; twice (Call 1 + 1; Move 1; Call 1 + 1; b's Return 1; a's Return 1); main's Return 1 (entry:
/// general) = 16. The first call of `a` grows the storage (main has one register, `a` two), so it is not eligible and
/// runs in the driver's arm; the second call of `a`, both calls of `b` and the four non-entry returns switch in the loop.
fn chain() -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(7));
    m.functions.push(func(
        "main",
        0,
        1,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            call(1, 0, 1, 0),
            call(1, 0, 1, 0),
            ret(0),
        ],
    ));
    m.functions.push(func(
        "a",
        1,
        2,
        vec![
            Instr::Move {
                dst: Reg(1),
                src: Reg(0),
            },
            call(2, 1, 1, 0),
            ret(0),
        ],
    ));
    m.functions.push(func("b", 1, 1, vec![ret(0)]));
    m
}

/// main() { r0 = 7; r0 = f(r0); return r0 } ; f(n) { r0 = f(n); return r0 } (unbounded: ends at a limit).
fn recursion() -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(7));
    m.functions.push(func(
        "main",
        0,
        1,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            call(1, 0, 1, 0),
            ret(0),
        ],
    ));
    m.functions
        .push(func("f", 1, 1, vec![call(1, 0, 1, 0), ret(0)]));
    m
}

/// Runs function 0 under `limits` with shadow mode off or on; returns the outcome, the final step counter (metered
/// runs) and the in-loop switch counts (calls, returns).
fn run(
    m: &BytecodeModule,
    limits: &Limits,
    shadow_off: bool,
) -> (Result<Value, VmError>, u64, (u64, u64)) {
    let host = NativeHost::new();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    NO_SHADOW.with(|c| c.set(shadow_off));
    IN_LOOP_SWITCHES.with(|c| c.set((0, 0)));
    let r = crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut std::io::sink(), limits);
    let sw = IN_LOOP_SWITCHES.with(std::cell::Cell::get);
    NO_SHADOW.with(|c| c.set(false));
    (r, crate::exec::test_hooks::last_steps(), sw)
}

fn metered(budget: u64) -> Limits {
    Limits {
        steps: crate::StepPolicy::finite(budget).unwrap(),
        ..Limits::default()
    }
}

#[test]
fn switched_calls_and_returns_match_the_driver_arms_at_every_budget() {
    let m = chain();
    for budget in 0..=17 {
        let (r_off, s_off, sw_off) = run(&m, &metered(budget), true);
        let (r_on, s_on, sw_on) = run(&m, &metered(budget), false);
        assert_eq!((&r_off, s_off), (&r_on, s_on), "budget {budget}");
        // Shadow mode switches exactly as release builds (and re-checks the evidence in the loop).
        assert_eq!(sw_on, sw_off, "budget {budget}");
        if budget >= 16 {
            assert_eq!(r_off, Ok(Value::Int(7)));
            assert_eq!(s_off, 16);
            // No call here is a self call and no return goes to a frame of the same function, so every
            // call and return runs in the driver's arms.
            assert_eq!(sw_off, (0, 0), "budget {budget}");
        } else {
            assert_eq!(r_off, Err(VmError::StepBudgetExceeded { max: budget }));
        }
    }
    // Unmetered: same result, same switches.
    let (r, _, sw) = run(&m, &Limits::default(), true);
    assert_eq!((r, sw), (Ok(Value::Int(7)), (0, 0)));
}

#[test]
fn switched_calls_report_the_depth_limit_exactly_as_the_driver_arm() {
    let m = recursion();
    // The record buffer grows by doubling from 8 but never past the depth limit, so the call at the limit always finds
    // it full: that call is never eligible and its refusal runs in the driver's arm. Calls made while the buffer is
    // full (len == capacity: here len 8 for depth 10) also run there. Call 1 (main -> f) is not a self call
    // and runs in the driver's arm. Call 2 (the first self call) is committed by the extension entry, and so
    // is every self call the loop leaves. Expected in-loop calls: depth 2 -> 0, 3 -> 0, 10 -> 6 (calls 3..7 and 9).
    for (depth, in_loop) in [(2_u32, 0_u64), (3, 0), (10, 6)] {
        let lim = Limits {
            max_call_depth: depth,
            ..metered(1_000)
        };
        let (r_off, s_off, sw_off) = run(&m, &lim, true);
        let (r_on, s_on, sw_on) = run(&m, &lim, false);
        assert_eq!(r_off, Err(VmError::CallDepthExceeded { max: depth }));
        // LoadConst 1, then `depth` calls of 1 + argc 1 each, the last charged and refused by the depth check.
        assert_eq!(s_off, 1 + 2 * u64::from(depth));
        assert_eq!((&r_off, s_off), (&r_on, s_on), "depth {depth}");
        assert_eq!(sw_off, (in_loop, 0), "depth {depth}");
        assert_eq!(sw_on, sw_off, "depth {depth}");
    }
}

#[test]
fn switched_calls_report_the_aggregate_register_limit_exactly_as_the_driver_arm() {
    let m = recursion();
    // main has 1 register and each f 1: at most `max` active registers, so call number `max` is refused — inside the
    // loop (charged, counted, then refused by the aggregate check) because the record buffer is not full then. Calls at
    // len == capacity (8, 16) run in the driver's arm (record growth). Call 1 (main -> f) is not a self
    // call and runs in the driver's arm. Call 2 (the first self call) is committed by the extension entry.
    // Expected in-loop calls: 2 -> 0, 5 -> 3, 20 -> 16.
    // The refused call is no longer switched (the admission bound sends it to the driver's arm, which charges
    // and refuses it with the same result and steps): 2 -> 0, 5 -> 2, 20 -> 15.
    for (max, in_loop) in [(2_u64, 0_u64), (5, 2), (20, 15)] {
        let lim = Limits {
            max_total_registers: max,
            max_frame_registers: 2,
            max_call_depth: 1_000,
            ..metered(10_000)
        };
        let (r_off, s_off, sw_off) = run(&m, &lim, true);
        let (r_on, s_on, sw_on) = run(&m, &lim, false);
        assert_eq!(r_off, Err(VmError::TotalFrameRegistersExceeded { max }));
        assert_eq!((&r_off, s_off), (&r_on, s_on), "max {max}");
        assert_eq!(sw_off, (in_loop, 0), "max {max}");
        assert_eq!(sw_on, sw_off, "max {max}");
    }
}

fn k(dst: u32, c: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(dst),
        k: ConstIdx(c),
    }
}

/// main() { r0 = 3; r1 = s(r0); r0 = 3; r1 = s(r0); return r1 } ;
/// s(n) { if n == 0 { return n } ; r3 = n - 1; r0 = s(r3); return r0 }.
/// Steps: main 1 + 2 + 1 + 2 + 1 = 7; s(n > 0) 8 + s(n - 1); s(0) 4; s(3) = 28, twice: 63.
/// main -> s is a `CallFast` (driver's arm) and s -> main a return to another function (driver's arm). In the first run
/// every self call reaches a new storage high-water (not eligible: growth, committed by the extension entry); the three
/// returns to a frame of `s` switch in the loop. In the second run the storage holds every window: the first self call
/// is committed by the extension entry, the other two and the three returns switch in the loop. In-loop
/// (calls, returns) = (2, 6).
fn countdown() -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.consts.intern(Const::Int(3));
    m.consts.intern(Const::Int(0));
    m.consts.intern(Const::Int(1));
    m.functions.push(func(
        "main",
        0,
        2,
        vec![k(0, 0), call(1, 0, 1, 1), k(0, 0), call(1, 0, 1, 1), ret(1)],
    ));
    m.functions.push(func(
        "s",
        1,
        4,
        vec![
            k(1, 1),
            Instr::IntCmp {
                op: CmpOp::Eq,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::JumpIfFalse {
                cond: Reg(2),
                target: CodeOffset(4),
            },
            ret(0),
            k(1, 2),
            Instr::IntArith {
                op: NumBinOp::Sub,
                dst: Reg(3),
                a: Reg(0),
                b: Reg(1),
            },
            call(1, 3, 1, 0),
            ret(0),
        ],
    ));
    m
}

#[test]
fn self_calls_and_same_function_returns_switch_in_the_loop_and_match_the_driver_arms_at_every_budget(
) {
    let m = countdown();
    for budget in 0..=64 {
        let (r_off, s_off, sw_off) = run(&m, &metered(budget), true);
        let (r_on, s_on, sw_on) = run(&m, &metered(budget), false);
        assert_eq!((&r_off, s_off), (&r_on, s_on), "budget {budget}");
        // Shadow mode switches exactly as release builds (and re-checks the evidence in the loop).
        assert_eq!(sw_on, sw_off, "budget {budget}");
        if budget >= 63 {
            assert_eq!(r_off, Ok(Value::Int(0)));
            assert_eq!(s_off, 63);
            // Near the end of the budget the metered switch window leaves at a block start the budget no
            // longer covers (the driver runs on, exactly): at most the same in-loop switches, same result and steps.
            assert!(
                sw_off.0 <= 2 && sw_off.1 <= 6,
                "budget {budget}: {sw_off:?}"
            );
        } else {
            assert_eq!(r_off, Err(VmError::StepBudgetExceeded { max: budget }));
        }
    }
    let (r, _, sw) = run(&m, &Limits::default(), true);
    assert_eq!(
        (r, sw),
        (Ok(Value::Int(0)), (2, 6)),
        "unmetered: the same switches"
    );
    // A budget that covers every block: exactly the in-loop switches, in both shadow modes.
    for shadow_off in [true, false] {
        let (r, s, sw) = run(&m, &metered(1_000), shadow_off);
        assert_eq!((r, s, sw), (Ok(Value::Int(0)), 63, (2, 6)), "covered");
    }
}

/// The switch window runs exactly the functions with a proven self call. `chain` has none (every entry runs
/// the simple loop's window: probe 0, no in-loop switch); `countdown`'s `s` has one (its entries run the switch window), `main`
/// none. The release-mode instance (shadow off) and the shadow instance agree on the result and the steps.
#[test]
fn only_functions_with_a_proven_self_call_run_the_switch_window() {
    for (m, want_window, result) in [(chain(), false, 7_i64), (countdown(), true, 0)] {
        for shadow_off in [true, false] {
            SWITCH_WINDOW_ENTRIES.with(|c| c.set(0));
            let (r, _, sw) = run(&m, &metered(1_000), shadow_off);
            let windows = SWITCH_WINDOW_ENTRIES.with(std::cell::Cell::get);
            assert_eq!(r, Ok(Value::Int(result)));
            assert_eq!(windows > 0, want_window, "switch-window entries {windows}");
            if !want_window {
                assert_eq!(sw, (0, 0));
            }
        }
    }
}

/// Shadow builds re-check the evidence of the self calls and same-function returns that switch inside the
/// loop (the re-check counter is non-zero with shadow mode on and zero with it off), every self call outside the loop is
/// committed by the extension entry in both modes, and both modes agree on the result, the steps and the switches.
#[test]
fn shadow_mode_rechecks_inside_the_switch_window_and_agrees_with_release() {
    let m = countdown();
    let mut seen = Vec::new();
    for shadow_off in [true, false] {
        SHADOW_CHECKS.with(|c| c.set((0, 0)));
        SELF_CALL_ENTRIES.with(|c| c.set(0));
        SWITCH_WINDOW_ENTRIES.with(|c| c.set(0));
        let (r, s, sw) = run(&m, &metered(1_000), shadow_off);
        let checks = SHADOW_CHECKS.with(std::cell::Cell::get);
        let entries = SELF_CALL_ENTRIES.with(std::cell::Cell::get);
        let windows = SWITCH_WINDOW_ENTRIES.with(std::cell::Cell::get);
        assert_eq!((&r, s, sw), (&Ok(Value::Int(0)), 63, (2, 6)));
        // First run: three self calls (each a new storage high-water); second run: one.
        assert_eq!((entries, windows), (4, 4), "shadow off: {shadow_off}");
        if shadow_off || !cfg!(any(debug_assertions, feature = "shadow-evidence")) {
            // Shadow mode off, or not present in this build (release without `shadow-evidence`): no re-check.
            assert_eq!(checks, (0, 0), "shadow off: {shadow_off}");
        } else {
            assert_eq!(checks, sw, "every in-loop switch re-checked");
        }
        seen.push((r, s, sw));
    }
    assert_eq!(seen[0], seen[1]);
}
