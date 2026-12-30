//! The switch window's self-call admission bound (call depth, record capacity and aggregate registers as
//! eligibility; the commit without a failure path). Differential: the in-loop commit against the driver (the seam
//! `SELF_CALL_ADMIT_OFF` sends every in-loop self call to the driver), every budget, with the call-depth and the
//! aggregate-register limits reached while frames of the same function are switched in the loop.
use pura_bytecode::{verify, FuncIdx, Verified};

use crate::exec::{IN_LOOP_SWITCHES, NO_SHADOW};
use crate::frame::{ADMISSION_LIMIT_LEAVES, SELF_CALL_ADMIT_OFF};
use crate::switch_window_frame_tests::compile;
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// `a(40, 1)` grows the register storage (larger frames, to depth 41) and returns through the loop (the storage is kept);
/// its outermost frame then calls `b(200)`, which recurses in that storage, switched in the loop (no growth), until it
/// reaches the limit under test (frames overlap at their argument windows, so the aggregate register count grows faster
/// than the storage: the register limit is reached before the storage ends).
const GROW_THEN_DEEP: &str = "fn a(n: Int, go: Int) -> Int {\n    let x1 = n + 1\n    let x2 = x1 + 2\n    let x3 = x2 + 3\n    let x4 = x3 + 4\n    let x5 = x4 + 5\n    let x6 = x5 + 6\n    if n < 1 { return x6 - x1 }\n    let r = a(n - 1, 0)\n    if go > 0 { return r + b(200) }\n    return r + 1\n}\nfn b(n: Int) -> Int {\n    if n < 1 { return 0 }\n    return b(n - 1) + 1\n}\nfn main() {\n    print(a(40, 1))\n}\n";

/// (result, output, final counter, switched calls, limit leaves)
type Run = (String, String, u64, u64, u64);

fn run_l(v: &Verified<'_>, budget: Option<u64>, depth: u32, regs: u64, no_admit: bool) -> Run {
    let host = NativeHost::standard().with_collections();
    let main = v
        .module()
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut limits = Limits {
        max_frame_registers: 64,
        max_total_registers: regs,
        max_call_depth: depth,
        ..Limits::default()
    };
    if let Some(n) = budget {
        limits.steps = StepPolicy::Finite(StepBudget::new(n).expect("budget"));
    }
    let mut out: Vec<u8> = Vec::new();
    SELF_CALL_ADMIT_OFF.with(|c| c.set(no_admit));
    ADMISSION_LIMIT_LEAVES.with(|c| c.set(0));
    IN_LOOP_SWITCHES.with(|c| c.set((0, 0)));
    let res = crate::exec::execute(v, &host, FuncIdx(main), &[], &mut out, &limits);
    SELF_CALL_ADMIT_OFF.with(|c| c.set(false));
    (
        format!("{res:?}"),
        String::from_utf8_lossy(&out).into_owned(),
        crate::exec::test_hooks::last_steps(),
        IN_LOOP_SWITCHES.with(std::cell::Cell::get).0,
        ADMISSION_LIMIT_LEAVES.with(std::cell::Cell::get),
    )
}

/// Every budget 0..=N+1 and unbounded (N = the driver's final counter under a budget of 2^40 steps), shadow off and on:
/// result, output and final counter identical with the in-loop commit and with the driver; returns (switched calls,
/// limit leaves) of the in-loop runs.
fn sweep(v: &Verified<'_>, depth: u32, regs: u64) -> (u64, u64) {
    let n = run_l(v, Some(1 << 40), depth, regs, true).2;
    assert!(n > 500, "the program's step count: {n}");
    let (mut switched, mut leaves) = (0, 0);
    for shadow_off in [true, false] {
        NO_SHADOW.with(|c| c.set(shadow_off));
        for b in (0..=n + 1).map(Some).chain([None]) {
            let on = run_l(v, b, depth, regs, false);
            let off = run_l(v, b, depth, regs, true);
            assert_eq!(
                (&on.0, &on.1, on.2),
                (&off.0, &off.1, off.2),
                "budget {b:?} depth {depth} regs {regs} shadow_off {shadow_off}"
            );
            switched += on.3;
            leaves += on.4;
        }
        NO_SHADOW.with(|c| c.set(false));
    }
    (switched, leaves)
}

/// The call-depth limit reached in the loop (depth 50: `a(40, 1)` fits, `b(200)` above it does not), the unlimited case, and the
/// aggregate-register limit reached in the loop (the least `max_total_registers` of a search at which the driver
/// fails `b(200)` and the in-loop run sends a switched-shape call to the driver).
#[test]
fn admission_matches_driver() {
    let m = compile(GROW_THEN_DEEP);
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    // Unlimited: completes, switched in the loop, no limit leave.
    let ok = run_l(&v, None, 1024, 1_048_576, false);
    assert!(ok.0.starts_with("Ok") && ok.1 == "259\n", "{ok:?}");
    let (sw, lv) = sweep(&v, 1024, 1_048_576);
    assert!(sw > 1000 && lv == 0, "switched {sw}, limit leaves {lv}");
    // The depth limit.
    let d = run_l(&v, None, 50, 1_048_576, false);
    assert!(d.0.contains("CallDepthExceeded") && d.1.is_empty(), "{d:?}");
    let (sw, lv) = sweep(&v, 50, 1_048_576);
    // (whether the depth limit is reached inside the loop is not asserted here)
    eprintln!("R1L depth case: switched {sw}, limit leaves {lv}");
    assert!(sw > 1000, "switched {sw}");
    // The aggregate-register limit.
    // The least passing limit (searched in steps of 8) less 8: the run fails at its register peak, inside b(200).
    let ok_regs = (64..=4000)
        .step_by(8)
        .find(|&r| run_l(&v, None, 1024, r, true).0.starts_with("Ok"))
        .expect("a passing register limit");
    let regs = ok_regs - 8;
    let drv = run_l(&v, None, 1024, regs, true);
    assert!(
        drv.0.contains("TotalFrameRegistersExceeded") && drv.1.is_empty(),
        "{drv:?}"
    );
    let (sw, lv) = sweep(&v, 1024, regs);
    eprintln!("R1L register case (max_total_registers {regs}): switched {sw}, limit leaves {lv}");
    assert!(sw > 1000, "regs {regs}: switched {sw}");
}
