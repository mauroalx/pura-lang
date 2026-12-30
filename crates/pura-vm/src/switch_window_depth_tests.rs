//! The switch window's call-depth admission, reached at the limit with record capacity to spare.
//!
//! The record growth policy never reserves more records than `max_call_depth` (`reserve_record` clamps its target to
//! the limit, and the shrink only runs above a floor that the clamp already bounds), so in a production run the
//! window's admission `min(record capacity, max_call_depth)` equals the record capacity and its depth term is not
//! observable. The test seam `PREGROW_RECORDS` reserves records above the limit before the first frame (as a
//! different growth policy or an allocator handing out spare capacity would), so that a self call the window would
//! otherwise switch arrives at exactly `max_call_depth` with a free record: it must be refused there and raise
//! `CallDepthExceeded` at the same step as the driver path (`SELF_CALL_ADMIT_OFF`), for every budget.
use pura_bytecode::{verify, FuncIdx, Verified};

use crate::exec::{IN_LOOP_SWITCHES, NO_SHADOW};
use crate::frame::{
    ADMISSION_LIMIT_LEAVES, ENTRY_RECORD_CAP, PREGROW_RECORDS, SELF_CALL_ADMIT_OFF,
};
use crate::switch_window_frame_tests::compile;
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// `a(40, 1)` grows the register storage (frames of 12 registers, to depth 41) and returns; its outermost frame then
/// calls `b(200)`, which recurses inside that storage (every call of the switched shape: same function, no growth)
/// until the call-depth limit.
const GROW_THEN_DEEP: &str = "fn a(n: Int, go: Int) -> Int {\n    let x1 = n + 1\n    let x2 = x1 + 2\n    let x3 = x2 + 3\n    let x4 = x3 + 4\n    let x5 = x4 + 5\n    let x6 = x5 + 6\n    if n < 1 { return x6 - x1 }\n    let r = a(n - 1, 0)\n    if go > 0 { return r + b(200) }\n    return r + 1\n}\nfn b(n: Int) -> Int {\n    if n < 1 { return 0 }\n    return b(n - 1) + 1\n}\nfn main() {\n    print(a(40, 1))\n}\n";

const DEPTH: u32 = 50;

/// One run's observables and probes.
#[derive(Debug)]
struct Run {
    result: String,
    output: String,
    steps: u64,
    switched: u64,
    limit_leaves: u64,
    entry_cap: usize,
}

fn run(v: &Verified<'_>, budget: Option<u64>, pregrow: usize, no_admit: bool) -> Run {
    let host = NativeHost::standard().with_collections();
    let main = v
        .module()
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut limits = Limits {
        max_frame_registers: 64,
        max_total_registers: 1_048_576,
        max_call_depth: DEPTH,
        ..Limits::default()
    };
    if let Some(n) = budget {
        limits.steps = StepPolicy::Finite(StepBudget::new(n).expect("budget"));
    }
    let mut out: Vec<u8> = Vec::new();
    PREGROW_RECORDS.with(|c| c.set(pregrow));
    ENTRY_RECORD_CAP.with(|c| c.set(0));
    SELF_CALL_ADMIT_OFF.with(|c| c.set(no_admit));
    ADMISSION_LIMIT_LEAVES.with(|c| c.set(0));
    IN_LOOP_SWITCHES.with(|c| c.set((0, 0)));
    let res = crate::exec::execute(v, &host, FuncIdx(main), &[], &mut out, &limits);
    SELF_CALL_ADMIT_OFF.with(|c| c.set(false));
    PREGROW_RECORDS.with(|c| c.set(0));
    Run {
        result: format!("{res:?}"),
        output: String::from_utf8_lossy(&out).into_owned(),
        steps: crate::exec::test_hooks::last_steps(),
        switched: IN_LOOP_SWITCHES.with(std::cell::Cell::get).0,
        limit_leaves: ADMISSION_LIMIT_LEAVES.with(std::cell::Cell::get),
        entry_cap: ENTRY_RECORD_CAP.with(std::cell::Cell::get),
    }
}

/// Every budget 0..=N+1 and unbounded, shadow off and on: result, output and final counter identical with the window's
/// admission and with the driver.
fn sweep(v: &Verified<'_>, pregrow: usize, n: u64) {
    for shadow_off in [true, false] {
        NO_SHADOW.with(|c| c.set(shadow_off));
        for b in (0..=n + 1).map(Some).chain([None]) {
            let on = run(v, b, pregrow, false);
            let off = run(v, b, pregrow, true);
            assert_eq!(
                (&on.result, &on.output, on.steps),
                (&off.result, &off.output, off.steps),
                "budget {b:?} pregrow {pregrow} shadow_off {shadow_off}"
            );
        }
        NO_SHADOW.with(|c| c.set(false));
    }
}

#[test]
fn depth_admission_at_limit_matches_driver() {
    let m = compile(GROW_THEN_DEEP);
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let refused = format!("Err(CallDepthExceeded {{ max: {DEPTH} }})");

    // Production policy (no seam): the record capacity never exceeds the limit, so the depth term is not reached as
    // such (the call at the limit is refused by the capacity term, which the limit-leave probe does not count).
    let drv = run(&v, Some(1 << 40), 0, true);
    let win = run(&v, Some(1 << 40), 0, false);
    assert_eq!(drv.result, refused, "{drv:?}");
    assert_eq!(
        (&win.result, &win.output, win.steps),
        (&drv.result, &drv.output, drv.steps),
        "{win:?}"
    );
    assert!(win.switched > 40, "{win:?}");
    assert!(
        win.entry_cap <= DEPTH as usize,
        "record capacity above the limit without the seam: {win:?}"
    );
    assert_eq!(win.limit_leaves, 0, "{win:?}");
    let n = drv.steps;
    assert!(n > 500, "the program's step count: {n}");

    // Record capacity above the limit: one spare record (the boundary) and ten.
    for pregrow in [DEPTH as usize + 1, DEPTH as usize + 10] {
        let drv = run(&v, Some(1 << 40), pregrow, true);
        let win = run(&v, Some(1 << 40), pregrow, false);
        assert_eq!(drv.result, refused, "pregrow {pregrow}: {drv:?}");
        assert_eq!(
            drv.switched, 0,
            "pregrow {pregrow}: the driver run switched: {drv:?}"
        );
        // The seam took effect: the window ran with free records at and above the limit.
        assert!(win.entry_cap >= pregrow, "pregrow {pregrow}: {win:?}");
        // The contract: the call at the limit is refused with the driver's error, at the driver's step.
        assert_eq!(
            (&win.result, &win.output, win.steps),
            (&drv.result, &drv.output, drv.steps),
            "pregrow {pregrow}: the window's admission differs from the driver at the depth limit"
        );
        // ... and it was refused by the window's admission (shape eligible, a free record, the depth bound): exactly
        // the one call at the limit, after the descent was switched in the loop.
        assert_eq!(
            win.limit_leaves, 1,
            "pregrow {pregrow}: the call at the limit did not reach the window's depth admission: {win:?}"
        );
        assert!(win.switched > 40, "pregrow {pregrow}: {win:?}");
        sweep(&v, pregrow, n);
    }
}
