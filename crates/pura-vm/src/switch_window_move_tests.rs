//! The switch window's `SwFrame` view and its `Move` paths (path probes, results, exact step totals).
use crate::exec::{SWITCH_WINDOW_ENTRIES, WINDOW_GENERAL_MOVES, WINDOW_OBJECT_MOVES};
use crate::switch_window_frame_tests::run;

/// A self call passes a `String` argument: its staging `Move` has a heap-object source.
const OBJ_ARG: &str = "fn deep(d: Int, tag: String) -> Int {\n    if d == 0 {\n        return 0\n    }\n    let r = deep(d - 1, tag)\n    return r + 1\n}\nfn main() {\n    let s = \"ab\"\n    print(deep(30, s))\n    print(s)\n}\n";
/// A self call passes a `Bool` argument: its staging `Move` takes the cold general move.
const BOOL_ARG: &str = "fn h(d: Int, b: Bool) -> Int {\n    if d == 0 {\n        if b {\n            return 1\n        }\n        return 2\n    }\n    return h(d - 1, b) + 1\n}\nfn main() { print(h(10, true)) }\n";

fn least_budget(src: &str, shadow_off: bool) -> u64 {
    let (mut lo, mut hi) = (0u64, 1u64 << 20);
    assert!(run(src, Some(hi), shadow_off).0.starts_with("Ok"));
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if run(src, Some(mid), shadow_off)
            .0
            .contains("StepBudgetExceeded")
        {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

fn check(
    src: &str,
    out_expected: &str,
    probe: &'static std::thread::LocalKey<std::cell::Cell<u64>>,
) {
    for shadow_off in [true, false] {
        let total = least_budget(src, shadow_off);
        for budget in [None, Some(1_000_000)] {
            probe.with(|c| c.set(0));
            SWITCH_WINDOW_ENTRIES.with(|c| c.set(0));
            let (res, out, steps) = run(src, budget, shadow_off);
            assert!(res.starts_with("Ok"), "result: {res}");
            assert_eq!(out, out_expected, "output");
            assert!(
                SWITCH_WINDOW_ENTRIES.with(std::cell::Cell::get) > 0,
                "the switch window ran"
            );
            assert!(
                probe.with(std::cell::Cell::get) > 0,
                "the probed Move path ran"
            );
            if budget.is_some() {
                assert_eq!(steps, total, "final counter = the least succeeding budget");
            }
        }
    }
}

/// A heap-object argument is staged in the switch window by the direct reference move (`WINDOW_OBJECT_MOVES` > 0),
/// with the right result and the string still alive afterwards; the step total equals the least succeeding budget.
/// Known mutant: the direct path skips the move (the callee then reads a stale or uninitialized register).
#[test]
fn a_heap_object_argument_moves_by_reference_in_the_switch_window() {
    check(OBJ_ARG, "30\nab\n", &WINDOW_OBJECT_MOVES);
}

/// A `Bool` argument takes the cold general move through the reborrowed `HotFrame` (`WINDOW_GENERAL_MOVES` > 0).
#[test]
fn a_bool_argument_takes_the_cold_general_move_in_the_switch_window() {
    check(BOOL_ARG, "11\n", &WINDOW_GENERAL_MOVES);
}
