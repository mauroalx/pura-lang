//! The loop latch `IntAddJ` inside the switch window of a self-recursive function (`exec::run_window_l`).
//! A self call commits and enters the switch window, which runs the callee's body — its loop included — until the window
//! leaves; the latch there is the window's own instance of the fused `IntAdd` + `Jump`. In metered mode its steps are
//! the block accounting's (the `IntAdd` part is the arm's pc advance; the `Jump` part is dispatched at `pc + 1` through
//! its own arm); in unmetered mode the arm takes the backward jump itself. Both modes must equal the unfused two
//! instructions at every step budget, with and without shadow mode.

use crate::exec::{IN_LOOP_SWITCHES, NO_SHADOW, SWITCH_WINDOW_ENTRIES};
use crate::fusion_harness::{compile, differential, run};
use crate::{Limits, StepBudget, StepPolicy};

/// A self-recursive function whose body holds a counted loop. The outermost call (from `main`) runs in the driver's
/// window; each of the 6 self calls is committed by the driver's self-call entry, which enters the switch window on the
/// callee: `f(5)` .. `f(1)` run their loops there (5 latches each), `f(0)` returns at once, and the 6 returns to a frame
/// of `f` switch inside the window.
const SRC: &str = "fn f(n: Int) -> Int {\n    if n == 0 {\n        return 0\n    }\n    var s = 0\n    var i = 0\n    while i < 5 {\n        s = s + i * n\n        i = i + 1\n    }\n    return s + f(n - 1)\n}\nfn main() {\n    print(f(6))\n}\n";

/// Restores the shadow switch when dropped (also when an assertion unwinds).
struct Shadow;
impl Shadow {
    fn off(off: bool) -> Shadow {
        NO_SHADOW.with(|c| c.set(off));
        Shadow
    }
}
impl Drop for Shadow {
    fn drop(&mut self) {
        NO_SHADOW.with(|c| c.set(false));
    }
}

/// The switch windows entered, the in-loop switches (self calls, same-function returns) and the fused latches of one
/// fused run of [`SRC`] under `limits`.
fn window_counts(limits: &Limits) -> (u64, (u64, u64), u64) {
    let m = compile(SRC);
    SWITCH_WINDOW_ENTRIES.with(|c| c.set(0));
    IN_LOOP_SWITCHES.with(|c| c.set((0, 0)));
    let (o, hits) = run(&m, limits, true);
    assert_eq!(o.output, "210\n", "{o:?}");
    (
        SWITCH_WINDOW_ENTRIES.with(std::cell::Cell::get),
        IN_LOOP_SWITCHES.with(std::cell::Cell::get),
        hits[0],
    )
}

/// The switch window's loop latch equals its two instructions — result, output, errors with their pcs, step
/// count and the exact step boundary, at every step budget from 0 to the boundary + 1 — in metered and unmetered mode,
/// with shadow mode on and off; the switch window runs (entered at each of the 6 self calls, the 6 same-function returns
/// switched inside it) and the fused latch runs once per iteration (30 = 6 calls × 5, 25 of them in switch windows).
#[test]
fn the_switch_window_loop_latch_is_equal_to_its_parts_at_every_step_budget() {
    for shadow_off in [false, true] {
        let _g = Shadow::off(shadow_off);
        // Non-vacuity: the switch window ran in both modes, with the same-function returns switched inside it.
        let metered = Limits {
            steps: StepPolicy::Finite(StepBudget::new(1 << 30).unwrap()),
            ..Limits::default()
        };
        let (win_m, sw_m, hits_m) = window_counts(&metered);
        let (win_u, sw_u, hits_u) = window_counts(&Limits::default());
        assert_eq!(
            (win_m, sw_m, hits_m),
            (6, (0, 6), 30),
            "metered, shadow off = {shadow_off}: (switch windows, in-loop (self calls, returns), fused latches)"
        );
        assert_eq!(
            (win_u, sw_u, hits_u),
            (6, (0, 6), 30),
            "unmetered, shadow off = {shadow_off}: (switch windows, in-loop (self calls, returns), fused latches)"
        );
        let (o, hits) = differential("V3C-F1 switch-window latch", SRC, 0);
        assert_eq!(o.output, "210\n");
        assert_eq!(hits, 30, "one fused latch per iteration");
    }
}
