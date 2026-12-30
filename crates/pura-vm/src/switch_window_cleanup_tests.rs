//! Returns of a self-recursive function in the switch window while ancestor frames hold registered cleanup entries
//! (`exec::run_window_l`, `frame::HotSwitch::return_plan`).
//!
//! `main` and `g` each register a cleanup (`defer`) and then call the self-recursive `f`, so every return from one
//! activation of `f` to another runs while the stack holds registered cleanup entries (2 under `g`, 1 under `main`).
//! `return_plan` admits such a return: the returning frame registered none (its record's `cleanup_base` equals the
//! number of registered entries, both non-zero). The reference is the driver path for the same code: the same module
//! with `f` declared one register above `WIN`, which the switch window never runs (`BIG_FRAME_SKIPS`); no instruction
//! differs, so result, output (the cleanup order), step count and objects left at teardown must be equal unmetered and
//! at every step budget from 0 to the exact boundary + 1, with shadow mode on and off.
//!
//! The `defer` is in the callers, not in `f`, because a frame that registers cleanup entries never reaches
//! `return_plan`: the compiler emits a `CleanupRun` for every entry before each `Return` (the verifier rejects a
//! `Return` while the frame holds registered entries), and a `CleanupRun` destination is reference-capable, so every
//! `ReturnFast` of such a function carries `refs` and is never switched. The refusing side of the check (a returning
//! frame that still holds its own entries) is therefore not expected to be reachable from verified bytecode; that rests
//! on those premises (argued, not formally proven), and the check is kept as defense in depth.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};

use super::compile;
use crate::exec::{BIG_FRAME_SKIPS, IN_LOOP_SWITCHES, NO_SHADOW, SWITCH_WINDOW_ENTRIES};
use crate::frame::WIN;
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

const SRC: &str = "fn f(n: Int) -> Int {\n    if n == 0 {\n        return 0\n    }\n    return f(n - 1) + n\n}\nfn g(n: Int) -> Int {\n    defer { print(\"cleanup g\", n) }\n    let r = f(n)\n    print(\"g\", r)\n    return r\n}\nfn main() {\n    defer { print(\"cleanup main\") }\n    print(g(4))\n    print(f(3))\n}\n";

const OUTPUT: &str = "g 10\ncleanup g 4\n10\n6\ncleanup main\n";

/// Everything observable of one run: result (errors with their function and pc), output, steps, objects left.
type Outcome = (String, String, Option<u64>, Option<u32>);

/// Path probes of one run: (switch-window entries, in-loop (self calls, returns), big-frame skips).
type Probes = (u64, (u64, u64), u64);

fn run(m: &BytecodeModule, budget: Option<u64>, shadow_off: bool) -> (Outcome, Probes) {
    let host = NativeHost::standard();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let limits = match budget {
        Some(n) => Limits {
            steps: StepPolicy::Finite(StepBudget::new(n).expect("budget")),
            ..Limits::default()
        },
        None => Limits::default(),
    };
    SWITCH_WINDOW_ENTRIES.with(|c| c.set(0));
    IN_LOOP_SWITCHES.with(|c| c.set((0, 0)));
    BIG_FRAME_SKIPS.with(|c| c.set(0));
    crate::exec::test_hooks::LAST_STEPS.with(|c| c.set(None));
    crate::exec::test_hooks::LAST_LIVE.with(|c| c.set(None));
    let mut out: Vec<u8> = Vec::new();
    NO_SHADOW.with(|c| c.set(shadow_off));
    let res = crate::exec::execute(&v, &host, FuncIdx(main), &[], &mut out, &limits);
    NO_SHADOW.with(|c| c.set(false));
    (
        (
            format!("{res:?}"),
            String::from_utf8(out).expect("utf-8"),
            crate::exec::test_hooks::LAST_STEPS.with(std::cell::Cell::get),
            crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
        ),
        (
            SWITCH_WINDOW_ENTRIES.with(std::cell::Cell::get),
            IN_LOOP_SWITCHES.with(std::cell::Cell::get),
            BIG_FRAME_SKIPS.with(std::cell::Cell::get),
        ),
    )
}

/// The same code with `f` one register above `WIN`: every self call skips the switch window (the driver path).
fn driver_module(m: &BytecodeModule) -> BytecodeModule {
    let mut d = m.clone();
    let f = d.functions.iter_mut().find(|f| f.name == "f").expect("f");
    assert!((f.num_registers as usize) < WIN);
    f.num_registers = WIN as u32 + 1;
    d
}

/// Returns of a self-recursive function in the switch window with registered ancestor cleanups match the driver path:
/// result, output (each cleanup runs once, after the work of its frame), steps and objects left (none), unmetered and
/// at every step budget from 0 to the exact boundary + 1, shadow mode on and off. Path probes: in the window run the 7
/// self calls enter the switch window through the driver's self-call entry (6) or switch inside it (1), and all 7
/// returns to a frame of `f` switch inside it, every one of them with cleanup entries registered by `main` (and `g`);
/// the driver run never enters the switch window (all 7 self calls skip it).
#[test]
fn a_return_with_registered_ancestor_cleanups_switches_in_the_window_like_the_driver_path_at_every_budget(
) {
    let m = compile(SRC);
    let d = driver_module(&m);
    for shadow_off in [false, true] {
        let tag = format!("shadow off = {shadow_off}");
        let (w, wp) = run(&m, None, shadow_off);
        let (r, rp) = run(&d, None, shadow_off);
        assert!(w.0.starts_with("Ok"), "{tag}: {w:?}");
        assert_eq!(w.1, OUTPUT, "{tag}: cleanup order");
        assert_eq!(w.3, Some(0), "{tag}: nothing alive at teardown");
        assert_eq!(w, r, "{tag}: switch window vs driver path, unmetered");
        assert_eq!(
            wp,
            (6, (1, 7), 0),
            "{tag}: window run (switch-window entries, in-loop (self calls, returns), big-frame skips)"
        );
        assert_eq!(
            rp,
            (0, (0, 0), 7),
            "{tag}: driver run (switch-window entries, in-loop (self calls, returns), big-frame skips)"
        );
        // The exact step boundary (equal in both paths), then every budget up to it + 1.
        let (gw, gwp) = run(&m, Some(1 << 30), shadow_off);
        let (gr, _) = run(&d, Some(1 << 30), shadow_off);
        assert_eq!(gw, gr, "{tag}: metered");
        assert_eq!((gw.0.as_str(), gw.1.as_str()), (w.0.as_str(), OUTPUT));
        assert_eq!(gwp, wp, "{tag}: metered window probes");
        let exact = gw.2.expect("steps recorded");
        assert!(exact > 0 && exact < 10_000, "{tag}: {exact} steps");
        let mut refused = 0u32;
        for b in 0..=exact + 1 {
            let (x, xp) = run(&m, Some(b), shadow_off);
            let (y, _) = run(&d, Some(b), shadow_off);
            assert_eq!(x, y, "{tag}: step budget {b}");
            assert_eq!(x.3, Some(0), "{tag}: budget {b}: nothing alive at teardown");
            if b < exact {
                assert!(
                    x.0.contains("StepBudgetExceeded"),
                    "{tag}: budget {b} below the boundary {exact}: {x:?}"
                );
                refused += 1;
            } else {
                assert_eq!(
                    (x.0.as_str(), x.1.as_str()),
                    (w.0.as_str(), OUTPUT),
                    "{tag}: budget {b}"
                );
                assert_eq!(xp.1, (1, 7), "{tag}: budget {b}: in-loop switches");
            }
        }
        assert_eq!(refused as u64, exact);
    }
}
