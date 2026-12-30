//! The switch window's own shadow re-checks of the frames it enters and releases
//! (`HotSwitch::shadow_window_entry` / `HotSwitch::shadow_window_return`): reached on every in-window call and return,
//! clean on the unmodified VM, and catching a planted reference-set error at the window site itself (the return
//! re-check; with it skipped, the entry re-check). The resets to uninitialized that shadow mode performs do not change
//! any observable: shadow on and shadow off agree on the window programs and on a corpus of runtime sources.
use std::cell::Cell;

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::{
    IN_LOOP_SWITCHES, NO_SHADOW, PLANTED_EMPTY_REFSET, WINDOW_FRAME_RECHECKS,
    WINDOW_RETURN_RECHECK_OFF,
};
use crate::frame::WIN;
use crate::switch_window_frame_tests::compile;
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// Whether this build has the shadow re-checks (debug or `shadow-evidence`).
fn shadow_build() -> bool {
    cfg!(any(debug_assertions, feature = "shadow-evidence"))
}

/// Whether this build has debug assertions.
fn debug_build() -> bool {
    cfg!(debug_assertions)
}

/// The observables of one run: result, output, objects alive at teardown, steps at teardown.
type Obs = (String, String, Option<u32>, Option<u64>);

fn func_idx(m: &BytecodeModule, name: &str) -> u32 {
    m.functions
        .iter()
        .position(|f| f.name == name)
        .unwrap_or_else(|| panic!("function {name}")) as u32
}

fn metered() -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(1 << 40).expect("budget")),
        ..Limits::default()
    }
}

/// Restores every seam this module sets, also when a run panics.
struct Seams;
impl Seams {
    fn set(shadow_off: bool, plant: Option<u32>, return_recheck_off: bool) -> Seams {
        NO_SHADOW.with(|c| c.set(shadow_off));
        PLANTED_EMPTY_REFSET.with(|c| c.set(plant));
        WINDOW_RETURN_RECHECK_OFF.with(|c| c.set(return_recheck_off));
        Seams
    }
}
impl Drop for Seams {
    fn drop(&mut self) {
        NO_SHADOW.with(|c| c.set(false));
        PLANTED_EMPTY_REFSET.with(|c| c.set(None));
        WINDOW_RETURN_RECHECK_OFF.with(|c| c.set(false));
    }
}

/// One run of `main`: the observables, the in-loop switches (calls, returns) and the window frame re-checks (entries,
/// returns).
fn run(
    m: &BytecodeModule,
    limits: &Limits,
    shadow_off: bool,
    plant: Option<&str>,
    return_recheck_off: bool,
) -> (Obs, (u64, u64), (u64, u64)) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = func_idx(m, "main");
    IN_LOOP_SWITCHES.with(|c| c.set((0, 0)));
    WINDOW_FRAME_RECHECKS.with(|c| c.set((0, 0)));
    crate::exec::test_hooks::LAST_LIVE.with(|c| c.set(None));
    crate::exec::test_hooks::LAST_STEPS.with(|c| c.set(None));
    let _s = Seams::set(
        shadow_off,
        plant.map(|n| func_idx(m, n)),
        return_recheck_off,
    );
    let mut out: Vec<u8> = Vec::new();
    let res = crate::exec::execute(&v, &host, FuncIdx(main), &[], &mut out, limits);
    (
        (
            format!("{res:?}"),
            String::from_utf8(out).expect("utf-8"),
            crate::exec::test_hooks::LAST_LIVE.with(Cell::get),
            crate::exec::test_hooks::LAST_STEPS.with(Cell::get),
        ),
        IN_LOOP_SWITCHES.with(Cell::get),
        WINDOW_FRAME_RECHECKS.with(Cell::get),
    )
}

fn panic_text(e: &(dyn std::any::Any + Send)) -> String {
    e.downcast_ref::<String>()
        .cloned()
        .or_else(|| e.downcast_ref::<&str>().map(|s| (*s).to_string()))
        .unwrap_or_default()
}

/// The named functions one register above `WIN` (the switch window never runs their frames).
fn driver(m: &BytecodeModule, names: &[&str]) -> BytecodeModule {
    let mut d = m.clone();
    for n in names {
        let f = d.functions.iter_mut().find(|f| f.name == *n).expect("fn");
        assert!((f.num_registers as usize) < WIN, "{n} must fit the window");
        f.num_registers = WIN as u32 + 1;
    }
    d
}

const DEFER_SRC: &str = "fn f(n: Int) -> Int {\n    if n == 0 {\n        return 0\n    }\n    return f(n - 1) + n\n}\nfn g(n: Int) -> Int {\n    defer { print(\"cleanup g\", n) }\n    let r = f(n)\n    print(\"g\", r)\n    return r\n}\nfn main() {\n    defer { print(\"cleanup main\") }\n    print(g(4))\n    print(f(3))\n}\n";

const HELD_SRC: &str = "fn fib(n: Int) -> Int {\n    if n < 2 {\n        return n\n    }\n    return fib(n - 1) + fib(n - 2)\n}\nfn walk(xs: List<Int>, n: Int) -> Int {\n    if n == 0 {\n        return 0\n    }\n    return walk(xs, n - 1) + xs[n % 3]\n}\nfn main() {\n    let s = \"held\"\n    let xs = [1, 2, 3]\n    print(s, fib(12), walk(xs, 20))\n}\n";

/// `f` keeps a string in its window: its reference-register set is not empty, so its returns are `refs == true` and
/// never switch in the window, unless the seam plants the error.
const PLANT_SRC: &str = "fn f(n: Int) -> Int {\n    let s = \"abc\"\n    if n == 0 {\n        return 0\n    }\n    return f(n - 1) + f(n - 1) + 1\n}\nfn main() {\n    print(f(4))\n}\n";

/// Reached and clean: in shadow builds every in-window call and return is re-checked (the counters equal the switch
/// probes) and nothing is found; with shadow off (and in release builds without the feature) nothing is re-checked
/// (the counter's negative control). Observables equal the driver path's and are the same with shadow on and off.
#[test]
fn window_frame_rechecks_are_reached_and_find_nothing() {
    for src in [DEFER_SRC, HELD_SRC] {
        let m = compile(src);
        let names: Vec<&str> = m
            .functions
            .iter()
            .filter(|f| ["f", "fib", "walk"].contains(&f.name.as_str()))
            .map(|f| f.name.as_str())
            .collect();
        let d = driver(&m, &names);
        for limits in [Limits::default(), metered()] {
            let mut by_shadow = Vec::new();
            for shadow_off in [false, true] {
                let (w, sw, c) = run(&m, &limits, shadow_off, None, false);
                assert!(w.0.starts_with("Ok"), "{w:?}");
                assert_eq!(w.2, Some(0), "nothing alive at teardown");
                assert!(
                    sw.0 > 0 && sw.1 > 0,
                    "in-window calls and returns happened: {sw:?}"
                );
                if shadow_build() && !shadow_off {
                    assert_eq!(c, sw, "every in-window call and return re-checked");
                } else {
                    assert_eq!(c, (0, 0), "no shadow: nothing re-checked");
                }
                let (r, rsw, rc) = run(&d, &limits, shadow_off, None, false);
                assert_eq!((rsw, rc), ((0, 0), (0, 0)), "driver path: nothing switched");
                assert_eq!(w, r, "window vs driver (shadow off: {shadow_off})");
                by_shadow.push(w);
            }
            assert_eq!(by_shadow[0], by_shadow[1], "shadow on vs off");
        }
    }
}

/// Positive control at the return site: the planted error (the in-window returns of `f` taken as `refs == false`)
/// leaves `f`'s string in the released window. Shadow builds catch it at the first planted return, by the window
/// return re-check itself (its own message). Without shadow (release builds, or shadow off) no re-check exists: the run
/// completes with the string leaked, which documents what only the shadow build protects. Unplanted: clean.
#[test]
fn a_planted_reference_set_error_is_caught_at_the_window_return() {
    let m = compile(PLANT_SRC);
    let (clean, csw, cc) = run(&m, &Limits::default(), false, None, false);
    assert_eq!(
        (clean.0.starts_with("Ok"), clean.2),
        (true, Some(0)),
        "{clean:?}"
    );
    assert_eq!(csw.1, 0, "unplanted: `f`'s returns never switch");
    assert_eq!(cc.1, 0);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run(&m, &Limits::default(), false, Some("f"), false)
    }));
    let c = WINDOW_FRAME_RECHECKS.with(Cell::get);
    match r {
        Err(e) => {
            let t = panic_text(&*e);
            assert!(shadow_build(), "only a shadow build has the re-check: {t}");
            assert!(
                t.contains("reference-register set contradicted")
                    && t.contains(
                        "holds a heap reference outside its set at a switch-window return"
                    ),
                "caught at the window return site: {t}"
            );
            assert_eq!(c.1, 1, "caught at the first re-checked return");
        }
        Ok((planted, psw, _)) => {
            assert!(
                !shadow_build(),
                "a shadow build must catch the planted error: {planted:?}"
            );
            assert!(psw.1 > 0, "the planted returns switched");
            assert_eq!(
                planted.2,
                Some(1),
                "without shadow the planted error leaks the string"
            );
        }
    }
    // Shadow off: no window re-check. Debug builds still stop at a later driver release (a separate debug assertion
    // on the released storage); builds without debug assertions complete, and the leak is the only difference from the
    // clean run.
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run(&m, &Limits::default(), true, Some("f"), false)
    }));
    let oc = WINDOW_FRAME_RECHECKS.with(Cell::get);
    assert_eq!(oc, (0, 0), "shadow off: nothing re-checked");
    match r {
        Err(e) => {
            let t = panic_text(&*e);
            assert!(debug_build(), "only a debug assertion can stop it: {t}");
            assert!(
                t.contains("all(Slot::owns_nothing)"),
                "the driver release's debug assertion: {t}"
            );
        }
        Ok((off, psw, _)) => {
            assert!(
                !debug_build(),
                "debug builds stop at the driver release: {off:?}"
            );
            assert!(psw.1 > 0, "the planted returns switched");
            assert_eq!(
                (&off.0, &off.1, off.2),
                (&clean.0, &clean.1, Some(1)),
                "completes, leaking the string"
            );
        }
    }
}

/// Positive control at the entry site: the same planted error with the return re-check skipped. The leftover string
/// lies in the residue range of a later in-window call, where the entry re-check catches it (its own message).
#[test]
fn a_planted_reference_set_error_is_caught_at_the_window_entry() {
    let m = compile(PLANT_SRC);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run(&m, &Limits::default(), false, Some("f"), true)
    }));
    let c = WINDOW_FRAME_RECHECKS.with(Cell::get);
    match r {
        Err(e) => {
            let t = panic_text(&*e);
            assert!(shadow_build(), "only a shadow build has the re-check: {t}");
            assert!(
                t.contains("residue flag contradicted") && t.contains("at a switch-window call"),
                "caught at the window call site: {t}"
            );
            assert_eq!(c.1, 0, "the return re-check was skipped");
            assert!(c.0 > 0, "entries were re-checked");
        }
        Ok((planted, _, _)) => {
            assert!(
                !shadow_build(),
                "a shadow build must catch the planted error: {planted:?}"
            );
            assert_eq!(
                planted.2,
                Some(1),
                "without shadow the planted error leaks the string"
            );
        }
    }
}

fn try_compile(src: &str) -> Option<BytecodeModule> {
    let (_, parsed) = parse_source("t.pr", src);
    if parsed.diagnostics.has_errors() {
        return None;
    }
    let a = analyze(&parsed.program);
    if a.diagnostics.has_errors() {
        return None;
    }
    let model = a.model?;
    let consts = evaluate_consts(&parsed.program, &model);
    if consts.diagnostics.has_errors() {
        return None;
    }
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    (!r.diagnostics.has_errors()).then_some(r.module)
}

/// The shadow resets to uninitialized (residues at entry, the released window below the call-time length) do not mask a
/// divergence of the production profile: on every single-file runtime conformance source and example that compiles, and
/// on the window programs, a run with shadow on and a run with shadow off (as release builds run: no resets, no
/// re-checks) agree on the result, the output, the objects alive at teardown and, metered, the steps.
#[test]
fn shadow_on_and_off_agree_on_a_corpus() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut sources: Vec<(String, String)> = Vec::new();
    for dir in ["conformance/runtime", "examples"] {
        let mut files: Vec<_> = std::fs::read_dir(root.join(dir))
            .unwrap_or_else(|e| panic!("{dir}: {e}"))
            .map(|e| e.expect("entry").path())
            .filter(|p| p.extension().is_some_and(|x| x == "pr"))
            .collect();
        files.sort();
        for p in files {
            let text = std::fs::read_to_string(&p).expect("source");
            sources.push((p.display().to_string(), text));
        }
    }
    for (name, src) in [
        ("defer", DEFER_SRC),
        ("held", HELD_SRC),
        ("plant", PLANT_SRC),
    ] {
        sources.push((name.to_string(), src.to_string()));
    }
    let (mut compared, mut switched, mut rechecked) = (0u32, 0u64, 0u64);
    for (name, src) in &sources {
        let Some(m) = try_compile(src) else {
            continue;
        };
        let host = NativeHost::standard().with_collections();
        if verify(&m, &host.registry()).is_err() {
            continue;
        }
        for limits in [Limits::default(), metered()] {
            let (on, sw, c) = run(&m, &limits, false, None, false);
            let (off, _, oc) = run(&m, &limits, true, None, false);
            assert_eq!(on, off, "{name}: shadow on vs off");
            assert_eq!(oc, (0, 0), "{name}: shadow off re-checks nothing");
            switched += sw.0 + sw.1;
            rechecked += c.0 + c.1;
        }
        compared += 1;
    }
    assert!(
        compared >= 100,
        "the corpus compiled: {compared} of {}",
        sources.len()
    );
    assert!(switched > 0, "in-window calls and returns happened");
    assert_eq!(
        rechecked > 0,
        shadow_build(),
        "shadow builds re-check window frames: {rechecked}"
    );
}
