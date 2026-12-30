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

/// The first stage of the front end or the verifier that refuses `src`, or the verified module.
fn admit(src: &str) -> Result<BytecodeModule, &'static str> {
    let (_, parsed) = parse_source("t.pr", src);
    if parsed.diagnostics.has_errors() {
        return Err("parse");
    }
    let a = analyze(&parsed.program);
    if a.diagnostics.has_errors() {
        return Err("analysis");
    }
    let model = a.model.ok_or("analysis")?;
    let consts = evaluate_consts(&parsed.program, &model);
    if consts.diagnostics.has_errors() {
        return Err("constant evaluation");
    }
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    if r.diagnostics.has_errors() {
        return Err("lowering");
    }
    let host = NativeHost::standard().with_collections();
    verify(&r.module, &host.registry()).map_err(|_| "verification")?;
    Ok(r.module)
}

/// The hand-authored exit status of a runtime conformance fixture: line 1 of its `.expected` is `exit=<N>` (optionally
/// followed by ` stderr~…`), as the runtime conformance harness reads it.
fn expected_exit(expected: &str) -> Option<i32> {
    let header = expected.lines().next()?;
    header
        .split_whitespace()
        .find_map(|p| p.strip_prefix("exit="))
        .and_then(|n| n.parse().ok())
}

/// The corpus accounting of one source, from its independent expectation (`expected_exit`: the exit status its fixture
/// declares; `None` when it has none). A runnable program (exit 0, or 1 for a runtime error) must compile and verify:
/// `Ok(Some(module))`, to be compared. A compile-error fixture (exit 2) must be refused by the front end or the
/// verifier: `Ok(None)`, an expected exclusion. Anything else is unexpected (`Err`), so a regression that stops a
/// runnable program from compiling or verifying fails the test instead of shrinking the compared corpus.
fn account(src: &str, expected_exit: Option<i32>) -> Result<Option<BytecodeModule>, String> {
    match (expected_exit, admit(src)) {
        (Some(0 | 1), Ok(m)) => Ok(Some(m)),
        (Some(0 | 1), Err(stage)) => Err(format!("runnable, but refused at {stage}")),
        (Some(2), Err(_)) => Ok(None),
        (Some(2), Ok(_)) => Err("a compile-error fixture compiles and verifies".to_string()),
        (Some(n), _) => Err(format!("unsupported expected exit {n}")),
        (None, _) => Err("no expected exit status".to_string()),
    }
}

/// Entries of the corpus directories that are not single-file programs, each with the reason it does not apply. The
/// test fails if one of them is missing or if another such entry appears, so this list stays exact.
const NOT_APPLICABLE: &[(&str, &str)] = &[
    (
        "examples/inventory",
        "multi-file program (module imports; the single-file pipeline does not load it)",
    ),
    (
        "examples/modules",
        "multi-file program (module imports; the single-file pipeline does not load it)",
    ),
];

/// The shadow resets to uninitialized (residues at entry, the released window below the call-time length) do not mask a
/// divergence of the production profile: on every single-file runtime conformance source and example that is meant to
/// run, and on the window programs, a run with shadow on and a run with shadow off (as release builds run: no resets,
/// no re-checks) agree on the result, the output, the objects alive at teardown and, metered, the steps.
///
/// Every entry of the two directories is accounted for: a `.pr` program is compared (its expectation says it runs: a
/// conformance fixture with `exit=0` or `exit=1`, or an example), or is an expected exclusion (a conformance fixture
/// with `exit=2`, which must be refused at compile or verification time); `.expected` files go with their program; the
/// remaining entries are the listed [`NOT_APPLICABLE`] ones. Anything else (a runnable program that is refused, a
/// compile-error fixture that compiles, a program without an expectation, an unlisted entry) is an unexpected failure,
/// and the test requires none.
#[test]
fn shadow_on_and_off_agree_on_a_corpus() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    // (name, source, declared exit status).
    let mut sources: Vec<(String, String, Option<i32>)> = Vec::new();
    let mut unexpected: Vec<String> = Vec::new();
    let mut not_applicable: Vec<String> = Vec::new();
    for dir in ["conformance/runtime", "examples"] {
        let mut entries: Vec<_> = std::fs::read_dir(root.join(dir))
            .unwrap_or_else(|e| panic!("{dir}: {e}"))
            .map(|e| e.expect("entry").path())
            .collect();
        entries.sort();
        for p in entries {
            let rel = format!("{dir}/{}", p.file_name().expect("name").to_string_lossy());
            let ext = p.extension().and_then(|x| x.to_str());
            if ext == Some("pr") && p.is_file() {
                let text = std::fs::read_to_string(&p).expect("source");
                let exp = std::fs::read_to_string(p.with_extension("expected")).ok();
                let exit = match (dir, exp) {
                    (_, None) => None,
                    ("examples", Some(_)) => Some(0),
                    (_, Some(e)) => expected_exit(&e),
                };
                sources.push((rel, text, exit));
            } else if ext == Some("expected") && p.is_file() && p.with_extension("pr").is_file() {
                // Read with its program.
            } else if NOT_APPLICABLE.iter().any(|(n, _)| *n == rel) {
                not_applicable.push(rel);
            } else {
                unexpected.push(format!("{rel}: unlisted entry"));
            }
        }
    }
    for (n, _) in NOT_APPLICABLE {
        if !not_applicable.iter().any(|a| a == n) {
            unexpected.push(format!("{n}: listed as not applicable but missing"));
        }
    }
    for (name, src) in [
        ("defer", DEFER_SRC),
        ("held", HELD_SRC),
        ("plant", PLANT_SRC),
    ] {
        sources.push((name.to_string(), src.to_string(), Some(0)));
    }
    let (mut compared, mut switched, mut rechecked) = (0u32, 0u64, 0u64);
    let mut excluded: Vec<&str> = Vec::new();
    for (name, src, exit) in &sources {
        let m = match account(src, *exit) {
            Ok(Some(m)) => m,
            Ok(None) => {
                excluded.push(name);
                continue;
            }
            Err(why) => {
                unexpected.push(format!("{name}: {why}"));
                continue;
            }
        };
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
    let n_excluded = excluded.len();
    assert!(
        unexpected.is_empty(),
        "unexpected corpus failures ({compared} compared, {n_excluded} expected exclusions): {unexpected:#?}"
    );
    assert_eq!(
        compared as usize + n_excluded,
        sources.len(),
        "every program is compared or an expected exclusion"
    );
    assert!(compared > 0, "programs compared");
    assert!(switched > 0, "in-window calls and returns happened");
    assert_eq!(
        rechecked > 0,
        shadow_build(),
        "shadow builds re-check window frames: {rechecked}"
    );
}

/// The corpus accounting's own controls: a runnable program that no longer compiles or verifies, a compile-error fixture
/// that compiles and a program without an expectation are each reported as unexpected (never silently dropped); a
/// runnable program is compared and a refused compile-error fixture is an expected exclusion.
#[test]
fn the_corpus_accounting_reports_refusals_it_does_not_expect() {
    let good = "fn main() {\n    print(1)\n}\n";
    let unparsable = "fn main( {\n";
    let ill_typed = "fn main() {\n    let x: Int = true\n    print(x)\n}\n";
    assert!(matches!(account(good, Some(0)), Ok(Some(_))));
    assert!(matches!(account(good, Some(1)), Ok(Some(_))));
    assert!(matches!(account(unparsable, Some(2)), Ok(None)));
    assert!(matches!(account(ill_typed, Some(2)), Ok(None)));
    assert_eq!(
        account(unparsable, Some(0)).err().as_deref(),
        Some("runnable, but refused at parse")
    );
    assert_eq!(
        account(ill_typed, Some(1)).err().as_deref(),
        Some("runnable, but refused at analysis")
    );
    assert_eq!(
        account(good, Some(2)).err().as_deref(),
        Some("a compile-error fixture compiles and verifies")
    );
    assert_eq!(
        account(good, None).err().as_deref(),
        Some("no expected exit status")
    );
    assert_eq!(
        account(good, Some(74)).err().as_deref(),
        Some("unsupported expected exit 74")
    );
    assert_eq!(expected_exit("exit=2 stderr~E0056\n"), Some(2));
    assert_eq!(expected_exit("exit=0\nout\n"), Some(0));
    assert_eq!(expected_exit("hello\n"), None);
}
