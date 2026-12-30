//! Fast call/return paths (load-time call and return forms, superinstructions, release flags) end to end through the
//! command line, in whichever profile the tests are built with: in release builds the evidence-dependent checks are
//! elided (no shadow re-checks), so this file exercises the production fast paths there (whether a given site is lowered to a fast form is
//! decided at load time and is not asserted here; the VM unit tests cover the selection). The expected outputs
//! and the exact step boundary were established with the interpreter before these paths existed; they must not change
//! (except by a declared compiler change that removes executed instructions: see `NEED`).
use std::path::PathBuf;
use std::process::{Command, Output};

const PROGRAM: &str = r#"record P { a: Int, b: Int }
record Q { p: P, s: String }
fn fib(n: Int) -> Int {
    if n < 2 {
        return n
    }
    return fib(n - 1) + fib(n - 2)
}
fn walk(n: Int, s: String) -> String {
    if n == 0 {
        return s
    }
    return walk(n - 1, s)
}
fn mk(n: Int, s: String) -> Q {
    if n == 0 {
        return Q { p: P { a: 0, b: 1 }, s: s }
    }
    let q = mk(n - 1, s)
    return Q { p: P { a: q.p.a + n, b: q.p.b * 2 % 1000003 }, s: q.s }
}
fn main() {
    let add = fn(a: Int, b: Int) -> Int { return a + b }
    let pick = fn(q: Q, k: Int) -> Int { return q.p.a + k }
    var i = 0
    var s = 0
    while i < 100 {
        s = add(s, fib(i % 12))
        i = i + 1
    }
    print(s)
    print(walk(200, "kept"))
    let q = mk(300, "deep")
    print(q.p.a)
    print(q.p.b)
    print(q.s)
    print(pick(q, 7))
}
"#;

const EXPECTED: &str = "1860\nkept\n45150\n469081\ndeep\n45157\n";

/// The exact number of steps the program needs. The `add` closure site in the
/// loop has a statically known target and is inlined. Each of its 100 executions no longer charges the call step, the 2
/// argument-window steps and the return step, and charges one result move: 60017 − (1 + 2 + 1 − 1) × 100. (`pick`
/// takes a record: not inlined.)
const NEED: u64 = 59717;

fn entry(tag: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("pura-fastpaths-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.pr");
    std::fs::write(&file, src).unwrap();
    file
}

/// Removes a test entry's directory.
fn cleanup(file: &std::path::Path) {
    if let Some(dir) = file.parent() {
        let _ = std::fs::remove_dir_all(dir);
    }
}

fn pura(args: &[&str], file: &PathBuf) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pura"))
        .arg("run")
        .arg(file)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn recursion_records_strings_and_closures_keep_outputs_and_exact_step_accounting() {
    let file = entry("prog", PROGRAM);
    let o = pura(&[], &file);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert_eq!(String::from_utf8_lossy(&o.stdout), EXPECTED);
    let o = pura(&["--max-steps", &NEED.to_string()], &file);
    assert!(
        o.status.success(),
        "the exact need suffices: {}",
        String::from_utf8_lossy(&o.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&o.stdout), EXPECTED);
    let o = pura(&["--max-steps", &(NEED - 1).to_string()], &file);
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&o.stdout),
        EXPECTED,
        "everything printed before the last step"
    );
    assert!(
        String::from_utf8_lossy(&o.stderr).contains(&format!(
            "error[R0001] (runtime): instruction budget of {} exhausted",
            NEED - 1
        )),
        "{}",
        String::from_utf8_lossy(&o.stderr)
    );
    cleanup(&file);
}

#[test]
fn unbounded_fast_recursion_stops_at_the_call_depth_limit() {
    for (tag, src) in [
        ("int", "fn r(n: Int) -> Int {\n    return r(n + 1)\n}\nfn main() {\n    print(r(0))\n}\n"),
        (
            "ref",
            "record P { a: Int }\nfn r(p: P, s: String) -> Int {\n    return r(P { a: p.a + 1 }, s)\n}\nfn main() {\n    print(r(P { a: 0 }, \"s\"))\n}\n",
        ),
    ] {
        let file = entry(tag, src);
        let o = pura(&[], &file);
        cleanup(&file);
        assert_eq!(o.status.code(), Some(1), "{tag}");
        assert_eq!(String::from_utf8_lossy(&o.stdout), "", "{tag}");
        assert!(
            String::from_utf8_lossy(&o.stderr).contains("call depth exceeded the limit of 1024"),
            "{tag}: {}",
            String::from_utf8_lossy(&o.stderr)
        );
    }
}

/// A runtime error inside a run of simple instructions, followed by a pending cleanup that is charged too: the steps
/// the run charged before the error must be on the counter when the cleanup is charged. The cleanup's output appears
/// from budget 266 exactly (the steps of the loop, the failed division's step and the cleanup's own steps), never
/// earlier, so a step count lost at the error would let it appear at a smaller budget.
#[test]
fn steps_charged_before_an_error_in_a_simple_run_are_counted_before_the_cleanup() {
    const SRC: &str = "fn work(n: Int) -> Int {\n    defer print(\"cleanup\")\n    var i = 0\n    var s = 0\n    \
        while i < n {\n        s = s + i\n        i = i + 1\n    }\n    return s / (n - n)\n}\n\
        fn main() {\n    print(work(50))\n}\n";
    let file = entry("error_then_cleanup", SRC);
    let o = pura(&["--max-steps", "266"], &file);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "cleanup\n");
    assert!(String::from_utf8_lossy(&o.stderr).contains("division by zero"));
    let o = pura(&["--max-steps", "265"], &file);
    assert_eq!(
        String::from_utf8_lossy(&o.stdout),
        "",
        "one step short of the exact need, the cleanup's output must not appear"
    );
    cleanup(&file);
}
