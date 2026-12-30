//! The interpreter's instruction loop: exact step charging, error locations and cleanup after a failure, for programs
//! whose loops run mostly register arithmetic, comparisons, copies and jumps. Every expected count and message below is
//! the one the interpreter produced before its loop was restructured; they must not change.
use std::path::PathBuf;
use std::process::{Command, Output};

const STEPS: &str = "fn bump(x: Int) -> Int {\n    return x + 1\n}\nfn main() {\n    var i = 0\n    var s = 0\n    var f = 0.5\n    while i < 50 {\n        s = s + i * 3 - 1\n        f = f * 1.5 - 0.25\n        if s > 100 {\n            s = bump(s) % 97\n        }\n        i = i + 1\n    }\n    print(s)\n    print(f > 0.0)\n}\n";
const OVERFLOW: &str = "fn main() {\n    var x = 9223372036854775800\n    var i = 0\n    while i < 100 {\n        x = x + 1\n        i = i + 1\n    }\n    print(x)\n}\n";
const UNARY: &str = "fn main() {\n    var i = 0\n    var n = 0\n    var f = 1.0\n    var b = true\n    var c = false\n    while i < 40 {\n        n = -n + i\n        f = -f * 1.25\n        b = !b\n        c = b == c\n        var m = n\n        n = m\n        i = i + 1\n    }\n    print(n)\n    print(f)\n    print(b)\n    print(c)\n}\n";
const NEG_OVERFLOW: &str = "fn main() {\n    var x = 0 - 9223372036854775807\n    var i = 0\n    while i < 10 {\n        x = x - 1\n        x = -x\n        i = i + 1\n    }\n    print(x)\n}\n";
const PANIC_CLEANUP: &str = "fn work() -> Int {\n    defer print(1)\n    var x = 9223372036854775800\n    defer print(2)\n    var i = 0\n    while i < 100 {\n        x = x + 1\n        i = i + 1\n    }\n    return x\n}\nfn main() {\n    defer print(0)\n    print(work())\n}\n";

fn entry(tag: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("pura-loop-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.pr");
    std::fs::write(&file, src).unwrap();
    file
}

fn pura(file: &PathBuf, steps: Option<u64>) -> Output {
    let mut c = Command::new(env!("CARGO_BIN_EXE_pura"));
    c.arg("run");
    if let Some(n) = steps {
        c.arg("--max-steps").arg(n.to_string());
    }
    c.arg(file).output().unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn a_loop_of_simple_instructions_is_charged_exactly_one_step_per_instruction() {
    let file = entry("steps", STEPS);
    // 735 instructions are dispatched: 801 before the evaluated inlining of `bump` (step rule: each of its 33
    // inlined executions no longer charges the call, its one argument-window step and its return, and charges one result
    // `Move`: 801 - 2 * 33). Exactly enough runs to the end, one more too, one fewer stops at the last one.
    for n in [735, 736] {
        let o = pura(&file, Some(n));
        assert!(o.status.success(), "{n}: {}", text(&o.stderr));
        assert_eq!(text(&o.stdout), "69\ntrue\n");
    }
    let o = pura(&file, Some(734));
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(text(&o.stdout), "69\ntrue\n");
    assert!(text(&o.stderr).contains("R0001"), "{}", text(&o.stderr));
    // A budget that runs out inside the loop stops it there, before any output.
    let o = pura(&file, Some(400));
    assert_eq!((o.status.code(), text(&o.stdout)), (Some(1), String::new()));
    assert!(
        text(&o.stderr).contains("instruction budget of 400 exhausted"),
        "{}",
        text(&o.stderr)
    );
    let o = pura(&file, None);
    assert_eq!(text(&o.stdout), "69\ntrue\n");
}

#[test]
fn a_failure_inside_a_loop_reports_the_failing_instruction() {
    let file = entry("overflow", OVERFLOW);
    let expected = "error: function 0 instr 6: integer overflow\n";
    let o = pura(&file, None);
    assert_eq!(o.status.code(), Some(1));
    assert!(text(&o.stderr).starts_with(expected), "{}", text(&o.stderr));
    assert!(
        text(&o.stderr).contains("main.pr:5:13"),
        "{}",
        text(&o.stderr)
    );
    // The failing instruction is the 42nd dispatched: with 42 steps it runs and fails; with 41 the budget runs out first.
    let o = pura(&file, Some(42));
    assert!(text(&o.stderr).starts_with(expected), "{}", text(&o.stderr));
    let o = pura(&file, Some(41));
    assert!(text(&o.stderr).contains("R0001"), "{}", text(&o.stderr));
}

#[test]
fn a_failure_inside_a_loop_runs_the_pending_cleanups_in_order() {
    let file = entry("cleanup", PANIC_CLEANUP);
    let o = pura(&file, None);
    assert_eq!(o.status.code(), Some(1));
    assert_eq!(text(&o.stdout), "2\n1\n0\n");
    assert!(
        text(&o.stderr).starts_with("error: function 0 instr 8: integer overflow\n"),
        "{}",
        text(&o.stderr)
    );
    assert!(
        text(&o.stderr).contains("main.pr:7:13"),
        "{}",
        text(&o.stderr)
    );
}

#[test]
fn negation_not_boolean_equality_and_copies_are_charged_exactly() {
    // Integer and float negation, `!`, boolean equality and register copies in a loop: 503 instructions.
    let file = entry("unary", UNARY);
    let expected = "20\n7523.1638452626385\ntrue\nfalse\n";
    for n in [503, 504] {
        let o = pura(&file, Some(n));
        assert!(o.status.success(), "{n}: {}", text(&o.stderr));
        assert_eq!(text(&o.stdout), expected);
    }
    let o = pura(&file, Some(502));
    assert_eq!(
        (o.status.code(), text(&o.stdout)),
        (Some(1), expected.to_string())
    );
    assert!(text(&o.stderr).contains("R0001"), "{}", text(&o.stderr));
}

#[test]
fn an_integer_negation_overflow_reports_its_instruction() {
    // `-x` with x = i64::MIN fails at the 10th dispatched instruction; with 9 steps the budget runs out first.
    let file = entry("neg", NEG_OVERFLOW);
    let expected = "error: function 0 instr 9: integer overflow\n";
    for n in [None, Some(10), Some(11)] {
        let o = pura(&file, n);
        assert_eq!(o.status.code(), Some(1));
        assert!(
            text(&o.stderr).starts_with(expected),
            "{n:?}: {}",
            text(&o.stderr)
        );
    }
    let o = pura(&file, Some(9));
    assert!(text(&o.stderr).contains("R0001"), "{}", text(&o.stderr));
}

const GENERIC_SITES: &str = "record Box<T> { v: T }\nfn id<T>(x: T) -> T {\n    return x\n}\nfn wrap<U>(u: U) -> Box<U> {\n    return Box { v: id::<U>(u) }\n}\nfn main() {\n    var i = 0\n    var s = 0\n    var t = \"\"\n    while i < 30 {\n        s = s + wrap::<Int>(i).v + id::<Int>(1)\n        t = wrap::<String>(\"ab\").v\n        i = i + 1\n    }\n    print(s)\n    print(t)\n}\n";

const WIDE_GENERIC: &str = r#"fn wide<T>(a: T, b: T, c: T, d: T, e: T, f: T, g: T, h: T, i: T, j: T, k: T, l: T, m: T, n: T, o: T, p: T, q: T) -> T {
    return q
}

fn main() {
    var s = 0
    var x = 0
    while x < 20 {
        s = s + wide::<Int>(x, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, x)
        x = x + 1
    }
    print(s)
    print(wide::<String>("a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q"))
}
"#;

#[test]
fn wide_generic_calls_are_charged_exactly() {
    // A generic function with 17 parameters, more than a resolved site may keep (that it is not kept is checked by the
    // VM's unit tests): the results and the exact step count are those of the interpreter that never keeps a
    // resolution. 1,273 = the 1,451 steps of the earlier code generation, minus the
    // 178 argument copies (`Move`, one step each) that are no longer executed because arguments computed by an
    // instruction are written directly into the call window (counted independently on the executed instructions).
    // 533 with the evaluated inlining of closed scalar generic sites (step rule of ): each of the 20
    // inlined `wide::<Int>` executions no longer charges the call (1), its 17 argument-window steps, the 19 type
    // resolution steps of the general generic call (17 parameters, the result, the instance) and the return (1), and
    // charges one result `Move`: 1,273 - 20 * 37 = 533 (cross-checked by differencing 19 and 20 iterations under both
    // code generations: 60 and 23 steps per iteration; 23 = the loop's executed instructions counted on the source).
    // The `wide::<String>` site is not inlined and keeps the general generic call accounting.
    let file = entry("wide_generic", WIDE_GENERIC);
    for n in [533, 534] {
        let o = pura(&file, Some(n));
        assert!(o.status.success(), "{n}: {}", text(&o.stderr));
        assert_eq!(text(&o.stdout), "190\nq\n");
    }
    let o = pura(&file, Some(532));
    assert_eq!(
        (o.status.code(), text(&o.stdout)),
        (Some(1), "190\nq\n".to_string())
    );
    assert!(text(&o.stderr).contains("R0001"), "{}", text(&o.stderr));
}

#[test]
fn repeated_generic_calls_are_charged_and_typed_exactly() {
    // The same generic call and return sites run under different type environments (`id` inside `wrap::<Int>` and
    // inside `wrap::<String>`) and repeatedly: the results and the exact step count (including every type resolution)
    // are those of the interpreter that resolves every call afresh. 1,664 = the 1,694 steps of the earlier code
    // generation, minus the 30 copies (`Move`, one step each) no longer executed
    // (arguments and call results written directly), counted independently on the executed instructions.
    // 1,484 with the 30 closed `id::<Int>(1)` sites are inlined; each no longer charges the call, its one
    // argument step, its 3 type-resolution steps and the return, and needs no result `Move` (the result is already in
    // the argument register): 1,664 - 30 * 6 = 1,484 (differencing 29 and 30 iterations: 55 and 49 per iteration). The
    // `wrap` sites (not leaves) and `id::<U>` inside `wrap` (an open site) keep the general generic call accounting.
    let file = entry("generic_sites", GENERIC_SITES);
    for n in [1_484, 1_485] {
        let o = pura(&file, Some(n));
        assert!(o.status.success(), "{n}: {}", text(&o.stderr));
        assert_eq!(text(&o.stdout), "465\nab\n");
    }
    let o = pura(&file, Some(1_483));
    assert_eq!(
        (o.status.code(), text(&o.stdout)),
        (Some(1), "465\nab\n".to_string())
    );
    assert!(text(&o.stderr).contains("R0001"), "{}", text(&o.stderr));
}
