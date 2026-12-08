//! Warnings of a successful compilation are rendered on stderr (with their location), before verification and
//! execution, without changing the exit status or a single byte of stdout. A clean program writes nothing to stderr;
//! a failing compilation renders its diagnostics once.

use pura_cli::{exit, run_source};

fn run(src: &str) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_source("w.pr", src, &mut out, &mut err);
    (
        code,
        String::from_utf8(out).expect("utf-8 stdout"),
        String::from_utf8(err).expect("utf-8 stderr"),
    )
}

const UNUSED_RESULT: &str =
    "fn get() -> Result<Int, Int> { return Ok(1) }\nfn main() {\n    get()\n    print(1)\n}\n";

#[test]
fn a_warning_of_a_successful_run_is_on_stderr_only() {
    let (code, out, err) = run(UNUSED_RESULT);
    assert_eq!(code, exit::SUCCESS);
    assert_eq!(out, "1\n");
    assert!(err.contains("E0036"), "{err}");
    assert!(err.contains("warning"), "{err}");
    assert!(err.contains("w.pr:3:5"), "the warning is located: {err}");
    assert_eq!(err.matches("E0036").count(), 1, "rendered once: {err}");
}

#[test]
fn the_same_program_without_the_warning_has_an_empty_stderr() {
    let (code, out, err) = run(&UNUSED_RESULT.replace("    get()\n", "    let _ = get()\n"));
    assert_eq!(
        (code, out.as_str(), err.as_str()),
        (exit::SUCCESS, "1\n", "")
    );
}

#[test]
fn a_warning_precedes_a_runtime_failure() {
    let src = "fn get() -> Result<Int, Int> { return Ok(1) }\nfn main() {\n    get()\n    print(1)\n    print(1 / 0)\n}\n";
    let (code, out, err) = run(src);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(out, "1\n");
    let w = err.find("E0036").expect("the warning is rendered");
    let r = err
        .find("division by zero")
        .expect("the runtime error is rendered");
    assert!(w < r, "warning first: {err}");
}

#[test]
fn a_failed_compilation_renders_each_diagnostic_once() {
    let src = "fn get() -> Result<Int, Int> { return Ok(1) }\nfn main() {\n    get()\n    print(nope)\n}\n";
    let (code, out, err) = run(src);
    assert_eq!(code, exit::COMPILE_ERROR);
    assert_eq!(out, "");
    assert_eq!(err.matches("E0036").count(), 1, "{err}");
    assert!(err.contains("nope"), "{err}");
}
