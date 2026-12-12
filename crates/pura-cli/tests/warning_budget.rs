//! Warnings are presentation: a valid program with more warnings than the diagnostic budget compiles and runs (the
//! excess is counted, not shown), while errors keep their admission meaning and are never displaced by warnings.
use pura_cli::{run_source_with, RunOptions};

/// `n` functions, each with one unreachable statement (one warning each), and a `main` that prints `n - 1`.
fn many_warnings(n: usize) -> String {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!(
            "fn f{i}() -> Int {{\n    return {i}\n    print(0)\n}}\n"
        ));
    }
    src.push_str(&format!("fn main() {{\n    print(f{}())\n}}\n", n - 1));
    src
}

fn run(src: &str) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_source_with("w.pr", src, &mut out, &mut err, RunOptions::default());
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn count(text: &str, prefix: &str) -> usize {
    text.lines().filter(|l| l.starts_with(prefix)).count()
}

#[test]
fn a_valid_program_with_many_warnings_compiles_and_runs() {
    // 150 warnings: more than the whole default budget (100).
    let (code, out, err) = run(&many_warnings(150));
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, "149\n");
    assert_eq!(
        count(&err, "warning[E0019]"),
        50,
        "half of the budget is shown"
    );
    assert_eq!(count(&err, "error"), 0, "{err}");
    assert!(
        err.ends_with("note: 100 more warnings not shown\n"),
        "{err}"
    );
}

#[test]
fn warnings_within_the_shown_share_are_all_shown_without_a_note() {
    let (code, out, err) = run(&many_warnings(50));
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, "49\n");
    assert_eq!(count(&err, "warning[E0019]"), 50);
    assert!(!err.contains("not shown"), "{err}");
    // One more is counted, in the singular.
    let (code, _, err) = run(&many_warnings(51));
    assert_eq!(code, 0, "{err}");
    assert!(err.ends_with("note: 1 more warning not shown\n"), "{err}");
}

#[test]
fn an_error_after_many_warnings_is_still_reported_and_rejects_the_program() {
    let mut src = many_warnings(150);
    src.push_str("fn g() -> Int {\n    return true\n}\n");
    let (code, out, err) = run(&src);
    assert_eq!(code, 2, "{err}");
    assert_eq!(out, "");
    let errors: Vec<&str> = err.lines().filter(|l| l.starts_with("error[")).collect();
    assert_eq!(errors.len(), 1, "{err}");
    assert!(
        !errors[0].contains("E0098"),
        "the real error is shown, not the budget terminal: {err}"
    );
}

#[test]
fn many_errors_still_exhaust_the_budget_and_make_the_compilation_incomplete() {
    let mut src = String::from("fn main() {\n}\n");
    for i in 0..150 {
        src.push_str(&format!("fn g{i}() -> Int {{\n    return true\n}}\n"));
    }
    let (code, out, err) = run(&src);
    assert_eq!(code, 2);
    assert_eq!(out, "");
    assert_eq!(
        count(&err, "error["),
        100,
        "99 errors and the terminal: {err}"
    );
    assert!(err.contains("error[E0098]"), "{err}");
}
