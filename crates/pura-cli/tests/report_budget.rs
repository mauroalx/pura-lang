//! A panic report expands its `Error` values within one presentation budget (2^20 work units per report): three
//! failing cleanups whose errors each fit alone are not all expanded — the first, in report order, is; the others are
//! shown in the bounded fallback form. Rendering the report runs no program code.

use pura_cli::{exit, run_source};

#[test]
fn errors_of_one_report_share_one_presentation_budget() {
    let big = "m".repeat(600_000);
    let src = format!(
        r#"
fn done() {{}}
fn fail(tag: String) -> Result<Unit, Error> {{
    print("cleanup", tag)
    return Err(error("{big}"))
}}
fn work(z: Int) -> Result<Unit, Error> {{
    defer fail("a")
    defer fail("b")
    defer fail("c")
    print(1 / z)
    return Ok(done())
}}
fn main() {{
    let _ = work(0)
}}
"#
    );
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_source("r.pr", &src, &mut out, &mut err);
    let (out, err) = (
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    );
    assert_eq!(code, exit::RUNTIME_ERROR);
    // The cleanups ran last first while unwinding; nothing else ran (the report runs no program code).
    assert_eq!(out, "cleanup c\ncleanup b\ncleanup a\n");
    let notes: Vec<&str> = err
        .lines()
        .filter(|l| l.starts_with("note: a cleanup run while unwinding failed: "))
        .collect();
    assert_eq!(notes.len(), 3);
    assert!(
        notes[0].ends_with(&big),
        "the first error in report order is expanded"
    );
    for n in &notes[1..] {
        assert!(
            n.ends_with("… (error too large to render: weight 1, 600000 bytes)"),
            "{n}"
        );
        assert!(n.len() < 400);
    }
    assert!(err.starts_with("error: "), "the primary comes first");
    assert!(err.contains("division by zero"));
}
