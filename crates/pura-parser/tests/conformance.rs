//! M0 conformance harness (implementation-independent — MILESTONE_0 §13/T-H).
//!
//! Reads cases in `conformance/parser/*.pr` with an associated `.expected`:
//!
//! - Line 1: `OK` or `ERR`.
//! - `OK`: line 2 = expected AST S-expr (deterministic; not the language's syntax).
//! - `ERR`: following lines = semantic ids `category:code` that must be present
//!   (a subset; the textual presentation may evolve without breaking the test).
//!
//! Each case is identified by its file name. The suite grows with each implemented contract.

use std::fs;
use std::path::{Path, PathBuf};

fn conformance_dir() -> PathBuf {
    // CARGO_MANIFEST_DIR = crates/pura-parser → go up 2 levels to the workspace root.
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("conformance")
        .join("parser")
}

#[test]
fn conformance_parser() {
    let dir = conformance_dir();
    let mut cases: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("could not find {}: {e}", dir.display()))
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("pr"))
        .collect();
    cases.sort();
    assert!(!cases.is_empty(), "no .pr fixture in {}", dir.display());

    let mut failures = Vec::new();
    for pr in &cases {
        let name = pr.file_stem().unwrap().to_string_lossy().to_string();
        let src = fs::read_to_string(pr).unwrap();
        let expected = fs::read_to_string(pr.with_extension("expected"))
            .unwrap_or_else(|_| panic!("missing {}.expected", name));
        if let Err(msg) = run_case(&name, &src, &expected) {
            failures.push(format!("[{name}] {msg}"));
        }
    }
    assert!(
        failures.is_empty(),
        "conformance failures:\n{}",
        failures.join("\n")
    );
}

fn run_case(name: &str, src: &str, expected: &str) -> Result<(), String> {
    let (_, parsed) = pura_parser::parse_source(format!("{name}.pr"), src.to_string());
    let mut lines = expected.lines();
    let head = lines.next().unwrap_or("").trim();
    match head {
        "OK" => {
            if parsed.diagnostics.has_errors() {
                return Err(format!(
                    "expected OK, but there were diagnostics: {:?}",
                    parsed.diagnostics.semantic_ids()
                ));
            }
            let want = lines.next().unwrap_or("").trim();
            let got = pura_ast::to_sexpr(&parsed.program);
            if got != want {
                return Err(format!(
                    "AST mismatch\n  expected: {want}\n  got:      {got}"
                ));
            }
            Ok(())
        }
        "ERR" => {
            if !parsed.diagnostics.has_errors() {
                return Err("expected ERR, but no errors".to_string());
            }
            let got = parsed.diagnostics.semantic_ids();
            for want in lines.map(str::trim).filter(|l| !l.is_empty()) {
                if !got.iter().any(|g| g == want) {
                    return Err(format!("missing diagnostic {want}; got: {got:?}"));
                }
            }
            Ok(())
        }
        other => Err(format!("invalid .expected header: {other:?} (use OK/ERR)")),
    }
}
