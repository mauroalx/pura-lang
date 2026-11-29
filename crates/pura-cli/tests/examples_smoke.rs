//! Example smoke test (M0.4 Batch 4, §10): every `examples/*.pr` compiles and runs to exit 0. This
//! only guards that the showcase/examples stay valid — it is **not** the conformance suite (the
//! independent behavior fixtures live in `conformance/runtime/`).

use std::fs;
use std::path::{Path, PathBuf};

use pura_cli::{exit, run_source};

fn examples_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("examples")
}

#[test]
fn all_examples_run_successfully() {
    let d = examples_dir();
    let mut cases: Vec<PathBuf> = fs::read_dir(&d)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", d.display()))
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("pr"))
        .collect();
    cases.sort();
    assert!(cases.len() >= 8, "expected the M0 examples incl. showcase");

    for pr in &cases {
        let name = pr.file_stem().unwrap().to_string_lossy().to_string();
        let src = fs::read_to_string(pr).unwrap();
        let mut out: Vec<u8> = Vec::new();
        let mut err: Vec<u8> = Vec::new();
        let code = run_source(&format!("{name}.pr"), &src, &mut out, &mut err);
        assert_eq!(
            code,
            exit::SUCCESS,
            "example {name} exited {code}; stderr: {}",
            String::from_utf8_lossy(&err)
        );
        assert!(!out.is_empty(), "example {name} produced no output");
    }
}
