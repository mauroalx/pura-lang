//! Example check: every program in `examples/` compiles, runs to exit 0 and prints exactly its expected output. A
//! single-file example `name.pr` is paired with `name.expected`; a multi-file example is a directory whose entry module
//! is `main.pr`, paired with `main.expected`, run through the file-system source provider with the directory as its
//! package root. This guards that the published examples stay valid and current — it is **not** the conformance suite
//! (the independent behavior fixtures live in `conformance/runtime/`).

use std::fs;
use std::path::{Path, PathBuf};

use pura_cli::{exit, run_path_with, RunArgs, RunOptions};

fn examples_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("examples")
}

/// Runs the entry file `entry` with `root` as the package root; returns the exit code, stdout and stderr.
fn run(entry: &Path, root: &Path) -> (i32, String, String) {
    let args = RunArgs {
        path: entry.to_path_buf(),
        package_root: Some(root.to_path_buf()),
        roots: Vec::new(),
    };
    let mut out: Vec<u8> = Vec::new();
    let mut err: Vec<u8> = Vec::new();
    let code = run_path_with(&args, &mut out, &mut err, RunOptions::default());
    (
        code,
        String::from_utf8(out).expect("stdout is UTF-8"),
        String::from_utf8_lossy(&err).into_owned(),
    )
}

fn check(name: &str, entry: &Path, root: &Path, expected: &Path) {
    let want = fs::read_to_string(expected).unwrap_or_else(|e| {
        panic!(
            "example {name}: missing expected output {}: {e}",
            expected.display()
        )
    });
    let (code, out, err) = run(entry, root);
    assert_eq!(
        code,
        exit::SUCCESS,
        "example {name} exited {code}; stderr: {err}"
    );
    assert!(!out.is_empty(), "example {name} produced no output");
    assert_eq!(
        out,
        want,
        "example {name}: output differs from {}",
        expected.display()
    );
}

#[test]
fn every_example_prints_its_expected_output() {
    let d = examples_dir();
    let mut entries: Vec<PathBuf> = fs::read_dir(&d)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", d.display()))
        .filter_map(Result::ok)
        .map(|e| e.path())
        .collect();
    entries.sort();
    let mut checked = 0;
    for p in &entries {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        if p.is_dir() {
            let entry = p.join("main.pr");
            assert!(entry.is_file(), "example directory {name} has no main.pr");
            check(&name, &entry, p, &p.join("main.expected"));
            checked += 1;
        } else if p.extension().and_then(|s| s.to_str()) == Some("pr") {
            check(&name, p, &d, &p.with_extension("expected"));
            checked += 1;
        } else {
            // Only examples and their expected outputs live here: an expected output without its program is stale.
            assert_eq!(
                p.extension().and_then(|s| s.to_str()),
                Some("expected"),
                "unexpected file in examples/: {name}"
            );
            assert!(p.with_extension("pr").is_file(), "{name} has no program");
        }
    }
    assert!(
        checked >= 15,
        "expected at least 15 examples, found {checked}"
    );
}
