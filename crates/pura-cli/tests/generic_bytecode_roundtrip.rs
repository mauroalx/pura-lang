//! Source → bytecode → **serialized bytes** → decoded module → verification → execution, for every
//! successful generic runtime fixture (`conformance/runtime/generic_*.pr` whose `.expected` is `exit=0`).
//!
//! The runtime conformance harness executes the in-memory module the compiler produced; this test executes
//! the module **decoded from its encoded bytes** instead, and checks that (a) re-encoding the decoded module
//! reproduces the same bytes, and (b) the program prints exactly the hand-authored expected stdout. Generic
//! definitions, the instance table, open-type tables, call type arguments and the value-polymorphic opcodes
//! therefore survive serialization with their meaning intact.

use std::fs;
use std::path::{Path, PathBuf};

use pura_bytecode::{decode, encode, verify};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;
use pura_vm::{run, Limits, NativeHost};

fn runtime_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("conformance")
        .join("runtime")
}

/// Compile, encode, decode, re-encode, verify and run `src`; return stdout, or a description of the failure.
fn run_decoded(name: &str, src: &str) -> Result<String, String> {
    let (_, parsed) = parse_source(name, src);
    if parsed.diagnostics.has_errors() {
        return Err("parse errors".into());
    }
    let model = analyze(&parsed.program).model.ok_or("semantic errors")?;
    let consts = evaluate_consts(&parsed.program, &model);
    let low = lower_module(&parsed.program, &model, &consts, name);
    if low.diagnostics.has_errors() {
        return Err(format!("lowering errors: {:?}", low.diagnostics));
    }
    let bytes = encode(&low.module).map_err(|e| format!("encode: {e:?}"))?;
    let decoded = decode(&bytes).map_err(|e| format!("decode: {e:?}"))?;
    let again = encode(&decoded).map_err(|e| format!("re-encode: {e:?}"))?;
    if again != bytes {
        return Err("re-encoding the decoded module changed the bytes".into());
    }
    let host = NativeHost::with_print();
    let registry = host.registry();
    let verified = verify(&decoded, &registry).map_err(|e| format!("verify: {e}"))?;
    let mut out: Vec<u8> = Vec::new();
    run(&verified, &host, &mut out, &Limits::default()).map_err(|e| format!("run: {e}"))?;
    String::from_utf8(out).map_err(|_| "stdout not UTF-8".into())
}

/// Every successful runtime fixture whose name starts with `prefix`: (name, source, expected stdout).
fn fixtures(prefix: &str) -> Vec<(String, String, String)> {
    let dir = runtime_dir();
    let mut cases: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("conformance/runtime")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| {
            p.extension().is_some_and(|x| x == "pr")
                && p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with(prefix))
        })
        .collect();
    cases.sort();
    let mut out = Vec::new();
    for pr in &cases {
        let expected = fs::read_to_string(pr.with_extension("expected")).expect(".expected");
        let (header, stdout) = expected.split_once('\n').unwrap_or((&expected, ""));
        if header.trim() != "exit=0" {
            continue;
        }
        let name = pr.file_name().unwrap().to_string_lossy().to_string();
        out.push((
            name,
            fs::read_to_string(pr).expect("source"),
            stdout.to_string(),
        ));
    }
    out
}

/// The function-value fixtures (`fn_*`): plain function values, indirect calls, function types in records,
/// enums and generic arguments, and the closed function-type entries of the closed type table survive
/// serialization with their meaning intact.
#[test]
fn function_fixtures_run_from_decoded_bytecode() {
    let mut ran = 0;
    let mut failures = Vec::new();
    for (name, src, stdout) in fixtures("fn_") {
        match run_decoded(&name, &src) {
            Ok(got) if got == stdout => ran += 1,
            Ok(got) => failures.push(format!("[{name}] stdout {got:?} != expected {stdout:?}")),
            Err(e) => failures.push(format!("[{name}] {e}")),
        }
    }
    assert!(failures.is_empty(), "failures:\n{}", failures.join("\n"));
    assert!(
        ran >= 8,
        "too few function fixtures executed from decoded bytecode: {ran}"
    );
}

#[test]
fn generic_fixtures_run_from_decoded_bytecode() {
    let dir = runtime_dir();
    let mut cases: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("conformance/runtime")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| {
            p.extension().is_some_and(|x| x == "pr")
                && p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with("generic_"))
        })
        .collect();
    cases.sort();
    let mut ran = 0;
    let mut failures = Vec::new();
    for pr in &cases {
        let expected = fs::read_to_string(pr.with_extension("expected")).expect(".expected");
        let (header, stdout) = expected.split_once('\n').unwrap_or((&expected, ""));
        if header.trim() != "exit=0" {
            continue; // negative fixtures stop before execution or fail at run time by design
        }
        let name = pr.file_name().unwrap().to_string_lossy().to_string();
        let src = fs::read_to_string(pr).expect("source");
        match run_decoded(&name, &src) {
            Ok(got) if got == stdout => ran += 1,
            Ok(got) => failures.push(format!("[{name}] stdout {got:?} != expected {stdout:?}")),
            Err(e) => failures.push(format!("[{name}] {e}")),
        }
    }
    assert!(failures.is_empty(), "failures:\n{}", failures.join("\n"));
    assert!(
        ran >= 9,
        "too few generic fixtures executed from decoded bytecode: {ran}"
    );
}
