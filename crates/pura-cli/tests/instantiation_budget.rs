//! The distinct-instantiation budget (L3, default 4,096) counts applications of generic definitions only.
//! Non-generic composite types do not consume it, so programs with more than 4,096 of them compile,
//! verify and run; the generic boundary is the same at every layer. Each program runs both from the
//! in-memory module and from its decoded bytes, and compiling it twice gives the same bytes.

use pura_bytecode::{decode, encode, verify};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;
use pura_vm::{run, Limits, NativeHost};

/// Result of compiling `src`: semantic diagnostic ids on failure, otherwise the encoded module.
fn compile(src: &str) -> Result<Vec<u8>, Vec<String>> {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse errors");
    let analysis = analyze(&parsed.program);
    let Some(model) = analysis.model else {
        return Err(analysis.diagnostics.semantic_ids());
    };
    let consts = evaluate_consts(&parsed.program, &model);
    let low = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!low.diagnostics.has_errors(), "lowering errors");
    let bytes = encode(&low.module).expect("encodes");
    // The in-memory module verifies and runs exactly as its decoded bytes do (below).
    assert_eq!(
        run_module(&low.module),
        Ok("1\n".to_string()),
        "in-memory run"
    );
    Ok(bytes)
}

fn run_module(m: &pura_bytecode::BytecodeModule) -> Result<String, String> {
    let host = NativeHost::with_print();
    let reg = host.registry();
    let v = verify(m, &reg).map_err(|e| format!("verify: {e}"))?;
    let mut out = Vec::new();
    run(&v, &host, &mut out, &Limits::default()).map_err(|e| format!("run: {e}"))?;
    Ok(String::from_utf8(out).unwrap())
}

fn run_bytes(bytes: &[u8]) -> Result<String, String> {
    let m = decode(bytes).map_err(|e| format!("decode: {e}"))?;
    assert_eq!(encode(&m).unwrap(), bytes, "re-encoding is byte-identical");
    run_module(&m)
}

/// `n` non-generic records `R{i} { v: Int }`; `main` builds the last one and prints its field.
fn many_records(n: usize) -> String {
    let mut s = String::new();
    for i in 0..n {
        s.push_str(&format!("record R{i} {{ v: Int }}\n"));
    }
    s.push_str(&format!(
        "fn main() {{\n    let r = R{} {{ v: 1 }}\n    print(r.v)\n}}\n",
        n - 1
    ));
    s
}

/// `n` non-generic records and, for each, a function taking `Box<R{i}>`: `n` distinct generic instances.
fn boxed_records(n: usize) -> String {
    let mut s = String::from("record Box<T> { v: T }\n");
    for i in 0..n {
        s.push_str(&format!(
            "record R{i} {{ v: Int }}\nfn f{i}(b: Box<R{i}>) {{ }}\n"
        ));
    }
    s.push_str("fn main() {\n    print(1)\n}\n");
    s
}

#[test]
fn non_generic_programs_beyond_4096_composite_types_compile_verify_and_run() {
    // 5,000 record definitions: 5,000 trivial instance entries, none counted by L3.
    let src = many_records(5000);
    let bytes = compile(&src).expect("compiles");
    assert_eq!(run_bytes(&bytes), Ok("1\n".to_string()));
    assert_eq!(compile(&src).unwrap(), bytes, "deterministic bytecode");
}

#[test]
fn generic_instance_boundary_agrees_across_layers() {
    // 4,096 distinct `Box<R{i}>` alongside 4,096 non-generic records: semantic analysis, decoder, verifier
    // and runtime all accept. 4,097 is rejected by semantic analysis with the instantiation-budget
    // diagnostic (the bytecode layers' own 4,097 rejection is covered by the decoder and verifier tests).
    let bytes = compile(&boxed_records(4096)).expect("4096 generic instances compile");
    assert_eq!(run_bytes(&bytes), Ok("1\n".to_string()));
    let m = decode(&bytes).unwrap();
    let insts = || m.closed.iter().filter_map(|e| e.as_instance());
    let applied = insts().filter(|e| !e.args.is_empty()).count();
    let trivial = insts().filter(|e| e.args.is_empty()).count();
    // No function type occurs in this program, so every closed entry is an instance.
    assert_eq!(m.closed.len(), applied + trivial);
    assert_eq!((applied, trivial), (4096, 4096));
    // The over-limit instance is reported (possibly at more than one resolution of the same signature),
    // and nothing but the instantiation-budget diagnostic is reported.
    let ids = compile(&boxed_records(4097)).unwrap_err();
    assert!(
        !ids.is_empty() && ids.iter().all(|i| i == "semantic:E0031"),
        "{ids:?}"
    );
}
