//! Integration test (M0.3 step 6): real M0 programs compile to a bytecode module that survives an
//! encode → decode round-trip unchanged, and the decoded module passes the structural
//! well-formedness check.

use pura_bytecode::{decode, encode, BytecodeModule};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "lex/parse errors: {src}");
    let model = analyze(&parsed.program)
        .model
        .expect("valid program has a model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval errors: {src}");
    let low = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!low.diagnostics.has_errors(), "lowering errors: {src}");
    low.module
}

fn modules_eq(a: &BytecodeModule, b: &BytecodeModule) -> bool {
    a.format_version == b.format_version
        && a.consts.entries() == b.consts.entries()
        && a.functions.len() == b.functions.len()
        && a.functions.iter().zip(&b.functions).all(|(x, y)| {
            x.name == y.name
                && x.arity == y.arity
                && x.num_registers == y.num_registers
                && x.code == y.code
        })
}

const PROGRAMS: &[&str] = &[
    "fn main() { print(2 + 2) }",
    "const K = 2 + 2\nfn main() { print(K) }",
    "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { print(add(2, 3)) }",
    "fn abs(n: Int) -> Int { if n < 0 { return -n } else { return n } }\nfn main() { print(abs(-7)) }",
    "fn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() {\n  var i = 0\n  while i < 5 {\n    print(fact(i))\n    i = i + 1\n  }\n}",
    "fn main() { let b = (true && false) || (1 < 2) }",
];

fn enc(m: &BytecodeModule) -> Vec<u8> {
    encode(m).expect("a real compiled M0 module is representable")
}

#[test]
fn real_programs_round_trip() {
    for src in PROGRAMS {
        let m = compile(src);
        let bytes = enc(&m);
        let back = decode(&bytes).expect("decode a real compiled module");
        assert!(modules_eq(&m, &back), "round-trip mismatch for:\n{src}");
    }
}

#[test]
fn encoding_a_real_program_is_deterministic() {
    let src = PROGRAMS[4]; // fact + while + print
    let m = compile(src);
    assert_eq!(enc(&m), enc(&m));
    // And a fresh compile of the same source encodes identically (end-to-end determinism).
    let m2 = compile(src);
    assert_eq!(enc(&m), enc(&m2));
}

#[test]
fn decoded_real_module_is_well_formed() {
    // A real compiled module decodes without error (all same-module indices in range).
    let m = compile(PROGRAMS[4]);
    assert!(decode(&enc(&m)).is_ok());
}
