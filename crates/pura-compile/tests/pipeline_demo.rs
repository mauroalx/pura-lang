//! Final pipeline demonstration (M0.3 step 10) — a consolidated, implementation-independent walk of
//! representative programs through the **whole** compile chain, using the existing mechanisms:
//!
//! Source → Lexer → Parser → Sema → Const-eval → Lowering → Bytecode → Encode → Decode → Verify,
//! with the source map as independent metadata.
//!
//! This is **compilation** evidence only. There is **no VM** and no auxiliary execution: it asserts
//! that each program *compiles, encodes, decodes identically, and verifies*, and that the source map
//! validates — it does **not** run the program and makes **no** claim about runtime output or results
//! (e.g. it never asserts that "Hello, World!" is printed). Runtime evidence is M0.4.

use pura_bytecode::{
    decode, encode, verify, BytecodeModule, Instr, NativeArity, NativeRegistry, NativeSig, ValTy,
};
use pura_compile::{evaluate_consts, lower_module, LowerResult};
use pura_parser::parse_source;
use pura_sema::analyze;

const PROGRAMS: &[(&str, &str)] = &[
    ("hello", "fn main() { print(\"Hello, World!\") }"),
    ("arithmetic", "fn main() { let x = 1 + 2 * 3 - 4 }"),
    (
        "functions_nested",
        "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { let x = add(add(1, 2), 3) }",
    ),
    (
        "conditional_loop",
        "fn main() {\n  var n = 3\n  while n > 0 {\n    if n == 2 { n = n - 1 }\n    n = n - 1\n  }\n}",
    ),
    (
        "recursion",
        "fn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() { let x = fact(5) }",
    ),
    ("short_circuit", "fn main() { let b = (true && false) || (1 < 2) }"),
    ("constants", "const K = 2 + 3 * 4\nfn main() { let x = K }"),
    ("utf8", "fn main() { let s = \"héllo 日本 🦀\" }"),
];

fn compile(name: &str, src: &str) -> LowerResult {
    let (_, parsed) = parse_source(format!("{name}.pr"), src);
    assert!(!parsed.diagnostics.has_errors(), "[{name}] parse errors");
    let model = analyze(&parsed.program).model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(
        !consts.diagnostics.has_errors(),
        "[{name}] const-eval errors"
    );
    let r = lower_module(&parsed.program, &model, &consts, &format!("{name}.pr"));
    assert!(!r.diagnostics.has_errors(), "[{name}] lowering errors");
    r
}

fn registry_for(m: &BytecodeModule) -> NativeRegistry {
    let mut max_native: i64 = -1;
    for f in &m.functions {
        for instr in &f.code {
            if let Instr::CallNative { native, .. } = instr {
                max_native = max_native.max(i64::from(native.0));
            }
        }
    }
    let n = usize::try_from(max_native + 1).unwrap();
    NativeRegistry::from_sigs(
        (0..n)
            .map(|_| NativeSig {
                arity: NativeArity::AtLeast(0),
                ret: pura_bytecode::NativeRet::Val(ValTy::Unit),
                arg_caps: pura_bytecode::CapabilityBits::PRINTABLE,
            })
            .collect(),
    )
    .with_identities(language_identities(n), Vec::new())
}

/// The identities (bytecode v13) of the first `n` natives of the language catalog the programs are compiled against.
fn language_identities(n: usize) -> Vec<pura_bytecode::ContractId> {
    pura_natives::Catalog::language(false)
        .natives()
        .take(n)
        .map(|x| pura_bytecode::ContractId::new(x.name(), x.contract_version()))
        .collect()
}

#[test]
fn full_pipeline_demonstration_compiles_encodes_decodes_and_verifies() {
    for (name, src) in PROGRAMS {
        // Stage: Lexer → Parser → Sema → Const-eval → Lowering → Bytecode (+ source map).
        let r = compile(name, src);
        assert!(!r.module.functions.is_empty(), "[{name}] produced a module");

        // Stage: Encoding (deterministic byte buffer).
        let bytes = encode(&r.module).unwrap_or_else(|e| panic!("[{name}] encode: {e}"));
        assert!(!bytes.is_empty(), "[{name}] non-empty encoding");

        // Stage: Decoding (safe round-trip identity).
        let back = decode(&bytes).unwrap_or_else(|e| panic!("[{name}] decode: {e}"));
        assert_eq!(
            r.module.consts.entries(),
            back.consts.entries(),
            "[{name}] consts"
        );
        assert_eq!(
            r.module.functions.len(),
            back.functions.len(),
            "[{name}] function count"
        );
        for (a, b) in r.module.functions.iter().zip(&back.functions) {
            assert_eq!(a.code, b.code, "[{name}] code round-trip");
        }

        // Stage: Verification (admissibility; no execution).
        let reg = registry_for(&back);
        verify(&back, &reg).unwrap_or_else(|e| panic!("[{name}] verify: {e}"));

        // Independent metadata: the source map validates against the module and source length.
        r.source_map
            .validate(&r.module, src.len() as u32)
            .unwrap_or_else(|e| panic!("[{name}] source map: {e}"));
    }
}
