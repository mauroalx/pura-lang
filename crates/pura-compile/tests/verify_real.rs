//! Integration test (M0.3 step 7): real M0 programs compiled by the pipeline verify successfully,
//! whether the module comes straight from the compiler or round-trips through encode/decode first.
//! This complements the unit tests in `pura-bytecode` that build modules directly (without the
//! decoder). It does **not** execute the bytecode — no auxiliary VM — it only checks that the
//! verifier accepts well-formed real programs and that verification is independent of the module's
//! origin.

use pura_bytecode::{
    decode, encode, verify, BytecodeModule, Instr, NativeArity, NativeRegistry, NativeSig, Reg,
    ValTy,
};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

const PROGRAMS: &[&str] = &[
    "fn main() { print(2 + 2) }",
    "const K = 2 + 2\nfn main() { print(K) }",
    "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { print(add(2, 3)) }",
    "fn abs(n: Int) -> Int { if n < 0 { return -n } else { return n } }\nfn main() { print(abs(-7)) }",
    "fn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() {\n  var i = 0\n  while i < 5 {\n    print(fact(i))\n    i = i + 1\n  }\n}",
    "fn main() { let b = (true && false) || (1 < 2) }",
];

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

/// A native registry covering every native the module references. The only M0 native is `print`
/// (variadic, returns `Unit`); we size the registry to the highest `NativeIdx` used so the test
/// does not hard-code a count.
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
    let sigs = (0..n)
        .map(|_| NativeSig {
            arity: NativeArity::AtLeast(0),
            ret: pura_bytecode::NativeRet::Val(ValTy::Unit),
            arg_caps: pura_bytecode::CapabilityBits::PRINTABLE,
        })
        .collect();
    NativeRegistry::from_sigs(sigs).with_identities(language_identities(n), Vec::new())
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
fn real_programs_verify_from_the_compiler() {
    for src in PROGRAMS {
        let m = compile(src);
        let reg = registry_for(&m);
        verify(&m, &reg).unwrap_or_else(|e| panic!("verify failed for:\n{src}\n  -> {e}"));
    }
}

#[test]
fn real_programs_verify_after_round_trip() {
    // A module decoded from bytes verifies exactly like one straight from the compiler: the verifier
    // does not depend on how the module was produced.
    for src in PROGRAMS {
        let m = compile(src);
        let bytes = encode(&m).expect("representable");
        let back = decode(&bytes).expect("decodes");
        let reg = registry_for(&back);
        verify(&back, &reg)
            .unwrap_or_else(|e| panic!("verify of decoded module failed for:\n{src}\n  -> {e}"));
    }
}

#[test]
fn tampered_real_module_is_rejected() {
    // Start from a valid real module and inject a read of a certainly-uninitialized register, then
    // confirm the verifier rejects it — a directly mutated (non-decoder) module.
    let mut m = compile(PROGRAMS[0]); // fn main() { print(1) }
    let reg = registry_for(&m);
    assert!(verify(&m, &reg).is_ok(), "baseline must verify");

    // Enlarge the frame and return a register that is never written.
    let main = m.functions.last_mut().expect("has a function");
    let bogus = main.num_registers; // one past the current frame's live registers
    main.num_registers += 1;
    // Replace the final instruction with `return r{bogus}` (bogus is uninitialized).
    *main.code.last_mut().expect("has code") = Instr::Return {
        src: Some(Reg(bogus)),
    };
    assert!(
        verify(&m, &reg).is_err(),
        "a read of an uninitialized register must be rejected"
    );
}
