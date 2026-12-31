//! Golden bytecode snapshots (M0.3 step 9) for a few tiny, representative programs.
//!
//! The expected instruction sequences below are **authored by hand** from the lowering and
//! calling-convention contracts — not printed from the compiler and checked back in. They pin the
//! **current** code generation so an accidental change is caught, and they exercise the full
//! Source → … → Verification chain.
//!
//! IMPORTANT (MILESTONE_0, step-9 contract): the exact register numbers and instruction ordering are
//! an **implementation snapshot**, *not* a normative language contract — incidental register
//! allocation must not be frozen as a permanent guarantee. The **normative** facts checked here are
//! separate and labeled: constant-pool contents, function arity, native identity, encode→decode
//! identity, and verifier acceptance. This test does **not** execute the bytecode (no VM).

use pura_bytecode::{
    decode, encode, verify, BytecodeModule, CmpOp, Const, FuncIdx, Instr, NativeArity, NativeIdx,
    NativeRegistry, NativeSig, NumBinOp, Reg, ValTy,
};
use pura_compile::{evaluate_consts, lower_module, LowerResult};
use pura_parser::parse_source;
use pura_sema::analyze;

fn compile(src: &str) -> LowerResult {
    let (_, parsed) = parse_source("g.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let model = analyze(&parsed.program).model.expect("valid");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "g.pr");
    assert!(!r.diagnostics.has_errors(), "lowering: {src}");
    r
}

/// Round-trips the module and verifies it — the normative, implementation-independent checks shared
/// by every golden case.
fn roundtrip_and_verify(module: &BytecodeModule, natives: &NativeRegistry) {
    let bytes = encode(module).expect("representable");
    let back = decode(&bytes).expect("decodes");
    // encode→decode identity on the fields the format carries.
    assert_eq!(module.consts.entries(), back.consts.entries());
    assert_eq!(module.functions.len(), back.functions.len());
    for (a, b) in module.functions.iter().zip(&back.functions) {
        assert_eq!(a.name, b.name);
        assert_eq!(a.arity, b.arity);
        assert_eq!(a.num_registers, b.num_registers);
        assert_eq!(a.code, b.code);
    }
    verify(&back, natives).expect("verifier accepts the golden module");
}

#[test]
fn golden_add_function() {
    // fn add(a: Int, b: Int) -> Int { return a + b }
    let r = compile("fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() {}");
    let add = r.module.function(FuncIdx(0)).unwrap();

    // Normative facts.
    assert_eq!(add.name, "add");
    assert_eq!(add.arity, 2);
    assert!(
        r.module.consts.is_empty(),
        "no constants for a + b on params"
    );

    // Implementation snapshot: params a=r0, b=r1; result temp r2.
    assert_eq!(add.num_registers, 3);
    assert_eq!(
        add.code,
        vec![
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::Return { src: Some(Reg(2)) },
        ]
    );
    // Source map: one span per instruction, valid.
    assert_eq!(r.source_map.function_spans(FuncIdx(0)).unwrap().len(), 2);

    roundtrip_and_verify(&r.module, &NativeRegistry::new());
}

#[test]
fn golden_native_print_call() {
    // fn main() { print(42) }
    let r = compile("fn main() { print(42) }");
    let main = r.module.function(FuncIdx(0)).unwrap();

    // Normative facts: the integer 42 is interned; the call is a native with identity index 0.
    assert_eq!(main.name, "main");
    assert_eq!(main.arity, 0);
    assert_eq!(r.module.consts.entries(), &[Const::Int(42)]);
    assert!(main.code.iter().any(|i| matches!(
        i,
        Instr::CallNative {
            native: NativeIdx(0),
            argc: 1,
            ..
        }
    )));

    // Implementation snapshot of the full sequence (the argument is evaluated above the argument block and the
    // instruction that computes it is redirected into base r0 — no copy; the native call writes its result to r0;
    // then the implicit unit return). The frame still counts the temporary register the argument was first given.
    assert_eq!(main.num_registers, 2);
    assert_eq!(
        main.code,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: pura_bytecode::ConstIdx(0),
            },
            Instr::CallNative {
                native: NativeIdx(0),
                base: Reg(0),
                argc: 1,
                dst: Reg(0),
            },
            Instr::Return { src: None },
        ]
    );

    // A registry providing the single native (print: variadic, Unit).
    let natives = NativeRegistry::from_sigs(vec![NativeSig {
        arity: NativeArity::AtLeast(0),
        ret: pura_bytecode::NativeRet::Val(ValTy::Unit),
        arg_caps: pura_bytecode::CapabilityBits::PRINTABLE,
    }])
    .with_identities(vec![pura_bytecode::ContractId::new("print", 1)], Vec::new());
    // Format v13: the module records the identity of the native it calls.
    assert_eq!(
        r.module.imports.natives,
        vec![pura_bytecode::NativeImport {
            index: 0,
            id: pura_bytecode::ContractId::new("print", 1)
        }]
    );
    roundtrip_and_verify(&r.module, &natives);
}

#[test]
fn golden_if_else_jump_targets() {
    // fn sign(n: Int) -> Int { if n < 0 { return -1 } else { return 1 } }
    let r = compile(
        "fn sign(n: Int) -> Int { if n < 0 { return -1 } else { return 1 } }\nfn main() {}",
    );
    let sign = r.module.function(FuncIdx(0)).unwrap();

    // Normative facts: arity 1; the comparison is an IntCmp(Lt); both branches return; no dead
    // skip-else jump (both branches terminate); every jump target is in range.
    assert_eq!(sign.arity, 1);
    assert!(sign
        .code
        .iter()
        .any(|i| matches!(i, Instr::IntCmp { op: CmpOp::Lt, .. })));
    assert!(
        !sign.code.iter().any(|i| matches!(i, Instr::Jump { .. })),
        "both branches return → no skip-else jump"
    );
    let returns = sign
        .code
        .iter()
        .filter(|i| matches!(i, Instr::Return { .. }))
        .count();
    assert_eq!(returns, 2);
    for i in &sign.code {
        if let Instr::JumpIfFalse { target, .. } = i {
            assert!((target.0 as usize) < sign.code.len(), "target in range");
        }
    }

    roundtrip_and_verify(&r.module, &NativeRegistry::new());
}
