//! Integration test (M0.3 step 8): the source map produced by lowering maps real bytecode
//! instructions back to the correct source spans — covering arithmetic, calls, nested expressions,
//! conditionals, loops, short-circuit, synthetic control-flow instructions, UTF-8 sources,
//! determinism, span validity, and the independence of the bytecode from the (optional) map.

use pura_bytecode::{FuncIdx, Instr};
use pura_compile::{evaluate_consts, lower_module, LowerResult};
use pura_parser::parse_source;
use pura_sema::analyze;
use pura_span::SourceFile;

fn compile(src: &str, name: &str) -> LowerResult {
    let (_, parsed) = parse_source(name, src);
    assert!(!parsed.diagnostics.has_errors(), "parse errors: {src}");
    let model = analyze(&parsed.program).model.expect("valid program");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval errors");
    let r = lower_module(&parsed.program, &model, &consts, name);
    assert!(!r.diagnostics.has_errors(), "lowering errors: {src}");
    r
}

/// Text of an instruction's source span.
fn span_text<'s>(src: &'s str, r: &LowerResult, func: FuncIdx, offset: usize) -> &'s str {
    let s = r.source_map.span(func, offset).expect("mapped");
    &src[s.lo as usize..s.hi as usize]
}

#[test]
fn every_instruction_is_mapped_and_valid() {
    let programs = [
        "fn main() { print(2 + 2) }",
        "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { print(add(2, 3)) }",
        "fn abs(n: Int) -> Int { if n < 0 { return -n } else { return n } }\nfn main() { print(abs(-7)) }",
        "fn main() {\n  var n = 3\n  while n > 0 { n = n - 1 }\n}",
        "fn main() { let b = (true && false) || (1 < 2) }",
    ];
    for src in programs {
        let r = compile(src, "p.pr");
        // One FunctionSpans per function, one span per instruction, all in bounds.
        assert_eq!(
            r.source_map.validate(&r.module, src.len() as u32),
            Ok(()),
            "map must validate for:\n{src}"
        );
        assert_eq!(r.source_map.len(), r.module.functions.len());
    }
}

#[test]
fn arithmetic_expression_span_covers_the_operator() {
    let src = "fn main() { let x = 1 + 2 }";
    let r = compile(src, "p.pr");
    let f = FuncIdx(0);
    let chunk = r.module.function(f).unwrap();
    let arith = chunk
        .code
        .iter()
        .position(|i| matches!(i, Instr::IntArith { .. }))
        .expect("an IntArith");
    assert_eq!(span_text(src, &r, f, arith), "1 + 2");
}

#[test]
fn call_instruction_maps_to_the_call_expression() {
    // The subject is the call protocol itself; the evaluated inlining pass (which would replace the call) is off.
    pura_compile::set_inlining_for_tests(false);
    let src = "fn g(a: Int) -> Int { return a }\nfn main() { let x = g(42) }";
    let r = compile(src, "p.pr");
    let main = FuncIdx(1);
    let chunk = r.module.function(main).unwrap();
    let call = chunk
        .code
        .iter()
        .position(|i| matches!(i, Instr::Call { .. }))
        .expect("a Call");
    assert_eq!(span_text(src, &r, main, call), "g(42)");
}

#[test]
fn nested_call_argument_maps_to_inner_expression() {
    // The subject is the call protocol itself; the evaluated inlining pass (which would replace the call) is off.
    pura_compile::set_inlining_for_tests(false);
    let src =
        "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { let x = add(add(1, 2), 3) }";
    let r = compile(src, "p.pr");
    let main = FuncIdx(1);
    let chunk = r.module.function(main).unwrap();
    // There are two calls; the first (inner) maps to "add(1, 2)".
    let inner = chunk
        .code
        .iter()
        .position(|i| matches!(i, Instr::Call { .. }))
        .unwrap();
    assert_eq!(span_text(src, &r, main, inner), "add(1, 2)");
}

#[test]
fn conditional_branch_maps_within_the_if_statement() {
    let src = "fn f(n: Int) -> Int { if n < 0 { return 0 } else { return n } }\nfn main() {}";
    let r = compile(src, "p.pr");
    let f = FuncIdx(0);
    let chunk = r.module.function(f).unwrap();
    let jf = chunk
        .code
        .iter()
        .position(|i| matches!(i, Instr::JumpIfFalse { .. }))
        .unwrap();
    let txt = span_text(src, &r, f, jf);
    assert!(
        txt.starts_with("if "),
        "synthetic branch mapped to the if: {txt:?}"
    );
}

#[test]
fn loop_backedge_maps_within_the_while_statement() {
    let src = "fn main() {\n  var n = 3\n  while n > 0 { n = n - 1 }\n}";
    let r = compile(src, "p.pr");
    let f = FuncIdx(0);
    let chunk = r.module.function(f).unwrap();
    // The back edge: an unconditional Jump to an earlier instruction.
    let (idx, _) = chunk
        .code
        .iter()
        .enumerate()
        .find(|(idx, i)| matches!(i, Instr::Jump { target } if (target.0 as usize) < *idx))
        .expect("a back edge");
    assert!(
        span_text(src, &r, f, idx).starts_with("while "),
        "back edge maps to the while statement"
    );
}

#[test]
fn short_circuit_branch_maps_to_the_logical_expression() {
    let src = "fn main() { let b = true && false }";
    let r = compile(src, "p.pr");
    let f = FuncIdx(0);
    let chunk = r.module.function(f).unwrap();
    let jf = chunk
        .code
        .iter()
        .position(|i| matches!(i, Instr::JumpIfFalse { .. }))
        .unwrap();
    assert_eq!(span_text(src, &r, f, jf), "true && false");
}

#[test]
fn synthetic_unit_return_is_mapped_in_bounds() {
    let src = "fn main() {}";
    let r = compile(src, "p.pr");
    let f = FuncIdx(0);
    let chunk = r.module.function(f).unwrap();
    assert!(matches!(
        chunk.code.last(),
        Some(Instr::Return { src: None })
    ));
    // The synthetic return has a valid in-bounds span (the function body).
    let s = r.source_map.span(f, chunk.code.len() - 1).unwrap();
    assert!(s.hi <= src.len() as u32 && s.lo <= s.hi);
}

#[test]
fn utf8_source_uses_byte_offsets_and_resolves_line_col() {
    // A multi-byte string literal: spans are byte offsets, and line/column is in Unicode scalars.
    let src = "fn main() { let s = \"áé\" }";
    let r = compile(src, "p.pr");
    let f = FuncIdx(0);
    let chunk = r.module.function(f).unwrap();
    let lc = chunk
        .code
        .iter()
        .position(|i| matches!(i, Instr::LoadConst { .. }))
        .unwrap();
    // The span text is the exact UTF-8 string literal including quotes.
    assert_eq!(span_text(src, &r, f, lc), "\"áé\"");
    // Line/column resolution works on the multi-byte source.
    let sf = SourceFile::new("p.pr", src);
    let (lo, _hi) = r.source_map.line_col(&sf, f, lc).unwrap();
    assert_eq!(lo.line, 1);
}

#[test]
fn source_map_is_deterministic() {
    let src = "fn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() {\n  var i = 0\n  while i < 3 {\n    print(fact(i))\n    i = i + 1\n  }\n}";
    let a = compile(src, "p.pr");
    let b = compile(src, "p.pr");
    assert_eq!(
        a.source_map, b.source_map,
        "identical input → identical map"
    );
}

#[test]
fn source_identity_is_the_logical_name_and_does_not_leak_into_bytecode() {
    // The logical source name is kept as given (never an absolute path), and the bytecode is
    // identical regardless of the source name — the optional map never changes the program.
    let src = "fn main() { print(1 + 2) }";
    let a = compile(src, "calculator.pr");
    let b = compile(src, "/some/other/name.pr");
    assert_eq!(a.source_map.source_name(), "calculator.pr");
    assert_eq!(b.source_map.source_name(), "/some/other/name.pr");
    // Same bytecode despite different source identity (metadata is not an execution authority).
    let fa = a.module.function(FuncIdx(0)).unwrap();
    let fb = b.module.function(FuncIdx(0)).unwrap();
    assert_eq!(fa.code, fb.code);
    assert_eq!(a.module.consts.entries(), b.module.consts.entries());
}
