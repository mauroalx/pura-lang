//! Integration test: the intrinsic prelude enums (`Option`, `Result`) reach a module only when the program uses them,
//! after every user type definition, so programs that do not use them compile exactly as before.

use pura_bytecode::{decode, encode, BytecodeModule, TypeDef};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse errors: {src}");
    let analysis = analyze(&parsed.program);
    assert!(
        !analysis.diagnostics.has_errors(),
        "semantic errors: {:?}",
        analysis.diagnostics.semantic_ids()
    );
    let model = analysis.model.expect("model");
    let consts = evaluate_consts(&parsed.program, &model);
    let low = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!low.diagnostics.has_errors(), "lowering errors: {src}");
    low.module
}

fn def_names(m: &BytecodeModule) -> Vec<String> {
    m.type_defs
        .iter()
        .map(|d| match d {
            TypeDef::Record { name, .. } | TypeDef::Enum { name, .. } => name.clone(),
        })
        .collect()
}

#[test]
fn a_program_that_does_not_use_the_prelude_has_no_prelude_definitions() {
    let m = compile(
        "record R { a: Int }\nenum Opt<T> { None, Some(T) }\nfn main() { print(Opt::Some(1)) }\n",
    );
    assert_eq!(def_names(&m), vec!["R", "Opt"]);
}

#[test]
fn a_used_prelude_enum_follows_every_user_definition() {
    let m = compile(
        "record R { a: Int }\nenum Opt<T> { None, Some(T) }\nfn f() -> Result<Int, Bool> { return Ok(1) }\nfn main() { print(f()) }\n",
    );
    assert_eq!(def_names(&m), vec!["R", "Opt", "Result"]);
    let m = compile("fn f(x: Int) -> Option<Result<Int, Int>> { return Some(Ok(x)) }\nfn main() { print(f(1)) }\n");
    assert_eq!(def_names(&m), vec!["Option", "Result"]);
}

#[test]
fn a_module_using_only_result_round_trips() {
    // Verification and execution of such modules are covered end to end by the runtime conformance fixtures.
    let m = compile("fn f() -> Result<Int, Bool> { return Err(true) }\nfn main() { print(f()) }\n");
    let bytes = encode(&m).expect("encode");
    let back = decode(&bytes).expect("decode");
    assert_eq!(def_names(&back), vec!["Result"]);
}
