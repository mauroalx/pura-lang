//! The table's `Unit`-key refusal is unobservable in verified programs.

use pura_bytecode::verify;
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::NativeHost;

/// `Unit` is never a collection key in a verified program, so the table's refusal of a `Unit` key
/// (it marks a hole) is not observable: a `Set<Unit>` / `Map<Unit, Int>` program is refused before execution (by the
/// analysis or the verifier's Hashable bound), never at run time.
#[test]
fn lay_unit_keys_never_reach_a_table() {
    for src in [
        "fn main() {\n    let s: Set<Unit> = Set::of()\n    print(s.len())\n}\n",
        "fn main() {\n    let m: Map<Unit, Int> = [:]\n    print(m.len())\n}\n",
    ] {
        let (_, parsed) = parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
        let a = analyze(&parsed.program);
        if a.diagnostics.has_errors() {
            println!(
                "LAYUNIT refused by the analysis: {:?}",
                a.diagnostics.semantic_ids()
            );
            continue;
        }
        let model = a.model.expect("valid model");
        let consts = evaluate_consts(&parsed.program, &model);
        assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
        let r = lower_module(&parsed.program, &model, &consts, "t.pr");
        if r.diagnostics.has_errors() {
            println!("LAYUNIT refused by lowering");
            continue;
        }
        let host = NativeHost::standard().with_collections();
        let reg = host.registry();
        let e =
            verify(&r.module, &reg).expect_err("a Unit key type must be refused before execution");
        assert!(format!("{e:?}").contains("Hashable"), "{src}: {e:?}");
        println!("LAYUNIT refused by the verifier: {e:?}");
    }
}
