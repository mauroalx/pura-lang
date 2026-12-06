//! Diagnostics render types as written in source, within a fixed budget.
//!
//! Types are shared DAGs: `dup(dup(…dup(1)…))` with `n` calls has type `Pair<…<Pair<Int, Int>>…>`, a tree of
//! 2ⁿ⁺¹ − 1 nodes held as n distinct instances. A diagnostic that names such a type renders at most a fixed
//! number of its nodes and elides the rest as `…`, so a short program cannot make its own diagnostics
//! exponentially large.

use pura_cli::compile_diagnostics;

fn dup_chain_annotated(n: usize) -> String {
    format!(
        "record Pair<A, B> {{ a: A, b: B }}\nfn dup<T>(x: T) -> Pair<T, T> {{ return Pair::<T, T> {{ a: x, b: x }} }}\n\
         fn main() {{\n    let v: Int = {}1{}\n}}\n",
        "dup(".repeat(n),
        ")".repeat(n)
    )
}

#[test]
fn a_huge_shared_type_is_rendered_within_a_bounded_size() {
    // 30 nested applications: a 2³¹ − 1-node tree. The annotation mismatch names it; the message stays small.
    let d = compile_diagnostics("t.pr", &dup_chain_annotated(30));
    let items = d.items();
    assert_eq!(d.semantic_ids(), vec!["semantic:E0010".to_string()]);
    let msg = &items[0].message;
    assert!(
        msg.contains("annotation `Int` does not match initializer type `Pair<Pair<"),
        "{msg}"
    );
    assert!(msg.contains('…'), "the rest of the type is elided: {msg}");
    assert!(msg.len() < 2_000, "{} bytes", msg.len());
}

#[test]
fn a_small_type_is_rendered_in_full() {
    let d = compile_diagnostics("t.pr", &dup_chain_annotated(2));
    let msg = &d.items()[0].message;
    assert!(
        msg.contains("initializer type `Pair<Pair<Int, Int>, Pair<Int, Int>>`"),
        "{msg}"
    );
    assert!(!msg.contains('…'), "{msg}");
}
