//! Diagnostics render types as written in source, within two fixed budgets per rendered type.
//!
//! Types are shared DAGs: `dup(dup(…dup(1)…))` with `n` calls has type `Pair<…<Pair<Int, Int>>…>`, a tree of
//! 2ⁿ⁺¹ − 1 nodes held as n distinct instances. A diagnostic that names such a type renders at most 64 of its
//! nodes and elides the rest as `…`, so a short program cannot make its own diagnostics exponentially large.
//!
//! Names are as long as their declarations, so one rendered type is also limited to 4,096 bytes: a longer
//! rendering keeps its longest prefix that ends on a character boundary and fits with a final `…`. A rendering
//! within both budgets is complete. The expected renderings below are computed from these rules, independently of
//! the compiler's renderer.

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

/// The most bytes of one rendered type, elision marker included.
const MAX_BYTES: usize = 4096;
/// The elision marker (3 bytes).
const ELISION: &str = "\u{2026}";

/// The text between `prefix` and the next backquote in `msg`.
fn rendered<'m>(msg: &'m str, prefix: &str) -> &'m str {
    let start = msg
        .find(prefix)
        .unwrap_or_else(|| panic!("`{prefix}` not in {msg}"))
        + prefix.len();
    let len = msg[start..].find('`').expect("closing backquote");
    &msg[start..start + len]
}

/// `full` under the byte budget: complete when it fits, otherwise its longest prefix of at most
/// `MAX_BYTES - 3` bytes that ends on a character boundary, then the marker.
fn within_bytes(full: &str) -> String {
    if full.len() <= MAX_BYTES {
        return full.to_string();
    }
    let mut cut = MAX_BYTES - ELISION.len();
    while !full.is_char_boundary(cut) {
        cut -= 1;
    }
    format!("{}{ELISION}", &full[..cut])
}

/// The 64-node rendering of `dup` applied `k` times to an `Int`, with the generic record called `name`: preorder;
/// once the nodes are spent, one marker stands for a whole subtree or for the rest of an argument list.
fn dup_type_model(k: usize, name: &str, left: &mut usize, out: &mut String) {
    if *left == 0 {
        out.push_str(ELISION);
        return;
    }
    *left -= 1;
    if k == 0 {
        out.push_str("Int");
        return;
    }
    out.push_str(name);
    out.push('<');
    for i in 0..2 {
        if i > 0 {
            out.push_str(", ");
        }
        if *left == 0 {
            out.push_str(ELISION);
            break;
        }
        dup_type_model(k - 1, name, left, out);
    }
    out.push('>');
}

fn dup_chain_named(name: &str, n: usize) -> String {
    format!(
        "record {name}<A, B> {{ a: A, b: B }}\nfn dup<T>(x: T) -> {name}<T, T> {{ return {name}::<T, T> {{ a: x, b: x }} }}\n\
         fn main() {{\n    let v: Int = {}1{}\n}}\n",
        "dup(".repeat(n),
        ")".repeat(n)
    )
}

fn record_named(len: usize) -> String {
    format!("R{}", "x".repeat(len - 1))
}

const INIT: &str = "initializer type `";

#[test]
fn a_rendering_of_exactly_4096_bytes_is_complete_and_one_byte_more_is_elided() {
    for len in [1, 4092, 4093, 4094, 4095, 4096, 4097, 4098, 100_000] {
        let name = record_named(len);
        let src = format!(
            "record {name} {{ v: Int }}\nfn main() {{\n    let w: Int = {name} {{ v: 1 }}\n}}\n"
        );
        let d = compile_diagnostics("t.pr", &src);
        assert_eq!(
            d.semantic_ids(),
            vec!["semantic:E0010".to_string()],
            "{len}"
        );
        let shown = rendered(&d.items()[0].message, INIT);
        if len <= MAX_BYTES {
            assert_eq!(shown, name, "{len}: complete");
        } else {
            assert_eq!(shown.len(), MAX_BYTES, "{len}");
            assert_eq!(
                shown,
                format!("{}{ELISION}", &name[..MAX_BYTES - 3]),
                "{len}"
            );
        }
    }
}

#[test]
fn the_byte_budget_cuts_a_deep_shared_type_on_character_boundaries_only() {
    // A deep shared DAG repeats the record's name in its rendered nodes. Sweeping the depth and the name's length
    // moves the byte cut across names, punctuation and the 3-byte markers of the node budget, including cuts that
    // fall after the first and after the second byte of a marker.
    let mut cut_offsets = [0usize; 3]; // cut on a boundary / one byte into a marker / two bytes into a marker
    for depth in [11, 13, 30] {
        for len in 80..=200 {
            let name = record_named(len);
            let mut full = String::new();
            dup_type_model(depth, &name, &mut 64, &mut full);
            if full.len() <= MAX_BYTES {
                continue;
            }
            let mut back = 0;
            while !full.is_char_boundary(MAX_BYTES - 3 - back) {
                back += 1;
            }
            cut_offsets[back] += 1;
            let d = compile_diagnostics("t.pr", &dup_chain_named(&name, depth));
            assert_eq!(
                d.semantic_ids(),
                vec!["semantic:E0010".to_string()],
                "{depth} {len}"
            );
            let shown = rendered(&d.items()[0].message, INIT);
            assert_eq!(shown, within_bytes(&full), "{depth} {len}");
            assert!(shown.len() <= MAX_BYTES && shown.ends_with(ELISION));
        }
    }
    assert!(cut_offsets.iter().all(|&n| n > 0), "{cut_offsets:?}");
}

#[test]
fn the_node_budget_alone_still_applies_below_the_byte_budget() {
    // Short names: the 64-node rendering fits in 4,096 bytes and is unchanged by the byte budget.
    let mut full = String::new();
    dup_type_model(30, "Pair", &mut 64, &mut full);
    assert!(full.len() < MAX_BYTES);
    let d = compile_diagnostics("t.pr", &dup_chain_named("Pair", 30));
    assert_eq!(rendered(&d.items()[0].message, INIT), full);
}

#[test]
fn each_type_in_one_diagnostic_has_its_own_budget() {
    // The annotation and the initializer are two renderings of one message, each cut at 4,096 bytes.
    let (a, b) = (record_named(10_000), format!("S{}", "y".repeat(9_999)));
    let src = format!(
        "record {a} {{ v: Int }}\nrecord {b} {{ v: Int }}\nfn main() {{\n    let w: {a} = {b} {{ v: 1 }}\n}}\n"
    );
    let d = compile_diagnostics("t.pr", &src);
    assert_eq!(d.semantic_ids(), vec!["semantic:E0010".to_string()]);
    let msg = &d.items()[0].message;
    assert_eq!(rendered(msg, "annotation `"), within_bytes(&a));
    assert_eq!(rendered(msg, INIT), within_bytes(&b));
    assert_eq!(
        msg.len(),
        2 * MAX_BYTES + "annotation `` does not match initializer type ``".len()
    );
}

#[test]
fn repeated_diagnostics_are_each_bounded_up_to_the_diagnostic_limit() {
    // 120 mismatches against a 100,000-byte type name: the diagnostic budget keeps 99 of them plus its terminal
    // marker, and each names the type in at most 4,096 bytes (previously 99 copies of the whole name).
    let name = record_named(100_000);
    let mut src =
        format!("record {name} {{ v: Int }}\nfn main() {{\n    let v = {name} {{ v: 1 }}\n");
    for i in 0..120 {
        src.push_str(&format!("    let w{i}: Int = v\n"));
    }
    src.push_str("}\n");
    let d = compile_diagnostics("t.pr", &src);
    let items = d.items();
    assert_eq!(items.len(), 100);
    let e0010: Vec<_> = items.iter().filter(|i| i.message.contains(INIT)).collect();
    assert_eq!(e0010.len(), 99);
    let expected = within_bytes(&name);
    for i in &e0010 {
        assert_eq!(rendered(&i.message, INIT), expected);
    }
    let total: usize = items.iter().map(|i| i.message.len()).sum();
    assert!(total <= 100 * (MAX_BYTES + 100), "{total} bytes");
}
