//! Member lookup by name (fields and variants) through the declaration's member index, and the record-literal checks
//! that use it: same results and the same diagnostics, in the same order, as a scan in declaration order.

use super::*;

#[test]
fn the_member_index_finds_each_member_and_nothing_else() {
    let none: [&str; 0] = [];
    let empty = MemberIndex::new(&none, |s| s);
    assert_eq!(empty.position(&none, |s| s, "a"), None);
    assert_eq!(empty.position(&none, |s| s, ""), None);

    let one = ["x"];
    let ix = MemberIndex::new(&one, |s| s);
    assert_eq!(ix.position(&one, |s| s, "x"), Some(0));
    assert_eq!(ix.position(&one, |s| s, "y"), None);
    assert_eq!(ix.position(&one, |s| s, ""), None);

    // Every member of a large declaration is found at its position; names absent from it are not.
    let names: Vec<String> = (0..70_000).map(|i| format!("f{i}")).collect();
    let ix = MemberIndex::new(&names, |s| s.as_str());
    for (i, n) in names.iter().enumerate() {
        assert_eq!(ix.position(&names, |s| s.as_str(), n), Some(i));
    }
    for absent in ["f", "f70000", "g0", "", "f-1"] {
        assert_eq!(ix.position(&names, |s| s.as_str(), absent), None);
    }
}

#[test]
fn the_first_declared_member_of_a_name_is_found() {
    let names = ["b", "a", "b", "a", "c"];
    let ix = MemberIndex::new(&names, |s| s);
    assert_eq!(ix.position(&names, |s| s, "a"), Some(1));
    assert_eq!(ix.position(&names, |s| s, "b"), Some(0));
    assert_eq!(ix.position(&names, |s| s, "c"), Some(4));
}

fn diagnostics(src: &str) -> Vec<(String, u32)> {
    let (_, d) = check_source("t.pr", src);
    d.items()
        .iter()
        .map(|x| (x.message.clone(), x.span.lo))
        .collect()
}

#[test]
fn each_repeated_initializer_is_reported_once_per_earlier_initializer_of_its_name() {
    let src = "record R { a: Int, b: Int }\nfn main() { let r = R { a: 1, a: 2, a: 3, b: 4 } }\n";
    let at = |needle: &str| u32::try_from(src.find(needle).unwrap()).unwrap();
    let dup = "duplicate field `a` in record literal".to_string();
    // A pairwise scan reports (1st, 2nd) at the 2nd, (1st, 3rd) at the 3rd, then (2nd, 3rd) at the 3rd.
    assert_eq!(
        diagnostics(src),
        vec![
            (dup.clone(), at("a: 2")),
            (dup.clone(), at("a: 3")),
            (dup, at("a: 3")),
        ]
    );
}

#[test]
fn a_record_literal_reports_unknown_missing_and_mistyped_fields_in_order() {
    let src = "record R { a: Int, b: Bool, c: Int }\n\
               fn main() { let r = R { z: 1, a: true, a: 2, y: 3 } }\n";
    let at = |needle: &str| u32::try_from(src.find(needle).unwrap()).unwrap();
    let lit = at("R { z");
    let got = diagnostics(src);
    let want = vec![
        (
            "duplicate field `a` in record literal".to_string(),
            at("a: 2"),
        ),
        ("record `R` has no field `z`".to_string(), at("z: 1")),
        ("record `R` has no field `y`".to_string(), at("y: 3")),
        // A field given twice is checked against its first initializer.
        (
            "field `a` expects `Int`, found `Bool`".to_string(),
            at("a: true"),
        ),
        ("missing field `b` for record `R`".to_string(), lit),
        ("missing field `c` for record `R`".to_string(), lit),
    ];
    assert_eq!(got, want);
}

#[test]
fn field_and_variant_lookups_resolve_through_wide_declarations() {
    let n = 3000;
    let fields: Vec<String> = (0..n).map(|i| format!("f{i}: Int")).collect();
    // Initializers in reverse declaration order; reads of the first, a middle and the last field.
    let inits: Vec<String> = (0..n).rev().map(|i| format!("f{i}: {i}")).collect();
    let variants: Vec<String> = (0..n).map(|i| format!("V{i}")).collect();
    let src = format!(
        "record R {{ {} }}\nenum E {{ {} }}\n\
         fn main() {{\n    let r = R {{ {} }}\n    let s: Int = r.f0 + r.f1500 + r.f2999\n    let e = E::V2999\n}}\n",
        fields.join(", "),
        variants.join(", "),
        inits.join(", ")
    );
    assert_eq!(diagnostics(&src), vec![]);
    let bad = src
        .replace("r.f2999", "r.f3000")
        .replace("E::V2999", "E::V3000");
    let msgs: Vec<String> = diagnostics(&bad).into_iter().map(|d| d.0).collect();
    assert_eq!(
        msgs,
        vec![
            "record `R` has no field `f3000`".to_string(),
            "enum `E` has no variant `V3000`".to_string()
        ]
    );
}

#[test]
fn repeated_initializers_past_the_diagnostic_budget_report_the_same_prefix() {
    // Six initializers of one field give 15 pairs, more than a budget of 10: the diagnostics kept are the first ones a
    // pairwise scan reports, in its order, followed by the budget's terminal diagnostic.
    let k = 6;
    let inits: Vec<String> = (0..k).map(|i| format!("a: {i}")).collect();
    let src = format!(
        "record R {{ a: Int }}\nfn main() {{ let r = R {{ {} }} }}\n",
        inits.join(", ")
    );
    let starts: Vec<u32> = (0..k)
        .map(|i| u32::try_from(src.find(&format!("a: {i}")).unwrap()).unwrap())
        .collect();
    let mut pairwise = Vec::new();
    for i in 0..k {
        pairwise.extend(&starts[i + 1..]);
    }
    let (_, parsed) = pura_parser::parse_source("t.pr", src.as_str());
    assert!(!parsed.diagnostics.has_errors());
    let budget = 10;
    let analysis = analyze_with_budget(&parsed.program, budget);
    let items = analysis.diagnostics.items();
    let (last, kept) = items.split_last().unwrap();
    assert_eq!(last.code, pura_diagnostics::BUDGET_EXHAUSTED_CODE);
    assert!(!kept.is_empty() && kept.len() < pairwise.len());
    for (d, &at) in kept.iter().zip(&pairwise) {
        assert_eq!(
            (d.message.as_str(), d.span.lo),
            ("duplicate field `a` in record literal", at)
        );
    }
}
