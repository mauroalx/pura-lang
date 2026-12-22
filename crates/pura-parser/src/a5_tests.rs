//! A5 grammar: collection literals, index steps and writes, `for`/`break`/`continue`, and the type-path member `from`.

use super::*;
use pura_ast::to_sexpr;

fn parse(src: &str) -> (Program, Vec<String>) {
    let (_, p) = parse_source("t.pr", src);
    (p.program, p.diagnostics.semantic_ids())
}

/// The s-expression of the single function `main`'s body.
fn body(stmts: &str) -> String {
    let src = format!("fn main() {{\n{stmts}\n}}\n");
    let (program, diags) = parse(&src);
    assert!(
        diags.is_empty(),
        "unexpected diagnostics for {src:?}: {diags:?}"
    );
    let s = to_sexpr(&program);
    s.strip_prefix("(program (fn main (params) ")
        .and_then(|r| r.strip_suffix("))"))
        .unwrap_or(&s)
        .to_string()
}

fn codes(stmts: &str) -> Vec<String> {
    parse(&format!("fn main() {{\n{stmts}\n}}\n")).1
}

#[test]
fn collection_literals_parse_by_their_first_entry() {
    assert_eq!(body("let a = []"), "(block (let a (list)))");
    assert_eq!(body("let a = [:]"), "(block (let a (map)))");
    assert_eq!(
        body("let a = [1, 2,]"),
        "(block (let a (list (int 1) (int 2))))"
    );
    assert_eq!(
        body("let a = [\"k\": 1, \"j\": 2,]"),
        "(block (let a (map ((str \"k\") (int 1)) ((str \"j\") (int 2)))))"
    );
    // Nested literals and a record literal inside brackets (the `for`-header restriction is reset there).
    assert_eq!(
        body("let a = [[1], []]"),
        "(block (let a (list (list (int 1)) (list))))"
    );
}

#[test]
fn malformed_collection_literals_are_rejected_with_their_codes() {
    assert_eq!(codes("let a = [1, 2: 3]"), vec!["syntax:S0018"]);
    assert_eq!(codes("let a = [1: 2, 3]"), vec!["syntax:S0018"]);
    assert!(codes("let a = [::]").contains(&"syntax:S0019".to_string()));
    assert!(codes("let a = [: 1]").contains(&"syntax:S0019".to_string()));
}

#[test]
fn index_suffixes_follow_the_line_rule_and_assignment_targets_them() {
    assert_eq!(
        body("let v = xs[0][1]"),
        "(block (let v (index (index (name xs) (int 0)) (int 1))))"
    );
    assert_eq!(
        body("m[\"k\"] = 1"),
        "(block (set-index (index (name m) (str \"k\")) (int 1)))"
    );
    // A `[` on the next line starts a new statement (a list literal), not an index step.
    assert_eq!(
        body("let v = xs\n[0]"),
        "(block (let v (name xs)) (expr (list (int 0))))"
    );
}

#[test]
fn for_loops_take_one_or_two_bindings() {
    assert_eq!(body("for x in xs { }"), "(block (for x (name xs) (block)))");
    assert_eq!(
        body("for k, v in m.entries() { break }"),
        "(block (for k v (apply (field (name m) entries)) (block (break))))"
    );
    assert_eq!(
        body("while true { continue }"),
        "(block (while (bool true) (block (continue))))"
    );
}

#[test]
fn malformed_for_headers_and_valued_break_are_rejected() {
    for bad in [
        "for in xs { }",
        "for a, in xs { }",
        "for a, b, c in xs { }",
        "for x xs { }",
        "for (x) in xs { }",
    ] {
        assert!(
            codes(bad).contains(&"syntax:S0021".to_string()),
            "{bad}: {:?}",
            codes(bad)
        );
    }
    assert_eq!(codes("while true { break 1 }"), vec!["syntax:S0020"]);
    assert_eq!(codes("while true { continue x }"), vec!["syntax:S0020"]);
    // A token on the next line is a new statement.
    assert!(codes("while true { break\n}").is_empty());
}

#[test]
fn the_new_reserved_words_cannot_be_names() {
    for kw in ["for", "in", "break", "continue"] {
        let c = codes(&format!("let {kw} = 1"));
        assert!(c.contains(&"syntax:S0002".to_string()), "{kw}: {c:?}");
    }
}

#[test]
fn from_is_admitted_only_as_a_type_path_member() {
    assert_eq!(
        body("let s = Set::from(xs)"),
        "(block (let s (enum-ctor Set::from (name xs))))"
    );
    assert!(codes("let from = 1").contains(&"syntax:S0002".to_string()));
    // Any other keyword after `::` keeps S0002.
    assert!(codes("let s = Set::for(xs)").contains(&"syntax:S0002".to_string()));
}
