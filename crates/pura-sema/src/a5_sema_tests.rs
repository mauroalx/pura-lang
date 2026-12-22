//! Semantic analysis of the built-in collections: one named test per rule, each asserting the exact diagnostics of a
//! program that breaks only that rule and the absence of diagnostics for its valid counterpart.

use crate::check_source;

fn ids(src: &str) -> Vec<String> {
    check_source("t.pr", src).1.semantic_ids()
}

fn body(stmts: &str) -> Vec<String> {
    ids(&format!("fn main() {{\n{stmts}\n}}\n"))
}

fn ok(stmts: &str) {
    assert_eq!(body(stmts), Vec::<String>::new(), "{stmts}");
}

fn only(stmts: &str, code: &str) {
    assert_eq!(body(stmts), vec![format!("semantic:{code}")], "{stmts}");
}

#[test]
fn literal_entries_must_share_one_type() {
    ok("let xs = [1, 2]");
    only("let xs = [1, 1.0]", "E0055");
    only("let m = [\"a\": 1, \"b\": true]", "E0055");
}

#[test]
fn a_constant_key_is_not_repeated_in_one_map_literal() {
    ok("let m = [\"a\": 1, \"b\": 2]");
    only("let m = [\"a\": 1, \"a\": 2]", "E0056");
}

#[test]
fn break_and_continue_need_a_loop_of_the_same_function() {
    ok("while true { break }");
    ok("for x in [1] { continue }");
    only("break", "E0057");
    only("continue", "E0057");
    // A closure body starts outside any loop, and leaving it restores the enclosing loop.
    only("while true { let f = fn() { break } }", "E0057");
    ok("while true { let f = fn() { }\n break }");
}

#[test]
fn break_and_continue_never_leave_a_defer_body() {
    only("while true { defer { break } }", "E0058");
    ok("defer { while true { break } }");
}

#[test]
fn a_map_is_iterated_only_through_a_view_and_bindings_match_the_iterable() {
    ok("let m: Map<String, Int> = [\"a\": 1]\nfor k, v in m.entries() { }");
    only(
        "let m: Map<String, Int> = [\"a\": 1]\nfor k in m { }",
        "E0059",
    );
    only("for a, b in [1] { }", "E0059");
    only("for x in 3 { }", "E0059");
}

#[test]
fn views_are_valid_only_as_a_for_iterable() {
    ok("let xs: List<Int> = [1]\nfor i, x in xs.enumerate() { }");
    only("let xs: List<Int> = [1]\nlet v = xs.enumerate()", "E0060");
}

#[test]
fn an_unknown_member_and_a_member_without_a_call_are_rejected() {
    ok("let xs: List<Int> = [1]\nxs.push(2)");
    only("let xs: List<Int> = [1]\nxs.pop()", "E0061");
    only("let xs: List<Int> = [1]\nlet f = xs.len", "E0062");
}

#[test]
fn index_steps_take_the_right_index_type() {
    ok("let xs: List<Int> = [1]\nprint(xs[0])");
    only("let xs: List<Int> = [1]\nprint(xs[\"a\"])", "E0063");
    only("let m: Map<String, Int> = [\"a\": 1]\nprint(m[0])", "E0063");
    only("let n = 1\nprint(n[0])", "E0063");
}

#[test]
fn a_field_of_an_indexed_element_is_not_assigned() {
    assert_eq!(
        ids("record P { x: Int }\nfn main() {\n    let xs: List<P> = [P { x: 1 }]\n    xs[0] = P { x: 2 }\n}\n"),
        Vec::<String>::new()
    );
    assert_eq!(
        ids("record P { x: Int }\nfn main() {\n    let xs: List<P> = [P { x: 1 }]\n    xs[0].x = 2\n}\n"),
        vec!["semantic:E0064".to_string()]
    );
}

#[test]
fn keys_and_set_elements_must_be_hashable() {
    ok("let m: Map<Int, Float> = [:]");
    only("let m: Map<Float, Int> = [:]", "E0031");
    only("let s: Set<List<Int>> = Set::new()", "E0031");
}

#[test]
fn a_weak_reference_names_a_collection() {
    ok("let xs: List<Int> = [1]\nlet w: Weak<List<Int>> = weak(xs)");
    only("let w: Weak<Int> = weak([1])", "E0031");
    only("let w = weak(1)", "E0009");
}

#[test]
fn construction_without_an_expected_type_is_rejected() {
    ok("let xs: List<Int> = List::new()");
    ok("let xs = List::<Int>::new()");
    only("let xs = List::new()", "E0031");
    only("let xs = []", "E0031");
}

#[test]
fn a_definition_cannot_reach_itself_through_a_collection() {
    assert_eq!(
        ids("record Node { kids: List<Node> }\nfn main() {}\n"),
        vec!["semantic:E0024".to_string()]
    );
    assert_eq!(
        ids("record Node { kids: List<Int> }\nfn main() {}\n"),
        Vec::<String>::new()
    );
}

#[test]
fn a_declaration_shadows_a_prelude_collection() {
    assert_eq!(
        ids("record Set { x: Int }\nfn main() {\n    let s = Set { x: 1 }\n    print(s.x)\n}\n"),
        vec!["semantic:E0041".to_string()]
    );
}

/// A weak reference is Equatable (by identity) and Printable whatever its target's element type; the target itself is
/// Printable only as far as its elements are (`Unit` is Equatable but not Printable).
#[test]
fn a_weak_reference_is_printable_whatever_its_target() {
    ok("let us: List<Unit> = []\nlet w = weak(us)\nprint(w, w == weak(us))");
    only("let us: List<Unit> = []\nprint(us)", "E0009");
}
