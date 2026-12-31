//! Bitwise operators and shifts: precedence, the adjacency rule that forms `<<`, `>>` and `>>>` from separate `<` / `>`
//! tokens, and the type-argument forms that keep closing with separate `>` tokens.

use super::*;
use pura_ast::to_sexpr;

fn parse(src: &str) -> (Program, Vec<String>) {
    let (_, p) = parse_source("t.pr", src);
    (p.program, p.diagnostics.semantic_ids())
}

/// The s-expression of `let v = <expr>` inside `main`, asserting the parse is clean.
fn expr(e: &str) -> String {
    let (program, diags) = parse(&format!("fn main() {{\n    let v = {e}\n}}\n"));
    assert!(diags.is_empty(), "{e}: {diags:?}");
    let s = to_sexpr(&program);
    let head = "(program (fn main (params) (block (let v ";
    s.strip_prefix(head)
        .and_then(|r| r.strip_suffix("))))"))
        .unwrap_or_else(|| panic!("unexpected shape: {s}"))
        .to_string()
}

/// The diagnostics of `let v = <expr>` inside `main`.
fn expr_diags(e: &str) -> Vec<String> {
    parse(&format!("fn main() {{\n    let v = {e}\n}}\n")).1
}

#[test]
fn shifts_bind_looser_than_additive_and_tighter_than_bitwise_and() {
    assert_eq!(
        expr("1 + 2 << 3"),
        "(binary << (binary + (int 1) (int 2)) (int 3))"
    );
    assert_eq!(
        expr("1 << 2 + 3"),
        "(binary << (int 1) (binary + (int 2) (int 3)))"
    );
    assert_eq!(
        expr("a & b << c"),
        "(binary & (name a) (binary << (name b) (name c)))"
    );
    assert_eq!(
        expr("a * b >> c"),
        "(binary >> (binary * (name a) (name b)) (name c))"
    );
}

#[test]
fn bitwise_operators_bind_tighter_than_comparisons() {
    // Not C's grouping `x & (1 == 0)`.
    assert_eq!(
        expr("x & 1 == 0"),
        "(binary == (binary & (name x) (int 1)) (int 0))"
    );
    assert_eq!(
        expr("x | y != z ^ w"),
        "(binary != (binary | (name x) (name y)) (binary ^ (name z) (name w)))"
    );
    assert_eq!(
        expr("a < b << c"),
        "(binary < (name a) (binary << (name b) (name c)))"
    );
    assert_eq!(
        expr("a >> b > c"),
        "(binary > (binary >> (name a) (name b)) (name c))"
    );
    assert_eq!(
        expr("a >= b >>> c"),
        "(binary >= (name a) (binary >>> (name b) (name c)))"
    );
    assert_eq!(
        expr("p || q && a | b"),
        "(binary || (name p) (binary && (name q) (binary | (name a) (name b))))"
    );
}

#[test]
fn and_binds_tighter_than_xor_which_binds_tighter_than_or() {
    assert_eq!(
        expr("a | b ^ c & d"),
        "(binary | (name a) (binary ^ (name b) (binary & (name c) (name d))))"
    );
    assert_eq!(
        expr("a & b ^ c | d"),
        "(binary | (binary ^ (binary & (name a) (name b)) (name c)) (name d))"
    );
}

#[test]
fn every_new_binary_operator_is_left_associative() {
    assert_eq!(
        expr("a >> b >>> c << d"),
        "(binary << (binary >>> (binary >> (name a) (name b)) (name c)) (name d))"
    );
    assert_eq!(
        expr("a & b & c"),
        "(binary & (binary & (name a) (name b)) (name c))"
    );
    assert_eq!(
        expr("a | b | c"),
        "(binary | (binary | (name a) (name b)) (name c))"
    );
    assert_eq!(
        expr("a ^ b ^ c"),
        "(binary ^ (binary ^ (name a) (name b)) (name c))"
    );
}

#[test]
fn complement_is_a_prefix_operator_like_negation() {
    assert_eq!(
        expr("~x & -y"),
        "(binary & (unary ~ (name x)) (unary - (name y)))"
    );
    assert_eq!(expr("~~x"), "(unary ~ (unary ~ (name x)))");
    assert_eq!(expr("-~x"), "(unary - (unary ~ (name x)))");
    assert_eq!(expr("~a.b"), "(unary ~ (field (name a) b))");
}

#[test]
fn a_shift_requires_adjacent_tokens() {
    // Separated by a space, a comment or a line break, `> >` / `< <` are two operators: the second has no left operand.
    for e in [
        "a > > b",
        "a < < b",
        "a >> > b",
        "a > >> b",
        "a >>>> b",
        "a >\n> b",
        "a > // gap\n> b",
    ] {
        let d = expr_diags(e);
        assert!(
            d.first().is_some_and(|x| x.starts_with("syntax:")),
            "{e:?} must be refused: {d:?}"
        );
    }
    // No compound assignment and no `<<=` / `>>=` token: `>` followed by `>=` is not a shift.
    assert!(!expr_diags("a >>= b").is_empty());
    assert!(!expr_diags("a <<= b").is_empty());
}

#[test]
fn type_arguments_still_close_with_separate_tokens() {
    let src = "fn f(m: Map<Int, List<List<Int>>>) -> List<List<Int>> {\n    let xs: List<List<Int>> = []\n    let a = g::<List<List<Int>>>(xs) >> 1\n    let b = h.m::<List<List<Int>>>(1) >>> 2\n    let c = Box::<List<Int>>::wrap::<Bool>(1, true)\n    let d = k::<Int>(1) << 3\n    return xs\n}\n";
    let (program, diags) = parse(src);
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(
        to_sexpr(&program),
        "(program (fn f (params (m:Map<Int, List<List<Int>>>)) (ret List<List<Int>>) (block \
         (let xs:List<List<Int>> (list)) \
         (let a (binary >> (call g (type-args List<List<Int>>) (name xs)) (int 1))) \
         (let b (binary >>> (apply (field (name h) m) (type-args List<List<Int>>) (int 1)) (int 2))) \
         (let c (enum-ctor Box::wrap (type-args List<Int>) (member (type-args Bool)) (int 1) (bool true))) \
         (let d (binary << (call k (type-args Int) (int 1)) (int 3))) \
         (return (name xs)))))"
    );
}
