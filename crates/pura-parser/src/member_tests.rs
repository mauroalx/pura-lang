//! Member functions in record and enum bodies: the receiver desugaring, the owner's type parameters, per-member `pub`,
//! and the contextual `self`.

use super::*;
use pura_ast::to_sexpr;

fn parse(src: &str) -> (Program, Vec<String>) {
    let (_, p) = parse_source("t.pr", src);
    (p.program, p.diagnostics.semantic_ids())
}

#[test]
fn a_method_receives_self_typed_as_its_owner_and_inherits_the_owner_type_parameters() {
    let src = "record Box<T: Equatable> {\n    v: T,\n\n    pub fn get(self) -> T {\n        return self.v\n    }\n\n    fn of<U>(x: U) -> Int {\n        return 1\n    }\n}\n";
    let (program, diags) = parse(src);
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(
        to_sexpr(&program),
        "(program (record Box (generics (T Equatable)) (fields (v:T)) \
         (pub-member method (fn get (generics (T Equatable)) (params (self:Box<T>)) (ret T) \
         (block (return (field (name self) v))))) \
         (member assoc (fn of (generics (T Equatable) (U)) (params (x:U)) (ret Int) (block (return (int 1)))))))"
    );
    let Item::Record(r) = &program.items[0] else {
        panic!("record expected");
    };
    assert!(r.members[0].receiver && !r.members[1].receiver);
    assert_eq!(
        (r.members[0].owner_params, r.members[1].owner_params),
        (1, 1)
    );
    // The copied owner parameter has a node identity of its own.
    assert_ne!(
        r.generic_params[0].name.id,
        r.members[0].func.generic_params[0].name.id
    );
}

#[test]
fn enum_members_follow_the_variants_and_a_trailing_comma_is_optional() {
    for src in [
        "enum E {\n    A,\n    B(Int),\n    fn f(self) {\n    }\n}\n",
        "enum E {\n    A,\n    B(Int)\n    fn f(self) {\n    }\n}\n",
    ] {
        let (program, diags) = parse(src);
        assert!(diags.is_empty(), "{diags:?}");
        assert_eq!(
            to_sexpr(&program),
            "(program (enum E (variants (A) (B Int)) (member method (fn f (params (self:E)) (block)))))"
        );
    }
}

#[test]
fn programs_and_functions_list_members_at_the_position_of_their_type() {
    let src = "fn a() {\n}\nrecord P {\n    x: Int,\n    fn m(self) {\n    }\n    fn n() {\n    }\n}\nfn b() {\n}\n";
    let (program, diags) = parse(src);
    assert!(diags.is_empty(), "{diags:?}");
    let names: Vec<String> = program
        .functions()
        .map(|(f, owner)| match owner {
            Some(o) => pura_ast::member_display_name(&o.name.name, &f.name.name),
            None => f.name.name.to_string(),
        })
        .collect();
    assert_eq!(names, ["a", "P::m", "P::n", "b"]);
}

#[test]
fn malformed_member_declarations_are_syntax_errors() {
    for src in [
        "record P {\n    fn f(self: P) {\n    }\n}\n",
        "record P {\n    pub x: Int\n}\n",
        "record P {\n    fn f(self) {\n    }\n    x: Int\n}\n",
        "enum E {\n    fn f() {\n    }\n    A\n}\n",
    ] {
        assert_eq!(parse(src).1, ["syntax:S0022"], "{src}");
    }
    // `self` after another parameter is an ordinary parameter name that needs a type (the first diagnostic; the
    // recovery after a malformed parameter list is the one of every parameter list).
    assert_eq!(
        parse("record P {\n    fn f(a: Int, self) {\n    }\n}\n")
            .1
            .first()
            .map(String::as_str),
        Some("syntax:S0003")
    );
}

#[test]
fn self_is_an_ordinary_name_outside_a_member() {
    let (_, diags) = parse("fn f(self: Int) -> Int {\n    let self2 = self\n    return self2\n}\n");
    assert!(diags.is_empty(), "{diags:?}");
}

#[test]
fn priv_marks_a_field_only_when_a_field_name_follows_it() {
    let src = "record P {\n    priv days: Int,\n    priv: Bool,\n    priv priv: String,\n}\n";
    let (program, diags) = parse(src);
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(
        to_sexpr(&program),
        "(program (record P (fields (priv days:Int) (priv:Bool) (priv priv:String))))"
    );
    // `priv` before a member function is not a field marker.
    assert_eq!(
        parse("record P {\n    x: Int,\n    priv fn f(self) {\n    }\n}\n").1,
        ["syntax:S0022"]
    );
    // An enum has no field markers: `priv` is a variant name there, and a second name after it is an error.
    assert!(!parse("enum E {\n    priv days\n}\n").1.is_empty());
}

#[test]
fn member_calls_take_explicit_type_arguments_after_the_member_name() {
    let src = "fn main() {\n    let a = b.m::<List<Int>>(1)?.n::<T, U>()\n    let c = Box::<Int>::wrap::<Bool>(1, true)\n    let d = Maker::none::<Int>()\n    let e = x.y < z\n}\n";
    let (program, diags) = parse(src);
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(
        to_sexpr(&program),
        "(program (fn main (params) (block \
         (let a (apply (field (try (apply (field (name b) m) (type-args List<Int>) (int 1))) n) (type-args T, U))) \
         (let c (enum-ctor Box::wrap (type-args Int) (member (type-args Bool)) (int 1) (bool true))) \
         (let d (enum-ctor Maker::none (member (type-args Int)))) \
         (let e (binary < (field (name x) y) (name z))))))"
    );
    // The call is required after member type arguments.
    assert_eq!(
        parse("fn main() {\n    let f = b.m::<Int>\n}\n")
            .1
            .first()
            .map(String::as_str),
        Some("syntax:S0003")
    );
    assert_eq!(
        parse("fn main() {\n    let f = T::m::<Int>\n}\n")
            .1
            .first()
            .map(String::as_str),
        Some("syntax:S0003")
    );
}
