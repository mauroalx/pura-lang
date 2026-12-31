//! Explicit type arguments on member calls (`recv.name::<T>(…)`, `Type::name::<T>(…)`, `Type::<A>::name::<B>(…)`) and
//! local structural inference of type arguments (through generic applications, collections and function types), end
//! to end through the real compile-and-run path. Expected outputs and diagnostic codes are written by hand from the
//! language rules, not produced by the implementation under test.
#![cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use pura_cli::{exit, run_source};

struct Run {
    code: i32,
    out: String,
    err: String,
}

fn run_src(src: &str) -> Run {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_source("t.pr", src, &mut out, &mut err);
    Run {
        code,
        out: String::from_utf8_lossy(&out).into_owned(),
        err: String::from_utf8_lossy(&err).into_owned(),
    }
}

fn ok_out(src: &str) -> String {
    let r = run_src(src);
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}\n{src}", r.err);
    r.out
}

/// Whether a diagnostic rendering mentions `code`, written `category:CODE` (rendered `error[CODE] (category)`).
fn mentions(err: &str, code: &str) -> bool {
    let (cat, c) = code.split_once(':').expect("category:CODE");
    err.contains(&format!("[{c}] ({cat})"))
}

/// The program is rejected, the diagnostic `code` is reported, and its text contains `needle`.
fn rejected_with(src: &str, code: &str, needle: &str) {
    let r = run_src(src);
    assert_eq!(
        r.code,
        exit::COMPILE_ERROR,
        "must be rejected:\n{src}\n{}",
        r.err
    );
    assert!(
        mentions(&r.err, code),
        "expected {code}; stderr: {}\n{src}",
        r.err
    );
    assert!(
        r.err.contains(needle),
        "expected `{needle}` in: {}\n{src}",
        r.err
    );
}

const BOX: &str = "record Pair<A, B> {
    a: A,
    b: B,
}

record Box<T> {
    v: T,

    fn wrap<U>(v: T, u: U) -> Pair<T, U> {
        return Pair { a: v, b: u }
    }

    fn pair<U>(self, u: U) -> Pair<T, U> {
        return Pair { a: self.v, b: u }
    }

    fn empty<U>(self) -> List<U> {
        let out: List<U> = []
        return out
    }

    fn get(self) -> T {
        return self.v
    }
}

record Maker {
    n: Int,

    fn count(self) -> Int {
        return self.n
    }

    fn none<U>() -> List<U> {
        let out: List<U> = []
        return out
    }
}
";

fn with_box(main: &str) -> String {
    format!("{BOX}\n{main}")
}

#[test]
fn a_method_takes_its_own_type_arguments_explicitly() {
    let out = ok_out(&with_box(
        "fn main() {\n    let b = Box { v: 1 }\n    let e = b.empty::<String>()\n    print(e.len(), b.pair::<Bool>(true), b.empty::<List<Int>>().len())\n}\n",
    ));
    assert_eq!(out, "0 Pair { a: 1, b: true } 0\n");
}

#[test]
fn a_method_type_argument_is_checked_against_the_arguments() {
    rejected_with(
        &with_box("fn main() {\n    print(Box { v: 1 }.pair::<Bool>(2))\n}\n"),
        "semantic:E0009",
        "expects `Bool`",
    );
}

#[test]
fn an_uninferable_method_type_parameter_needs_type_arguments() {
    rejected_with(
        &with_box("fn main() {\n    print(Box { v: 1 }.empty().len())\n}\n"),
        "semantic:E0031",
        "cannot infer type argument",
    );
}

#[test]
fn method_type_arguments_compose_with_postfix_and_try() {
    let out = ok_out(&with_box(
        "fn first(xs: List<Int>) -> Option<Int> {\n    return xs.get(0)\n}\n\nfn run() -> Option<Int> {\n    var xs = Box { v: 7 }.empty::<Int>()\n    xs.push(Box { v: 5 }.get())\n    let n = first(xs)?\n    return Some(n + Box { v: 1 }.pair::<Int>(2).b)\n}\n\nfn main() {\n    print(run())\n}\n",
    ));
    assert_eq!(out, "Option::Some(7)\n");
}

#[test]
fn wrong_type_arguments_on_member_calls_are_rejected() {
    // Too many type arguments for the method's own parameters.
    rejected_with(
        &with_box("fn main() {\n    print(Box { v: 1 }.pair::<Int, Int>(1))\n}\n"),
        "semantic:E0031",
        "expects 1 type argument(s), found 2",
    );
    // A non-generic method.
    // A member of a generic type without parameters of its own takes none.
    rejected_with(
        &with_box("fn main() {\n    print(Box { v: 1 }.get::<Int>())\n}\n"),
        "semantic:E0031",
        "expects 0 type argument(s), found 1",
    );
    rejected_with(
        &with_box("fn main() {\n    print(Maker { n: 1 }.count::<Int>())\n}\n"),
        "semantic:E0031",
        "is not generic and takes no type arguments",
    );
    // A collection member.
    rejected_with(
        "fn main() {\n    let xs: List<Int> = [1]\n    print(xs.len::<Int>())\n}\n",
        "semantic:E0031",
        "takes no type arguments",
    );
    // A field of function type.
    rejected_with(
        "fn twice(n: Int) -> Int {\n    return n * 2\n}\n\nrecord H {\n    run: fn(Int) -> Int,\n}\n\nfn main() {\n    print(H { run: twice }.run::<Int>(1))\n}\n",
        "semantic:E0031",
        "takes no type arguments",
    );
    // A collection view in a `for` header is not a view when it has type arguments.
    rejected_with(
        "fn main() {\n    let m: Map<Int, Int> = [1: 2]\n    for k in m.keys::<Int>() {\n        print(k)\n    }\n}\n",
        "semantic:E0031",
        "takes no type arguments",
    );
}

#[test]
fn a_method_with_type_arguments_must_be_called() {
    rejected_with(
        &with_box("fn main() {\n    let f = Box { v: 1 }.empty::<Int>\n}\n"),
        "syntax:S0003",
        "must be called",
    );
}

#[test]
fn associated_functions_take_their_own_type_arguments() {
    let out = ok_out(&with_box(
        "fn main() {\n    print(Maker::none::<Int>().len(), Box::<Int>::wrap::<Bool>(1, false), Box::wrap(2, \"s\"))\n}\n",
    ));
    assert_eq!(out, "0 Pair { a: 1, b: false } Pair { a: 2, b: \"s\" }\n");
}

#[test]
fn wrong_type_arguments_on_associated_calls_are_rejected() {
    // A generic owner's type arguments are written with the member's.
    rejected_with(
        &with_box("fn main() {\n    print(Box::wrap::<Bool>(1, true))\n}\n"),
        "semantic:E0031",
        "must be written with those of `wrap`",
    );
    // An enum variant and a prelude collection constructor have no type parameters of their own.
    rejected_with(
        "enum E {\n    A(Int),\n}\n\nfn main() {\n    print(E::A::<Int>(1))\n}\n",
        "semantic:E0031",
        "takes no type arguments of its own",
    );
    rejected_with(
        "fn main() {\n    let xs = List::new::<Int>()\n}\n",
        "semantic:E0031",
        "takes no type arguments of its own",
    );
    rejected_with(
        &with_box("fn main() {\n    print(Maker::none::<Int, Int>().len())\n}\n"),
        "semantic:E0031",
        "expects 1 type argument(s), found 2",
    );
}

// ---- local structural inference -------------------------------------------------------------------------------

#[test]
fn type_arguments_are_inferred_through_collections_and_applications() {
    let out = ok_out(
        "record Pair<A, B> {\n    a: A,\n    b: B,\n}\n\nfn keep<T>(xs: List<T>) -> List<T> {\n    return xs\n}\n\nfn swap<A, B>(p: Pair<A, B>) -> Pair<B, A> {\n    return Pair { a: p.b, b: p.a }\n}\n\nfn size<K: Hashable, V>(m: Map<K, List<V>>) -> Int {\n    return m.len()\n}\n\nfn main() {\n    let xs: List<Int> = [1, 2]\n    let m: Map<String, List<Bool>> = [\"a\": [true]]\n    print(keep(xs), swap(Pair { a: 1, b: \"x\" }), size(m))\n}\n",
    );
    assert_eq!(out, "[1, 2] Pair { a: \"x\", b: 1 } 1\n");
}

#[test]
fn type_arguments_are_inferred_through_function_types() {
    let out = ok_out(
        "fn length(s: String) -> Int {\n    return 3\n}\n\nfn apply<T, U>(f: fn(T) -> U, x: T) -> U {\n    return f(x)\n}\n\nfn main() {\n    print(apply(length, \"abc\"), apply(fn(n: Int) -> Bool { return n > 1 }, 5))\n}\n",
    );
    assert_eq!(out, "3 true\n");
}

#[test]
fn type_arguments_are_inferred_through_nested_prelude_types() {
    let out = ok_out(
        "fn count<T>(o: Option<List<T>>) -> Int {\n    return match o {\n        Some(xs) => xs.len(),\n        None => 0,\n    }\n}\n\nfn main() {\n    let xs: List<Int> = [4, 5, 6]\n    print(count(Some(xs)))\n}\n",
    );
    assert_eq!(out, "3\n");
}

#[test]
fn record_literals_and_enum_constructors_infer_nested_parameters() {
    let out = ok_out(
        "record Bag<T> {\n    items: List<T>,\n}\n\nenum Tree<T> {\n    Leaf(T),\n    Many(List<T>),\n}\n\nfn main() {\n    let xs: List<Int> = [1]\n    let b = Bag { items: xs }\n    let t = Tree::Many(xs)\n    print(b.items, t)\n}\n",
    );
    assert_eq!(out, "[1] Tree::Many([1])\n");
}

#[test]
fn inferred_type_arguments_must_satisfy_their_bounds() {
    rejected_with(
        "fn twice(n: Int) -> Int {\n    return n * 2\n}\n\nfn same<T: Comparable>(xs: List<T>) -> Int {\n    return xs.len()\n}\n\nfn main() {\n    let fs: List<fn(Int) -> Int> = [twice]\n    print(same(fs))\n}\n",
        "semantic:E0031",
        "does not satisfy its declared bounds",
    );
}

#[test]
fn conflicting_nested_positions_are_reported() {
    rejected_with(
        "fn both<T>(a: List<T>, b: List<T>) -> Int {\n    return a.len() + b.len()\n}\n\nfn main() {\n    let xs: List<Int> = [1]\n    let ys: List<String> = [\"y\"]\n    print(both(xs, ys))\n}\n",
        "semantic:E0031",
        "conflicting types for type parameter #1 of `both`",
    );
}

#[test]
fn a_parameter_without_a_matching_position_is_ambiguous() {
    // Only in the result: inference never looks at how the result is used.
    rejected_with(
        "fn none<T>() -> List<T> {\n    let out: List<T> = []\n    return out\n}\n\nfn main() {\n    let xs: List<Int> = none()\n    print(xs)\n}\n",
        "semantic:E0031",
        "cannot infer type argument #1 of `none`",
    );
    // A constructor mismatch binds nothing.
    rejected_with(
        "fn keep<T>(xs: List<T>) -> List<T> {\n    return xs\n}\n\nfn main() {\n    print(keep(5))\n}\n",
        "semantic:E0031",
        "cannot infer type argument #1 of `keep`",
    );
}

#[test]
fn inference_inside_a_generic_body_binds_the_callers_parameters() {
    let out = ok_out(
        "fn keep<T>(xs: List<T>) -> List<T> {\n    return xs\n}\n\nfn twice<U>(xs: List<U>) -> Int {\n    return keep(xs).len() + keep(xs).len()\n}\n\nfn main() {\n    let xs: List<Int> = [1, 2]\n    print(twice(xs))\n}\n",
    );
    assert_eq!(out, "4\n");
}
