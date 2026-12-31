//! Members declared in the body of a record or enum, end to end through the real compile-and-run path: methods
//! (`recv.name(args)`) and associated functions (`Type::name(args)`), the owner-module rule and per-member `pub`
//! across real module trees, name conflicts, and the evaluation order of the receiver. Expected outputs and diagnostic
//! codes are written by hand from the language rules, not produced by the implementation under test.
#![cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};

use pura_cli::{exit, run_path_with, run_source, RunArgs, RunOptions};

static SEQ: AtomicU32 = AtomicU32::new(0);

/// A project tree in a fresh directory under the system temporary directory, removed on drop.
struct Tree(PathBuf);

impl Tree {
    fn new(files: &[(&str, &str)]) -> Self {
        let base = fs::canonicalize(std::env::temp_dir()).expect("temp");
        let root = base.join(format!(
            "pura-members-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&root).expect("create");
        assert!(fs::canonicalize(&root)
            .expect("canonical")
            .starts_with(&base));
        let t = Tree(root);
        for (p, s) in files {
            let path = t.0.join(p);
            fs::create_dir_all(path.parent().expect("parent")).expect("dirs");
            fs::write(path, s).expect("write");
        }
        t
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Run {
    code: i32,
    out: String,
    err: String,
}

fn run_tree(t: &Tree, entry: &str) -> Run {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let args = RunArgs {
        path: t.0.join(entry),
        ..RunArgs::default()
    };
    let code = run_path_with(&args, &mut out, &mut err, RunOptions::default());
    Run {
        code,
        out: String::from_utf8_lossy(&out).into_owned(),
        err: String::from_utf8_lossy(&err).into_owned(),
    }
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

/// The program is rejected and the diagnostic `code` (e.g. `semantic:E0021`) is reported.
fn rejected_with(src: &str, code: &str) {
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
}

#[test]
fn methods_and_associated_functions_of_a_record() {
    let src = "record Point {\n    x: Int,\n    y: Int,\n\n    fn origin() -> Point {\n        return Point { x: 0, y: 0 }\n    }\n\n    fn new(x: Int, y: Int) -> Point {\n        return Point { x: x, y: y }\n    }\n\n    fn moved(self, dx: Int, dy: Int) -> Point {\n        return Point { x: self.x + dx, y: self.y + dy }\n    }\n\n    fn sum(self) -> Int {\n        return self.x + self.y\n    }\n}\n\nfn main() {\n    let p = Point::new(1, 2)\n    print(p.sum(), p.moved(10, 20).sum(), Point::origin().moved(3, 4))\n    print(p)\n}\n";
    assert_eq!(
        ok_out(src),
        "3 33 Point { x: 3, y: 4 }\nPoint { x: 1, y: 2 }\n"
    );
}

#[test]
fn methods_of_an_enum_and_match_on_self() {
    let src = "enum Shape {\n    Square(Int),\n    Rect(Int, Int),\n\n    fn area(self) -> Int {\n        match self {\n            Square(s) => { return s * s }\n            Rect(w, h) => { return w * h }\n        }\n        return 0\n    }\n\n    fn unit() -> Shape {\n        return Shape::Square(1)\n    }\n}\n\nfn main() {\n    print(Shape::Rect(2, 3).area(), Shape::unit().area())\n}\n";
    assert_eq!(ok_out(src), "6 1\n");
}

#[test]
fn members_of_a_generic_record_take_the_receivers_type_arguments() {
    let src = "record Box<T> {\n    value: T,\n\n    fn of(v: T) -> Box<T> {\n        return Box { value: v }\n    }\n\n    fn get(self) -> T {\n        return self.value\n    }\n\n    fn with(self, v: T) -> Box<T> {\n        return Box { value: v }\n    }\n\n    fn pair<U>(self, other: U) -> Pair<T, U> {\n        return Pair { a: self.value, b: other }\n    }\n}\n\nrecord Pair<A, B> {\n    a: A,\n    b: B,\n}\n\nfn first<T>(b: Box<T>) -> T {\n    return b.get()\n}\n\nfn main() {\n    let b = Box::of(5)\n    print(b.get(), b.with(7).get(), first::<String>(Box::of(\"s\")), b.pair(true))\n    print(Box::<String>::of(\"t\").get())\n}\n";
    assert_eq!(ok_out(src), "5 7 s Pair { a: 5, b: true }\nt\n");
}

#[test]
fn a_receiver_argument_mismatch_is_an_argument_type_error() {
    let src = "record Box<T> {\n    value: T,\n\n    fn with(self, v: T) -> Box<T> {\n        return Box { value: v }\n    }\n}\n\nfn main() {\n    let b = Box { value: 1 }\n    print(b.with(\"x\"))\n}\n";
    rejected_with(src, "semantic:E0009");
}

#[test]
fn chains_try_and_unit_results_compose_with_declared_methods() {
    let src = "record Counter {\n    n: Int,\n\n    fn inc(self) -> Counter {\n        return Counter { n: self.n + 1 }\n    }\n\n    fn checked(self) -> Result<Counter, String> {\n        if self.n > 2 {\n            return Err(\"too big\")\n        }\n        return Ok(self)\n    }\n\n    fn show(self) {\n        print(\"n =\", self.n)\n    }\n}\n\nfn run(c: Counter) -> Result<Int, String> {\n    let d = c.inc().checked()?.inc().checked()?\n    return Ok(d.n)\n}\n\nfn main() {\n    print(run(Counter { n: 0 }), run(Counter { n: 1 }))\n    Counter { n: 9 }.inc().show()\n}\n";
    assert_eq!(
        ok_out(src),
        "Result::Ok(2) Result::Err(\"too big\")\nn = 10\n"
    );
}

#[test]
fn a_value_receiver_is_a_copy_and_self_is_immutable() {
    // The method works on a copy of the receiver: the caller's binding is unchanged.
    let src = "record P {\n    x: Int,\n\n    fn bumped(self) -> P {\n        var c = self\n        c.x = c.x + 1\n        return c\n    }\n}\n\nfn main() {\n    var p = P { x: 1 }\n    let q = p.bumped()\n    print(p.x, q.x)\n}\n";
    assert_eq!(ok_out(src), "1 2\n");
    // `self` is an immutable parameter: no write-back through the receiver.
    rejected_with(
        "record P {\n    x: Int,\n\n    fn reset(self) {\n        self.x = 0\n    }\n}\n\nfn main() {\n    var p = P { x: 1 }\n    p.reset()\n}\n",
        "semantic:E0012",
    );
}

#[test]
fn a_field_wins_over_a_member_and_locals_never_take_part() {
    // A local named like a member does not change member lookup; a function-typed field is called as a field.
    let src = "record H {\n    run: fn(Int) -> Int,\n\n    fn twice(self, x: Int) -> Int {\n        return self.run(self.run(x))\n    }\n}\n\nfn main() {\n    let twice = 100\n    let h = H { run: fn(x: Int) -> Int { return x + 1 } }\n    print(h.run(1), h.twice(1), twice)\n}\n";
    assert_eq!(ok_out(src), "2 3 100\n");
}

#[test]
fn the_receiver_of_a_declared_method_is_evaluated_once_before_the_arguments() {
    let src = "record P {\n    x: Int,\n\n    fn add(self, a: Int, b: Int) -> Int {\n        return self.x + a + b\n    }\n}\n\nfn recv() -> P {\n    print(\"receiver\")\n    return P { x: 100 }\n}\n\nfn arg(n: Int) -> Int {\n    print(\"argument\", n)\n    return n\n}\n\nfn main() {\n    print(recv().add(arg(1), arg(2)))\n}\n";
    assert_eq!(ok_out(src), "receiver\nargument 1\nargument 2\n103\n");
}

#[test]
fn member_name_conflicts_are_declaration_errors() {
    // A member named like a field, like a variant, or declared twice.
    rejected_with(
        "record P {\n    x: Int,\n\n    fn x(self) -> Int {\n        return 1\n    }\n}\n\nfn main() {\n}\n",
        "semantic:E0021",
    );
    rejected_with(
        "enum E {\n    A,\n\n    fn A() -> E {\n        return E::A\n    }\n}\n\nfn main() {\n}\n",
        "semantic:E0021",
    );
    rejected_with(
        "record P {\n    x: Int,\n\n    fn m(self) {\n    }\n\n    fn m() {\n    }\n}\n\nfn main() {\n}\n",
        "semantic:E0021",
    );
    // A member's own type parameter cannot repeat one of its type's.
    rejected_with(
        "record B<T> {\n    v: T,\n\n    fn f<T>(self, x: T) {\n    }\n}\n\nfn main() {\n}\n",
        "semantic:E0021",
    );
}

#[test]
fn members_are_not_names_and_not_values() {
    let decl = "record P {\n    x: Int,\n\n    fn sum(self) -> Int {\n        return self.x\n    }\n\n    fn make() -> P {\n        return P { x: 1 }\n    }\n}\n\n";
    // Not bound as a top-level function.
    rejected_with(
        &format!("{decl}fn main() {{\n    print(sum(P {{ x: 1 }}))\n}}\n"),
        "semantic:E0007",
    );
    rejected_with(
        &format!("{decl}fn main() {{\n    print(make())\n}}\n"),
        "semantic:E0007",
    );
    // Named without a call.
    rejected_with(
        &format!("{decl}fn main() {{\n    let f = P::make().sum\n}}\n"),
        "semantic:E0062",
    );
    rejected_with(
        &format!("{decl}fn main() {{\n    let f = P::make\n}}\n"),
        "semantic:E0062",
    );
    // A method through the type path, an associated function on a value, an unknown member.
    rejected_with(
        &format!("{decl}fn main() {{\n    print(P::sum(P::make()))\n}}\n"),
        "semantic:E0061",
    );
    rejected_with(
        &format!("{decl}fn main() {{\n    print(P::make().make())\n}}\n"),
        "semantic:E0061",
    );
    rejected_with(
        &format!("{decl}fn main() {{\n    print(P::make().nope())\n}}\n"),
        "semantic:E0061",
    );
    // A top-level function of the same name stays independent.
    assert_eq!(
        ok_out(&format!("{decl}fn sum(n: Int) -> Int {{\n    return n * 10\n}}\nfn main() {{\n    print(sum(2), P::make().sum())\n}}\n")),
        "20 1\n"
    );
}

#[test]
fn member_declaration_syntax_errors() {
    // A receiver with a type, `pub` before something other than `fn`, a field after a member.
    rejected_with(
        "record P {\n    x: Int,\n\n    fn f(self: P) {\n    }\n}\n\nfn main() {\n}\n",
        "syntax:S0022",
    );
    rejected_with(
        "record P {\n    x: Int,\n\n    pub y: Int\n}\n\nfn main() {\n}\n",
        "syntax:S0022",
    );
    rejected_with(
        "record P {\n    fn f(self) {\n    }\n    x: Int\n}\n\nfn main() {\n}\n",
        "syntax:S0022",
    );
}

#[test]
fn self_outside_a_member_is_an_ordinary_name() {
    let src = "fn f(self: Int) -> Int {\n    return self + 1\n}\n\nfn main() {\n    let self = f(1)\n    print(self)\n}\n";
    assert_eq!(ok_out(src), "2\n");
}

#[test]
fn per_member_visibility_across_modules() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import geo\nfrom geo import Point\n\nfn main() {\n    let p = Point::new(3, 4)\n    print(p.norm1(), geo.peek(Point::new(1, -1)), Point::new(1, -1).norm1())\n}\n",
        ),
        (
            "geo.pr",
            "pub record Point {\n    x: Int,\n    y: Int,\n\n    pub fn new(x: Int, y: Int) -> Point {\n        return Point { x: x, y: y }\n    }\n\n    pub fn norm1(self) -> Int {\n        return abs(self.x) + abs(self.y)\n    }\n\n    fn secret(self) -> Int {\n        return 42\n    }\n}\n\nfn abs(n: Int) -> Int {\n    if n < 0 {\n        return 0 - n\n    }\n    return n\n}\n\npub fn peek(p: Point) -> Int {\n    return p.secret()\n}\n",
        ),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    assert_eq!(r.out, "7 42 2\n");
}

#[test]
fn a_private_member_is_private_to_its_module() {
    let geo = "pub record Point {\n    x: Int,\n\n    pub fn new(x: Int) -> Point {\n        return Point { x: x }\n    }\n\n    fn secret(self) -> Int {\n        return 42\n    }\n\n    fn hidden() -> Point {\n        return Point { x: 0 }\n    }\n}\n";
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import Point\n\nfn main() {\n    print(Point::new(1).secret())\n}\n",
        ),
        ("geo.pr", geo),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "stderr: {}", r.err);
    assert!(mentions(&r.err, "semantic:E0043"), "{}", r.err);
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import Point\n\nfn main() {\n    print(Point::hidden())\n}\n",
        ),
        ("geo.pr", geo),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "stderr: {}", r.err);
    assert!(mentions(&r.err, "semantic:E0043"), "{}", r.err);
}

#[test]
fn a_public_member_cannot_expose_a_private_type() {
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import Point\n\nfn main() {\n    print(Point { x: 1 }.x)\n}\n",
        ),
        (
            "geo.pr",
            "record Hidden {\n    v: Int,\n}\n\npub record Point {\n    x: Int,\n\n    pub fn leak(self) -> Hidden {\n        return Hidden { v: self.x }\n    }\n}\n",
        ),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "stderr: {}", r.err);
    assert!(mentions(&r.err, "semantic:E0045"), "{}", r.err);
}

/// The semantic diagnostic codes of a single-module program, in order (`semantic:E…`).
fn semantic_codes(src: &str) -> Vec<String> {
    let (_, parsed) = pura_parser::parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = pura_sema::analyze_with_options(
        &parsed.program,
        usize::MAX,
        pura_sema::AnalysisOptions::default(),
    );
    a.diagnostics
        .semantic_ids()
        .into_iter()
        .map(|c| c.to_string())
        .collect()
}

/// A call `recv.name(…)` on a record or enum that has neither a field nor a member `name` is `semantic:E0061`, whether
/// or not the type declares members (records, enums, their generic forms, open receivers in generic code, with or
/// without type arguments on the call); the arguments are still typed for their own diagnostics. Unchanged: `recv.name`
/// without a call is `semantic:E0025`, as is a call on a receiver that is not a record or enum; an unknown name on the
/// type path (`P::nope()`) is `semantic:E0027` with or without declared members.
#[test]
fn an_unknown_member_call_is_e0061_whether_or_not_the_type_declares_members() {
    let e0061 = || vec!["semantic:E0061".to_string()];
    let e0025 = || vec!["semantic:E0025".to_string()];
    let cases: Vec<(&str, Vec<String>)> = vec![
        // Types without members.
        ("record P { x: Int }\nfn main() {\n    let p = P { x: 1 }\n    print(p.nope())\n}\n", e0061()),
        ("enum E { A, B }\nfn main() {\n    let e = E::A\n    print(e.nope(1))\n}\n", e0061()),
        ("record B<T> { v: T }\nfn main() {\n    let b = B { v: 1 }\n    print(b.nope())\n}\n", e0061()),
        ("enum O<T> { N, S(T) }\nfn main() {\n    let o = O::<Int>::S(1)\n    print(o.nope())\n}\n", e0061()),
        ("record P { x: Int }\nfn main() {\n    let p = P { x: 1 }\n    print(p.nope::<Int>())\n}\n", e0061()),
        ("record B<T> { v: T }\nfn f<T>(b: B<T>) {\n    b.nope()\n}\nfn main() {\n}\n", e0061()),
        // The arguments are typed first: their own error, then the unknown member.
        (
            "record P { x: Int }\nfn main() {\n    let p = P { x: 1 }\n    print(p.nope(1 + true))\n}\n",
            vec!["semantic:E0016".to_string(), "semantic:E0061".to_string()],
        ),
        // A type with members (the rule before the unification, kept).
        ("record P {\n    x: Int,\n\n    fn one(self) -> Int {\n        return 1\n    }\n}\nfn main() {\n    print(P { x: 1 }.nope())\n}\n", e0061()),
        // Unchanged: an access without a call, and a call on a receiver that is not a record or enum.
        ("record P { x: Int }\nfn main() {\n    let p = P { x: 1 }\n    let y = p.nope\n}\n", e0025()),
        ("enum E { A }\nfn main() {\n    let y = E::A.nope\n}\n", e0025()),
        ("fn main() {\n    let n = 1\n    print(n.nope())\n}\n", e0025()),
        // The type path, with and without declared members.
        (
            "record P { x: Int }\nfn main() {\n    print(P::nope())\n}\n",
            vec!["semantic:E0027".to_string()],
        ),
        (
            "record P {\n    x: Int,\n\n    fn one() -> Int {\n        return 1\n    }\n}\nfn main() {\n    print(P::nope())\n}\n",
            vec!["semantic:E0027".to_string()],
        ),
    ];
    for (src, want) in cases {
        assert_eq!(semantic_codes(src), want, "{src}");
    }
    let r = run_src(
        "record P { x: Int }\nfn main() {\n    let p = P { x: 1 }\n    print(p.nope())\n}\n",
    );
    assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
    assert!(
        r.err.contains("no field or method `nope` on `P`"),
        "{}",
        r.err
    );
}
