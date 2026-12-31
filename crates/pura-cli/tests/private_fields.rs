//! Private record fields (`priv name: Type`), end to end through the real compile-and-run path over real module trees:
//! only the module that declares the record may read or write a private field or construct the record with a literal;
//! every other module goes through the record's functions. Privacy is a compile-time access rule of the declaration,
//! independent of type arguments. Expected outputs and diagnostic codes are written by hand from the language rules,
//! not produced by the implementation under test.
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
            "pura-privfields-{}-{}",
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

/// How many error diagnostics a rendering contains.
fn error_count(err: &str) -> usize {
    err.matches("error[").count()
}

/// The module `geo` of most trees below: a public record with one private and one public field, a generic record with
/// a private field, and functions of the module that use the private fields.
const GEO: &str = "pub record Date {
    priv days: Int,
    label: String,

    pub fn new(days: Int, label: String) -> Date {
        return Date { days: days, label: label }
    }

    pub fn day_count(self) -> Int {
        return self.days
    }

    pub fn later(self, n: Int) -> Date {
        var d = self
        d.days = d.days + n
        return d
    }
}

pub record Cell<T> {
    priv value: T,
    pub fn of(v: T) -> Cell<T> {
        return Cell { value: v }
    }
    pub fn get(self) -> T {
        return self.value
    }
}

pub fn peek(d: Date) -> Int {
    return d.days * 10
}
";

/// The tree `main.pr` + `geo.pr`, compiled and run.
fn with_geo(main: &str) -> Run {
    let t = Tree::new(&[("main.pr", main), ("geo.pr", GEO)]);
    run_tree(&t, "main.pr")
}

/// `main` is rejected with exactly one diagnostic, `E0043`, whose message contains `needle`.
fn rejected_once_with_e0043(main: &str, needle: &str) {
    let r = with_geo(main);
    assert_eq!(
        r.code,
        exit::COMPILE_ERROR,
        "must be rejected:\n{main}\n{}",
        r.err
    );
    assert!(mentions(&r.err, "semantic:E0043"), "{}\n{main}", r.err);
    assert!(
        r.err.contains(needle),
        "expected `{needle}` in: {}\n{main}",
        r.err
    );
    assert_eq!(
        error_count(&r.err),
        1,
        "exactly one error expected: {}\n{main}",
        r.err
    );
}

#[test]
fn the_declaring_module_reads_writes_and_constructs_private_fields() {
    let r = with_geo(
        "import geo
from geo import Date, Cell

fn main() {
    let d = Date::new(3, \"x\")
    print(d.day_count(), d.later(4).day_count(), geo.peek(d), d.label, Cell::of(true).get())
}
",
    );
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    assert_eq!(r.out, "3 7 30 x true\n");
}

#[test]
fn a_single_module_program_uses_its_own_private_fields_freely() {
    let out = ok_out(
        "record Counter {
    priv n: Int,
    fn bump(self) -> Counter {
        return Counter { n: self.n + 1 }
    }
}

fn main() {
    var c = Counter { n: 1 }
    c.n = c.n + 10
    print(c.bump().n)
}
",
    );
    assert_eq!(out, "12\n");
}

#[test]
fn reading_a_private_field_outside_its_module_is_rejected() {
    rejected_once_with_e0043(
        "from geo import Date\n\nfn main() {\n    print(Date::new(1, \"a\").days)\n}\n",
        "field `days` of `$app:geo.Date` is private to module `$app:geo`",
    );
    // Through a qualified type path and a binding.
    rejected_once_with_e0043(
        "import geo\n\nfn main() {\n    let d = geo.Date::new(1, \"a\")\n    let n: Int = d.days\n    print(n)\n}\n",
        "field `days` of `$app:geo.Date` is private",
    );
}

#[test]
fn writing_a_private_field_outside_its_module_is_rejected() {
    rejected_once_with_e0043(
        "from geo import Date\n\nfn main() {\n    var d = Date::new(1, \"a\")\n    d.days = 5\n    print(d.label)\n}\n",
        "field `days` of `$app:geo.Date` is private",
    );
}

#[test]
fn the_public_fields_of_a_record_with_private_fields_stay_public() {
    let r = with_geo(
        "from geo import Date\n\nfn main() {\n    var d = Date::new(1, \"a\")\n    d.label = \"b\"\n    print(d.label)\n}\n",
    );
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    assert_eq!(r.out, "b\n");
}

#[test]
fn constructing_a_record_with_a_private_field_outside_its_module_is_rejected() {
    // Even when every field is written, and the diagnostic is the only one (no shape error for fields the module
    // may not name).
    rejected_once_with_e0043(
        "from geo import Date\n\nfn main() {\n    print(Date { days: 1, label: \"a\" }.label)\n}\n",
        "cannot construct `$app:geo.Date` outside module `$app:geo`: its field `days` is private",
    );
    rejected_once_with_e0043(
        "from geo import Date\n\nfn main() {\n    print(Date { label: \"a\" }.label)\n}\n",
        "cannot construct `$app:geo.Date` outside module `$app:geo`",
    );
}

#[test]
fn a_record_without_private_fields_is_still_constructed_anywhere() {
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import P\n\nfn main() {\n    print(P { x: 1 }.x)\n}\n",
        ),
        ("geo.pr", "pub record P {\n    x: Int,\n}\n"),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    assert_eq!(r.out, "1\n");
}

#[test]
fn privacy_belongs_to_the_generic_declaration_under_every_type_argument() {
    // Concrete instance.
    rejected_once_with_e0043(
        "from geo import Cell\n\nfn main() {\n    print(Cell::of(5).value)\n}\n",
        "field `value` of `$app:geo.Cell` is private to module `$app:geo`",
    );
    // Open application inside a generic function of another module (checked once, generically).
    rejected_once_with_e0043(
        "from geo import Cell\n\nfn take<T>(c: Cell<T>) -> T {\n    return c.value\n}\n\nfn main() {\n    print(take(Cell::of(5)))\n}\n",
        "field `value` of `$app:geo.Cell` is private",
    );
    // Generic literal, inferred and with explicit type arguments.
    rejected_once_with_e0043(
        "from geo import Cell\n\nfn main() {\n    print(Cell { value: 5 }.get())\n}\n",
        "cannot construct `$app:geo.Cell` outside module `$app:geo`",
    );
    rejected_once_with_e0043(
        "from geo import Cell\n\nfn main() {\n    print(Cell::<Int> { value: 5 }.get())\n}\n",
        "cannot construct `$app:geo.Cell` outside module `$app:geo`",
    );
}

#[test]
fn a_private_field_of_function_type_cannot_be_called_from_outside() {
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import H\n\nfn main() {\n    print(H::make().run(2))\n}\n",
        ),
        (
            "geo.pr",
            "fn twice(n: Int) -> Int {\n    return n * 2\n}\n\npub record H {\n    priv run: fn(Int) -> Int,\n    pub fn make() -> H {\n        return H { run: twice }\n    }\n    pub fn call(self, n: Int) -> Int {\n        return self.run(n)\n    }\n}\n",
        ),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "stderr: {}", r.err);
    assert!(mentions(&r.err, "semantic:E0043"), "{}", r.err);
    assert!(
        r.err.contains("field `run` of `$app:geo.H` is private"),
        "{}",
        r.err
    );
    // The record's own method calls it.
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import H\n\nfn main() {\n    print(H::make().call(21))\n}\n",
        ),
        (
            "geo.pr",
            "fn twice(n: Int) -> Int {\n    return n * 2\n}\n\npub record H {\n    priv run: fn(Int) -> Int,\n    pub fn make() -> H {\n        return H { run: twice }\n    }\n    pub fn call(self, n: Int) -> Int {\n        return self.run(n)\n    }\n}\n",
        ),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    assert_eq!(r.out, "42\n");
}

#[test]
fn a_private_field_in_the_middle_of_a_path_is_rejected() {
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import Outer\n\nfn main() {\n    print(Outer::make().inner.x)\n}\n",
        ),
        (
            "geo.pr",
            "pub record Inner {\n    x: Int,\n}\n\npub record Outer {\n    priv inner: Inner,\n    pub fn make() -> Outer {\n        return Outer { inner: Inner { x: 7 } }\n    }\n}\n",
        ),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "stderr: {}", r.err);
    assert!(
        r.err
            .contains("field `inner` of `$app:geo.Outer` is private"),
        "{}",
        r.err
    );
    assert_eq!(error_count(&r.err), 1, "{}", r.err);
}

#[test]
fn binding_a_whole_value_in_a_pattern_gives_no_access_to_its_private_fields() {
    // There are no record patterns; a binding pattern names the whole value, and a field access on it is checked.
    rejected_once_with_e0043(
        "from geo import Date\n\nfn main() {\n    let n = match Date::new(1, \"a\") {\n        d => d.days,\n    }\n    print(n)\n}\n",
        "field `days` of `$app:geo.Date` is private",
    );
}

#[test]
fn structural_equality_still_compares_private_fields() {
    // Equality is a property of the value, not a named access: two dates with equal public fields and different
    // private fields are different values.
    let r = with_geo(
        "from geo import Date\n\nfn main() {\n    print(Date::new(1, \"a\") == Date::new(2, \"a\"), Date::new(1, \"a\") == Date::new(1, \"a\"))\n}\n",
    );
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    assert_eq!(r.out, "false true\n");
}

#[test]
fn a_private_field_may_have_a_non_public_type_but_a_public_field_may_not() {
    let geo_ok = "record Secret {\n    v: Int,\n}\n\npub record Vault {\n    priv s: Secret,\n    pub fn make(n: Int) -> Vault {\n        return Vault { s: Secret { v: n } }\n    }\n    pub fn open(self) -> Int {\n        return self.s.v\n    }\n}\n";
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import Vault\n\nfn main() {\n    print(Vault::make(9).open())\n}\n",
        ),
        ("geo.pr", geo_ok),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    assert_eq!(r.out, "9\n");
    // The same for a generic record.
    let geo_generic = "record Secret {\n    v: Int,\n}\n\npub record Vault<T> {\n    priv s: Secret,\n    t: T,\n    pub fn make(n: Int, t: T) -> Vault<T> {\n        return Vault { s: Secret { v: n }, t: t }\n    }\n    pub fn open(self) -> Int {\n        return self.s.v\n    }\n}\n";
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import Vault\n\nfn main() {\n    print(Vault::make(8, true).open())\n}\n",
        ),
        ("geo.pr", geo_generic),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    assert_eq!(r.out, "8\n");
    // A public field of a public record still cannot expose a non-public type.
    let t = Tree::new(&[
        (
            "main.pr",
            "from geo import Vault\n\nfn main() {\n    print(1)\n}\n",
        ),
        (
            "geo.pr",
            "record Secret {\n    v: Int,\n}\n\npub record Vault {\n    s: Secret,\n}\n",
        ),
    ]);
    let r = run_tree(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "stderr: {}", r.err);
    assert!(mentions(&r.err, "semantic:E0045"), "{}", r.err);
}

#[test]
fn priv_is_a_contextual_marker_not_a_reserved_word() {
    // A field named `priv`, a private field named `priv`, and `priv` as an ordinary binding.
    let out = ok_out(
        "record A {\n    priv: Int,\n    priv priv2: Int,\n}\n\nrecord B {\n    priv priv: Int,\n}\n\nfn main() {\n    let priv = A { priv: 1, priv2: 2 }\n    print(priv.priv, priv.priv2, B { priv: 3 }.priv)\n}\n",
    );
    assert_eq!(out, "1 2 3\n");
}

#[test]
fn priv_before_a_member_function_is_a_syntax_error() {
    rejected_with(
        "record A {\n    x: Int,\n    priv fn f(self) -> Int {\n        return 1\n    }\n}\n\nfn main() {\n    print(1)\n}\n",
        "syntax:S0022",
    );
}

#[test]
fn printing_shows_the_public_fields_and_an_ellipsis_for_private_ones() {
    // Printing never shows a private field's value: the public fields, then `..`. This holds in every module, the
    // declaring one included (the rendering belongs to the value, not to the module printing it).
    let r = with_geo(
        "from geo import Date, Cell\n\nfn main() {\n    print(Date::new(4, \"x\"))\n    print(Cell::of(7), Cell::of(\"s\"))\n}\n",
    );
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    // A record of another module is printed with its module-qualified name.
    assert_eq!(
        r.out,
        "$app:geo.Date { label: \"x\", .. }\n$app:geo.Cell { .. } $app:geo.Cell { .. }\n"
    );
}

#[test]
fn printing_inside_the_declaring_module_also_hides_private_fields() {
    let out = ok_out(
        "record Counter {
    priv n: Int,
}

record Mixed {
    priv a: Int,
    b: String,
    priv c: Bool,
    d: Int,
}

record Open {
    x: Int,
    y: Int,
}

fn main() {
    print(Counter { n: 1 })
    print(Mixed { a: 1, b: \"two\", c: true, d: 4 })
    print(Open { x: 1, y: 2 })
}
",
    );
    assert_eq!(
        out,
        "Counter { .. }\nMixed { b: \"two\", d: 4, .. }\nOpen { x: 1, y: 2 }\n"
    );
}

#[test]
fn nested_and_contained_records_hide_private_fields_at_every_level() {
    let out = ok_out(
        "record Inner {
    shown: Int,
    priv hidden: String,
}

record Outer {
    priv secret: Inner,
    inner: Inner,
}

record Box<T> {
    priv item: T,
    tag: Int,
}

fn main() {
    let i = Inner { shown: 1, hidden: \"h\" }
    print(Outer { secret: i, inner: Inner { shown: 2, hidden: \"k\" } })
    print([i, Inner { shown: 3, hidden: \"z\" }])
    print([\"k\": i])
    print(Some(i))
    let r: Result<Int, Inner> = Err(i)
    print(r)
    print(Box { item: i, tag: 5 }, Box { item: [1, 2], tag: 6 })
    print(Box { item: Box { item: 0, tag: 8 }, tag: 9 })
}
",
    );
    assert_eq!(
        out,
        "Outer { inner: Inner { shown: 2, .. }, .. }
[Inner { shown: 1, .. }, Inner { shown: 3, .. }]
[\"k\": Inner { shown: 1, .. }]
Option::Some(Inner { shown: 1, .. })
Result::Err(Inner { shown: 1, .. })
Box { tag: 5, .. } Box { tag: 6, .. }
Box { tag: 9, .. }
"
    );
}

#[test]
fn values_that_print_alike_can_still_differ_in_private_fields() {
    // Printing hides the private fields; equality still compares them.
    let out = ok_out(
        "record Counter {
    priv n: Int,
}

fn main() {
    let a = Counter { n: 1 }
    let b = Counter { n: 2 }
    print(a, b, a == b, a == Counter { n: 1 })
}
",
    );
    assert_eq!(out, "Counter { .. } Counter { .. } false true\n");
}
