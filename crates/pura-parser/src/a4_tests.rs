//! A4 grammar: imports, re-exports, visibility, module paths, and multi-file units (global spans, unique `NodeId`s).

use super::*;
use pura_ast::to_sexpr;

fn parse(src: &str) -> (Program, Vec<String>) {
    let (_, p) = parse_source("t.pr", src);
    (p.program, p.diagnostics.semantic_ids())
}

fn sexpr_ok(src: &str) -> String {
    let (program, diags) = parse(src);
    assert!(
        diags.is_empty(),
        "unexpected diagnostics for {src:?}: {diags:?}"
    );
    to_sexpr(&program)
}

fn codes(src: &str) -> Vec<String> {
    parse(src).1
}

#[test]
fn every_import_form_parses() {
    let src = "import geo.shapes\n\
               import geo.shapes as s\n\
               import .sibling\n\
               import ..up.mod as m\n\
               import @lib.stats\n\
               from geo.shapes import Point, area as a,\n\
               from .shapes import *\n\
               from @lib.stats import mean\n\
               pub from ...deep.x import Y as Z\n\
               fn main() {}\n";
    assert_eq!(
        sexpr_ok(src),
        "(program (import geo.shapes) (import geo.shapes as s) (import .sibling) (import ..up.mod as m) \
         (import @lib.stats) (from geo.shapes Point area:a) (from .shapes *) (from @lib.stats mean) \
         (pub-from ...deep.x Y:Z) (fn main (params) (block)))"
    );
}

#[test]
fn pub_marks_each_item_kind_and_private_is_the_default() {
    let src =
        "pub fn f() {}\nfn g() {}\npub const K = 1\npub record R { x: Int }\npub enum E { A }\n";
    let (program, diags) = parse(src);
    assert!(diags.is_empty(), "{diags:?}");
    let vis: Vec<Visibility> = program
        .items
        .iter()
        .map(|i| match i {
            Item::Func(f) => f.vis,
            Item::Const(c) => c.vis,
            Item::Record(r) => r.vis,
            Item::Enum(e) => e.vis,
        })
        .collect();
    assert_eq!(
        vis,
        vec![
            Visibility::Public,
            Visibility::Private,
            Visibility::Public,
            Visibility::Public,
            Visibility::Public
        ]
    );
}

#[test]
fn imports_after_a_declaration_are_s0016() {
    assert_eq!(codes("fn f() {}\nimport a.b\n"), vec!["syntax:S0016"]);
    assert_eq!(
        codes("const K = 1\npub from a import X\n"),
        vec!["syntax:S0016"]
    );
    // Imports before declarations are fine, however many.
    assert!(codes("import a\nimport b\nfn f() {}\n").is_empty());
}

#[test]
fn rejected_import_forms_are_s0017() {
    for (src, why) in [
        ("import @lib\n", "rooted path without a module"),
        ("import .\n", "relative path without a segment"),
        ("from .. import x\n", "relative path without a segment"),
        ("pub import a.b\n", "whole-module re-export"),
        ("pub from a import *\n", "wildcard re-export"),
        ("import \"a/b.pr\"\n", "string path"),
        ("import /etc/x\n", "OS path"),
        ("import * \n", "bare wildcard"),
        ("import @ lib.x\n", "space after @"),
        ("import @lib .x\n", "space before the root dot"),
        ("import . x\n", "space after a relative dot"),
        (". \n", "not an import"),
    ] {
        let c = codes(src);
        if src.starts_with('.') {
            assert!(c.contains(&"syntax:S0001".to_string()), "{why}: {c:?}");
        } else {
            assert!(
                c.contains(&"syntax:S0017".to_string()),
                "{why} {src:?}: {c:?}"
            );
        }
    }
}

#[test]
fn whitespace_around_a_path_dot_is_a_malformed_module_path() {
    // Every token of a module path is contiguous: whitespace on either side of a dot between segments is `S0017`
    // (never a silent join, and never a generic syntax error about a stray `.`).
    for src in [
        "import a . b\n",
        "import a .b\n",
        "import a. b\n",
        "import a.b .c\n",
        "from a . b import x\n",
        "pub from a .b import x\n",
    ] {
        let c = codes(src);
        assert!(c.contains(&"syntax:S0017".to_string()), "{src:?}: {c:?}");
        assert!(
            c.iter().all(|d| d == "syntax:S0017"),
            "only the path diagnostic: {src:?}: {c:?}"
        );
    }
    // Control: the contiguous spellings parse cleanly.
    for src in ["import a.b\n", "from a.b import x\n", "import a.b.c as d\n"] {
        assert!(codes(src).is_empty(), "{src:?}: {:?}", codes(src));
    }
}

#[test]
fn the_new_keywords_are_reserved_compatibility_exception() {
    // Compatibility: `import`, `from`, `as` and `pub` are keywords; they cannot name a binding or a function any more.
    for kw in ["import", "from", "as", "pub"] {
        let c = codes(&format!("fn main() {{ let {kw} = 1 }}\n"));
        assert!(
            c.iter().any(|d| d.starts_with("syntax:")),
            "`{kw}` as a binding must be a syntax error: {c:?}"
        );
        let c = codes(&format!("fn {kw}() {{}}\n"));
        assert!(
            c.iter().any(|d| d.starts_with("syntax:")),
            "`{kw}` as a function name: {c:?}"
        );
    }
    // Words that look related but are not reserved stay identifiers.
    for word in ["export", "module", "use", "package", "importer", "fromage"] {
        assert!(
            codes(&format!("fn main() {{ let {word} = 1 }}\n")).is_empty(),
            "{word}"
        );
    }
}

#[test]
fn at_outside_an_import_path_stays_a_lexical_error() {
    // Unchanged single-file behavior: the existing fixture shape `let x = @` is `lexical:L0001`.
    assert!(codes("fn main() { let x = @ }\n").contains(&"lexical:L0001".to_string()));
    // `@` after something other than `import`/`from` is also L0001, even at the top level.
    assert!(codes("@lib\n").contains(&"lexical:L0001".to_string()));
    assert!(codes("pub @x\n").contains(&"lexical:L0001".to_string()));
}

#[test]
fn units_carry_global_spans_and_disjoint_node_ids() {
    let mut set = pura_span::SourceSet::new();
    let (_, base_a) = set
        .add(SourceFile::new("a.pr", "import b\nfn f() {}\n"))
        .unwrap();
    let (_, base_b) = set
        .add(SourceFile::new("b.pr", "fn g() { let x = @ }\n"))
        .unwrap();
    let ua = parse_unit(set.file(pura_span::FileId(0)).unwrap(), base_a, 0, 100);
    let ub = parse_unit(
        set.file(pura_span::FileId(1)).unwrap(),
        base_b,
        ua.next_node_id,
        100,
    );
    assert!(!ua.parsed.diagnostics.has_errors());
    // The import of unit A is at its local offsets (base 0).
    let imp = &ua.parsed.program.imports[0];
    assert_eq!((imp.span.lo, imp.span.hi), (0, 8));
    // Unit B's lexical error is in B's global range, and maps back to file B at the right local offset.
    let d = &ub.parsed.diagnostics.items()[0];
    assert_eq!(d.code, "L0001");
    assert!(d.span.lo >= base_b);
    let (file, _, local) = set.locate(d.span.lo).unwrap();
    assert_eq!((file, local), (pura_span::FileId(1), 17));
    // NodeIds of B start after A's: no id is shared.
    let a_ids = ua.next_node_id;
    let b_fn = match &ub.parsed.program.items[0] {
        Item::Func(f) => f.name.id,
        _ => unreachable!(),
    };
    assert!(b_fn.0 >= a_ids);
    assert!(ub.next_node_id > a_ids);
    // A statement-termination decision uses file-local lines: B's `let` on line 1 needs no `;` before `}`.
    let ub2 = parse_unit(
        &SourceFile::new("c.pr", "fn h() {\n  let y = 1\n  let z = 2\n}\n"),
        base_b + 1000,
        0,
        100,
    );
    assert!(!ub2.parsed.diagnostics.has_errors());
}

#[test]
fn a_unit_at_base_zero_is_identical_to_the_single_file_parse() {
    let src = "record R { x: Int }\nfn main() {\n  let r = R { x: 1 }\n  print(r.x)\n}\n";
    let (sf, single) = parse_source("t.pr", src);
    let unit = parse_unit(&sf, 0, 0, 100);
    assert_eq!(to_sexpr(&single.program), to_sexpr(&unit.parsed.program));
    assert_eq!(
        single.diagnostics.semantic_ids(),
        unit.parsed.diagnostics.semantic_ids()
    );
}

#[test]
fn a_qualified_name_is_joined_only_after_a_module_alias() {
    // `m` is the alias of `import a.m`; `n` aliases `b`. `x.y` is ordinary field access.
    let src = "import a.m\nimport b as n\n\
               fn f(p: m.T, q: n.U<Int>) -> m.T {\n\
               let r = m.T { v: m.K }\n\
               let e = m.E::V(1)\n\
               let g = m.f::<Int>(2)\n\
               let h = x.y\n\
               match 1 {\n    m.K => print(1),\n    _ => print(2),\n}\n\
               return r\n}\n";
    let out = sexpr_ok(src);
    for joined in ["m.T", "n.U<Int>", "m.K", "m.E", "m.f"] {
        assert!(out.contains(joined), "{joined} not joined in {out}");
    }
    assert!(
        !out.contains("x.y"),
        "a non-alias base stays field access: {out}"
    );
    // A module's last segment is not an alias once the import renames it: `b.T` in type position stays the syntax
    // error it is without imports.
    assert!(codes("import b as n\nfn f(p: b.T) {}\n").contains(&"syntax:S0003".to_string()));
}

#[test]
fn without_imports_dotted_names_parse_exactly_as_before() {
    // No alias exists, so nothing is joined: type position keeps rejecting `.`, and values keep field access.
    assert!(codes("fn f(p: m.T) {}\n").contains(&"syntax:S0003".to_string()));
    let out = sexpr_ok("fn main() {\n    let h = x.y\n}\n");
    assert!(!out.contains("x.y"), "{out}");
}
