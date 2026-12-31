//! Multi-module semantic analysis: programs resolved by the module resolver from in-memory sources, then analyzed as
//! one program. Each test states the relation it checks. Negative cases assert the exact code, and a valid control
//! that differs only in the tested property passes.

use std::rc::Rc;

use pura_modules::{
    resolve, AliasRecord, EntryInput, MemoryEntry, MemoryPackage, ModuleGraph, PackageId,
    PackageRecord, ResolutionLimits, ResolvedProgramInput,
};
use pura_sema::{analyze_modules, AnalysisOptions, BindingLimits, SemanticModel, UnitInput};

struct Prog {
    entry: String,
    app: Vec<(String, String)>,
    libs: Vec<(String, Vec<(String, String)>)>,
    limits: BindingLimits,
}

struct Out {
    ids: Vec<String>,
    messages: Vec<String>,
    model: Option<SemanticModel>,
}

impl Out {
    fn has(&self, id: &str) -> bool {
        self.ids.iter().any(|i| i == id)
    }
    fn count(&self, id: &str) -> usize {
        self.ids.iter().filter(|i| *i == id).count()
    }
    fn errors(&self) -> Vec<&String> {
        self.ids.iter().filter(|i| !is_warning(i)).collect()
    }
    fn ok(&self) -> bool {
        self.model.is_some()
    }
}

fn is_warning(id: &str) -> bool {
    matches!(id, "semantic:E0041" | "semantic:E0051" | "semantic:E0019")
}

fn prog(entry: &str) -> Prog {
    Prog {
        entry: entry.to_string(),
        app: Vec::new(),
        libs: Vec::new(),
        limits: BindingLimits::DEFAULT,
    }
}

impl Prog {
    fn module(mut self, path: &str, src: &str) -> Self {
        self.app.push((path.to_string(), src.to_string()));
        self
    }
    fn lib(mut self, alias: &str, modules: &[(&str, &str)]) -> Self {
        self.libs.push((
            alias.to_string(),
            modules
                .iter()
                .map(|(p, s)| ((*p).to_string(), (*s).to_string()))
                .collect(),
        ));
        self
    }
    fn limits(mut self, limits: BindingLimits) -> Self {
        self.limits = limits;
        self
    }

    fn graph(&self) -> ModuleGraph {
        let mut app = MemoryPackage::new();
        for (p, s) in &self.app {
            app = app.with(p, s);
        }
        let mut packages = vec![PackageRecord {
            id: PackageId::Application,
            display_root: "src".to_string(),
            source: Box::new(Rc::new(app)),
        }];
        let mut aliases = Vec::new();
        for (alias, mods) in &self.libs {
            let id = PackageId::Library {
                name: alias.clone(),
                disambiguator: String::new(),
            };
            let mut pkg = MemoryPackage::new();
            for (p, s) in mods {
                pkg = pkg.with(p, s);
            }
            packages.push(PackageRecord {
                id: id.clone(),
                display_root: format!("libs/{alias}"),
                source: Box::new(Rc::new(pkg)),
            });
            aliases.push(AliasRecord {
                importer: PackageId::Application,
                alias: alias.clone(),
                target: id,
            });
        }
        let input = ResolvedProgramInput {
            entry: EntryInput {
                display: "src/main.pr".to_string(),
                dir: Vec::new(),
                stem: "main".to_string(),
                source: Box::new(MemoryEntry::new(&self.entry)),
            },
            packages,
            aliases,
        };
        resolve(input, ResolutionLimits::DEFAULT, 100)
    }

    fn run(&self) -> Out {
        let g = self.graph();
        let order = g.order.clone().unwrap_or_else(|| {
            panic!(
                "module resolution failed: {:?}",
                g.diagnostics.semantic_ids()
            )
        });
        let mut pos = vec![usize::MAX; g.units.len()];
        for (p, &u) in order.iter().enumerate() {
            pos[u] = p;
        }
        let units: Vec<UnitInput<'_>> = order
            .iter()
            .map(|&u| {
                let unit = &g.units[u];
                UnitInput {
                    canonical: unit.canonical.clone(),
                    is_entry: unit.canonical == "$entry",
                    program: &unit.program,
                    targets: unit
                        .targets
                        .iter()
                        .map(|t| {
                            let r = t.expect("every import resolved");
                            pos[g.index[g.module(r)]]
                        })
                        .collect(),
                }
            })
            .collect();
        let a = analyze_modules(&units, 100, AnalysisOptions::default(), self.limits);
        Out {
            ids: a.diagnostics.semantic_ids(),
            messages: a
                .diagnostics
                .items()
                .iter()
                .map(|d| format!("{}: {}", d.code, d.message))
                .collect(),
            model: a.model,
        }
    }
}

const SHAPES: &str = "pub record Point { x: Int, y: Int }\n\
pub fn area(w: Int, h: Int) -> Int {\n    return w * h\n}\n\
fn hidden() -> Int {\n    return 1\n}\n\
pub const UNIT_SIDE: Int = 1\n";

// ---- imports, qualification and identity -----------------------------------------------------------------------

#[test]
fn an_imported_function_is_one_declaration_whatever_path_names_it() {
    // a qualified call, a selective import, an aliased selective import and a relative import of
    // the same module all denote the one declaration.
    let o = prog(
        "import geo.shapes\nimport geo.util\nfrom geo.shapes import area, area as surface\n\
         fn main() {\n    print(shapes.area(2, 3) + area(1, 1) + surface(1, 2) + util.twice(1))\n}\n",
    )
    .module("geo.shapes", SHAPES)
    .module(
        "geo.util",
        "from .shapes import area\npub fn twice(n: Int) -> Int {\n    return area(n, 2)\n}\n",
    )
    .run();
    assert!(o.ok(), "{:?}", o.messages);
    let m = o.model.expect("model");
    let defs: Vec<&str> = m
        .functions()
        .iter()
        .map(|f| f.name.as_str())
        .filter(|n| n.ends_with("area"))
        .collect();
    assert_eq!(
        defs,
        ["$app:geo.shapes.area"],
        "one declaration, qualified by its module"
    );
}

#[test]
fn qualified_types_records_enums_and_turbofish_resolve_through_the_alias() {
    let o = prog(
        "import shapes\n\
         fn take(p: shapes.Point, s: shapes.Shape, b: shapes.Box<Int>) -> Int {\n    return p.x + b.v\n}\n\
         fn main() {\n\
             let p = shapes.Point { x: 1, y: 2 }\n\
             let s = shapes.Shape::Circle(3)\n\
             let b = shapes.Box::<Int> { v: 4 }\n\
             let o = shapes.Maybe::<Int>::Nothing\n\
             print(take(p, s, b))\n\
             print(shapes.id::<Int>(5))\n\
             print(shapes.UNIT)\n\
         }\n",
    )
    .module(
        "shapes",
        "pub record Point { x: Int, y: Int }\npub enum Shape { Circle(Int), Square }\n\
         pub record Box<T> { v: T }\npub enum Maybe<T> { Nothing, Just(T) }\n\
         pub fn id<T>(x: T) -> T {\n    return x\n}\npub const UNIT: Int = 1\n",
    )
    .run();
    assert!(o.ok(), "{:?}", o.messages);
}

#[test]
fn same_named_types_of_two_modules_are_distinct_nominal_types() {
    // the mismatch names both declarations by their module-qualified names.
    let src = "import a\nimport b\nfn main() {\n    let p: a.P = b.P { x: 1 }\n    print(p.x)\n}\n";
    let o = prog(src)
        .module("a", "pub record P { x: Int }\n")
        .module("b", "pub record P { x: Int }\n")
        .run();
    assert!(o.has("semantic:E0010"), "{:?}", o.messages);
    assert!(
        o.messages
            .iter()
            .any(|m| m.contains("$app:a.P") && m.contains("$app:b.P")),
        "{:?}",
        o.messages
    );
    // Control: the same module on both sides.
    let ok = prog("import a\nfn main() {\n    let p: a.P = a.P { x: 1 }\n    print(p.x)\n}\n")
        .module("a", "pub record P { x: Int }\n")
        .run();
    assert!(ok.ok(), "{:?}", ok.messages);
}

#[test]
fn equality_across_modules_needs_the_same_nominal_type() {
    let bad = prog("import a\nimport b\nfn main() {\n    print(a.P { x: 1 } == b.P { x: 1 })\n}\n")
        .module("a", "pub record P { x: Int }\n")
        .module("b", "pub record P { x: Int }\n")
        .run();
    assert!(!bad.ok() && bad.has("semantic:E0016"), "{:?}", bad.messages);
    let ok = prog("import a\nfn main() {\n    print(a.P { x: 1 } == a.P { x: 2 })\n}\n")
        .module("a", "pub record P { x: Int }\n")
        .run();
    assert!(ok.ok(), "{:?}", ok.messages);
}

#[test]
fn a_generic_record_has_one_instance_per_arguments_across_importers() {
    // two modules build `Box<Int>` and the entry accepts both as one type; a generic function is checked at
    // the importer's arguments.
    let o = prog(
        "import box\nimport u1\nimport u2\n\
         fn sum(a: box.Box<Int>, b: box.Box<Int>) -> Int {\n    return a.v + b.v\n}\n\
         fn main() {\n    print(sum(u1.make(), u2.make()))\n    print(box.unwrap::<Int>(u1.make()))\n}\n",
    )
    .module(
        "box",
        "pub record Box<T> { v: T }\npub fn unwrap<T>(b: Box<T>) -> T {\n    return b.v\n}\n",
    )
    .module("u1", "import box\npub fn make() -> box.Box<Int> {\n    return box.Box { v: 1 }\n}\n")
    .module("u2", "from box import Box\npub fn make() -> Box<Int> {\n    return Box { v: 2 }\n}\n")
    .run();
    assert!(o.ok(), "{:?}", o.messages);
    let m = o.model.expect("model");
    assert_eq!(m.instances().len(), 1, "one instance of Box<Int>");
}

#[test]
fn matching_an_imported_enum_is_exhaustive_over_its_variants() {
    // variants are matched by name against the scrutinee's enum, wherever it was declared.
    let full = "import s\nfn f(x: s.Shape) -> Int {\n    return match x {\n        Circle(r) => r,\n        Square => 0,\n    }\n}\nfn main() {\n    print(f(s.Shape::Square))\n}\n";
    let partial = "import s\nfn f(x: s.Shape) -> Int {\n    return match x {\n        Circle(r) => r,\n    }\n}\nfn main() {\n    print(f(s.Shape::Square))\n}\n";
    let lib = "pub enum Shape { Circle(Int), Square }\n";
    assert!(prog(full).module("s", lib).run().ok());
    let o = prog(partial).module("s", lib).run();
    assert!(o.has("semantic:E0028"), "{:?}", o.messages);
}

#[test]
fn imported_constants_work_in_expressions_and_patterns() {
    let o = prog(
        "import k\nfrom k import LIMIT\nfn main() {\n    let x = 3\n    match x {\n        k.LIMIT => print(1),\n        _ => print(LIMIT + k.LIMIT),\n    }\n}\n",
    )
    .module("k", "pub const LIMIT: Int = 3\n")
    .run();
    assert!(o.ok(), "{:?}", o.messages);
    // A qualified pattern naming a function is not a constant and never binds.
    let bad = prog("import k\nfn main() {\n    match 1 {\n        k.f => print(1),\n        _ => print(2),\n    }\n}\n")
        .module("k", "pub fn f() -> Int {\n    return 1\n}\n")
        .run();
    assert!(bad.has("semantic:E0030"), "{:?}", bad.messages);
}

#[test]
fn a_qualified_function_is_a_value_of_its_declared_type() {
    let o = prog("import m\nfn main() {\n    let f = m.inc\n    print(f(1))\n    let g: fn(Int) -> Int = m.inc\n    print(g(2))\n}\n")
        .module("m", "pub fn inc(x: Int) -> Int {\n    return x + 1\n}\n")
        .run();
    assert!(o.ok(), "{:?}", o.messages);
}

#[test]
fn errors_propagate_across_modules_with_the_identical_error_type() {
    let lib = "pub fn parse(s: String) -> Result<Int, Error> {\n    return Ok(1)\n}\n";
    let ok = prog("import p\nfn run() -> Result<Int, Error> {\n    let v = p.parse(\"1\")?\n    return Ok(v)\n}\nfn main() {\n    print(1)\n}\n")
        .module("p", lib)
        .run();
    assert!(ok.ok(), "{:?}", ok.messages);
    let bad = prog("import p\nfn run() -> Result<Int, String> {\n    let v = p.parse(\"1\")?\n    return Ok(v)\n}\nfn main() {\n    print(1)\n}\n")
        .module("p", lib)
        .run();
    assert!(bad.has("semantic:E0035"), "{:?}", bad.messages);
}

#[test]
fn a_diamond_has_one_set_of_declarations() {
    let o = prog("import b\nimport c\nfn main() {\n    print(b.f() + c.g())\n}\n")
        .module(
            "b",
            "import d\npub fn f() -> Int {\n    return d.base()\n}\n",
        )
        .module(
            "c",
            "import d\npub fn g() -> Int {\n    return d.base()\n}\n",
        )
        .module("d", "pub fn base() -> Int {\n    return 1\n}\n")
        .run();
    assert!(o.ok(), "{:?}", o.messages);
    let m = o.model.expect("model");
    assert_eq!(
        m.functions()
            .iter()
            .filter(|f| f.name == "$app:d.base")
            .count(),
        1
    );
}

#[test]
fn a_main_in_another_module_is_an_ordinary_function() {
    let o = prog("import m\nfn main() {\n    m.main()\n}\n")
        .module("m", "pub fn main() {\n    print(1)\n}\n")
        .run();
    assert!(o.ok(), "{:?}", o.messages);
    let missing = prog("import m\nfn helper() {}\n")
        .module("m", "pub fn main() {}\n")
        .run();
    assert!(missing.has("semantic:E0001"), "{:?}", missing.messages);
}

#[test]
fn library_packages_are_imported_through_their_root_alias() {
    let o = prog("import @ext.stats\nfn main() {\n    print(stats.mean(2, 4))\n}\n")
        .lib(
            "ext",
            &[(
                "stats",
                "pub fn mean(a: Int, b: Int) -> Int {\n    return (a + b) / 2\n}\n",
            )],
        )
        .run();
    assert!(o.ok(), "{:?}", o.messages);
}

// ---- visibility and re-exports -----------------------------------------------------------------------------------

#[test]
fn private_declarations_are_unreachable_through_every_path() {
    // E0043 through a selective import, a qualification and a re-export; E0044 for a name that does not exist.
    let lib = SHAPES;
    let sel = prog("from s import hidden\nfn main() {}\n")
        .module("s", lib)
        .run();
    assert!(sel.has("semantic:E0043"), "{:?}", sel.messages);
    let qual = prog("import s\nfn main() {\n    print(s.hidden())\n}\n")
        .module("s", lib)
        .run();
    assert!(qual.has("semantic:E0043"), "{:?}", qual.messages);
    let re = prog("import r\nfn main() {}\n")
        .module("r", "pub from s import hidden\n")
        .module("s", lib)
        .run();
    assert!(re.has("semantic:E0043"), "{:?}", re.messages);
    let unknown = prog("import s\nfn main() {\n    print(s.nothing())\n}\n")
        .module("s", lib)
        .run();
    assert!(unknown.has("semantic:E0044"), "{:?}", unknown.messages);
    let unknown_sel = prog("from s import nothing\nfn main() {}\n")
        .module("s", lib)
        .run();
    assert!(
        unknown_sel.has("semantic:E0044"),
        "{:?}",
        unknown_sel.messages
    );
    // Control: the public items.
    let ok = prog(
        "import s\nfrom s import area\nfn main() {\n    print(s.area(1, 2) + area(3, 4))\n}\n",
    )
    .module("s", lib)
    .run();
    assert!(ok.ok(), "{:?}", ok.messages);
}

#[test]
fn a_re_export_binds_the_original_declaration() {
    // `pub from a import f` in b; the entry reaches the same function through b, a and a wildcard of both.
    let o = prog("import a\nimport b\nfrom a import *\nfrom b import *\nfn main() {\n    print(a.f() + b.f() + f())\n}\n")
        .module("a", "pub fn f() -> Int {\n    return 1\n}\n")
        .module("b", "pub from a import f\n")
        .run();
    assert!(o.ok(), "{:?}", o.messages);
    let m = o.model.expect("model");
    assert_eq!(
        m.functions()
            .iter()
            .filter(|f| f.name.ends_with(".f"))
            .count(),
        1
    );
}

#[test]
fn a_public_signature_may_not_expose_a_private_type() {
    // every position of a resolved signature, nested arguments and function types included.
    let cases = [
        "record S { x: Int }\npub fn f() -> S {\n    return S { x: 1 }\n}\n",
        "record S { x: Int }\npub fn f(s: S) -> Int {\n    return s.x\n}\n",
        "record S { x: Int }\npub record Box<T> { v: T }\npub fn f(b: Box<S>) -> Int {\n    return 1\n}\n",
        "record S { x: Int }\npub fn f(g: fn(S) -> Int) -> Int {\n    return 1\n}\n",
        "record S { x: Int }\npub record R { s: S }\n",
        "enum S { A }\npub enum E { V(S) }\n",
        "record S { x: Int }\npub record Pair<A, B> { a: A, b: B }\npub fn f<T>(p: Pair<T, S>) -> Int {\n    return 1\n}\n",
        "record Hidden<T> { v: T }\npub record R { h: Hidden<Int> }\n",
    ];
    for lib in cases {
        // The entry imports `m`, so the module is discovered and analyzed.
        let o2 = prog("import m\nfn main() {}\n").module("m", lib).run();
        assert_eq!(o2.count("semantic:E0045"), 1, "{lib}\n{:?}", o2.messages);
        // Control: the same declarations, all public.
        let public = lib
            .replace("record S", "pub record S")
            .replace("enum S", "pub enum S")
            .replace("record Hidden", "pub record Hidden")
            .replace("pub pub", "pub");
        let ok = prog("import m\nfn main() {}\n").module("m", &public).run();
        assert!(ok.ok(), "{public}\n{:?}", ok.messages);
    }
    // An importer instantiating a public generic with its own private type is fine.
    let o = prog("import m\nrecord Mine { x: Int }\nfn main() {\n    let b = m.Box { v: Mine { x: 1 } }\n    print(b.v.x)\n}\n")
        .module("m", "pub record Box<T> { v: T }\n")
        .run();
    assert!(o.ok(), "{:?}", o.messages);
}

// ---- strong names, aliases and wildcards --------------------------------------------------------------------------

#[test]
fn strong_name_collisions_are_reported_at_the_later_site() {
    let lib = "pub fn f() -> Int {\n    return 1\n}\npub fn g() -> Int {\n    return 2\n}\n";
    let decl_import = prog("from a import f\nfn f() -> Int {\n    return 3\n}\nfn main() {}\n")
        .module("a", lib)
        .run();
    assert_eq!(
        decl_import.count("semantic:E0046"),
        1,
        "{:?}",
        decl_import.messages
    );
    let import_import = prog("from a import f\nfrom a import g as f\nfn main() {}\n")
        .module("a", lib)
        .run();
    assert_eq!(
        import_import.count("semantic:E0046"),
        1,
        "{:?}",
        import_import.messages
    );
    let twice_whole = prog("import a\nimport a as b\nfn main() {}\n")
        .module("a", lib)
        .run();
    assert_eq!(
        twice_whole.count("semantic:E0046"),
        1,
        "{:?}",
        twice_whole.messages
    );
    let twice_wild = prog("from a import *\nfrom a import *\nfn main() {}\n")
        .module("a", lib)
        .run();
    assert_eq!(
        twice_wild.count("semantic:E0046"),
        1,
        "{:?}",
        twice_wild.messages
    );
    // Allowed: a whole import, selective imports and one wildcard of the same module; the same item twice under two
    // names.
    let ok = prog("import a\nfrom a import f, f as h\nfrom a import *\nfn main() {\n    print(a.f() + f() + h() + g())\n}\n")
        .module("a", lib)
        .run();
    assert!(ok.ok(), "{:?}", ok.messages);
}

#[test]
fn a_module_alias_cannot_be_shadowed() {
    // a declaration, parameter, local, pattern binding or closure name named like an alias is E0048; a
    // record field named like an alias stays a field.
    let lib = "pub fn f() -> Int {\n    return 1\n}\n";
    for src in [
        "import m\nfn m() {}\nfn main() {}\n",
        "import m\nfn g(m: Int) -> Int {\n    return m\n}\nfn main() {}\n",
        "import m\nfn main() {\n    let m = 1\n}\n",
        "import m\nfn main() {\n    match 1 {\n        m => print(1),\n    }\n}\n",
        "import m\nfn main() {\n    let c = fn m() -> Int { return 1 }\n}\n",
    ] {
        let o = prog(src).module("m", lib).run();
        assert!(o.has("semantic:E0048"), "{src}\n{:?}", o.messages);
    }
    let field = prog("import m\nrecord R { m: Int }\nfn main() {\n    let r = R { m: 1 }\n    print(r.m + m.f())\n}\n")
        .module("m", lib)
        .run();
    assert!(field.ok(), "{:?}", field.messages);
}

#[test]
fn wildcard_names_are_weaker_than_strong_names() {
    // strong over weak with one E0051 per name; the result does not depend on import order.
    let a = "pub fn f() -> Int {\n    return 1\n}\n";
    for entry in [
        "from a import *\nfn f() -> Int {\n    return 2\n}\nfn main() {\n    print(f())\n}\n",
        "from a import *\nfrom b import f\nfn main() {\n    print(f())\n}\n",
    ] {
        let o = prog(entry)
            .module("a", a)
            .module("b", "pub fn f() -> Int {\n    return 3\n}\n")
            .run();
        assert!(o.ok(), "{:?}", o.messages);
        assert_eq!(o.count("semantic:E0051"), 1, "{:?}", o.messages);
    }
    // A weak name equal to a module alias is hidden by the alias (also E0051).
    let alias = prog("import b\nfrom a import *\nfn main() {\n    print(b.g())\n}\n")
        .module("a", "pub fn b() -> Int {\n    return 1\n}\n")
        .module("b", "pub fn g() -> Int {\n    return 1\n}\n")
        .run();
    assert!(
        alias.ok() && alias.count("semantic:E0051") == 1,
        "{:?}",
        alias.messages
    );
}

#[test]
fn distinct_wildcard_declarations_are_ambiguous_only_at_use() {
    let a = "pub fn f() -> Int {\n    return 1\n}\n";
    let b = "pub fn f() -> Int {\n    return 2\n}\npub fn g() -> Int {\n    return 3\n}\n";
    let unused = prog("from a import *\nfrom b import *\nfn main() {\n    print(g())\n}\n")
        .module("a", a)
        .module("b", b)
        .run();
    assert!(unused.ok(), "{:?}", unused.messages);
    let used = prog("from a import *\nfrom b import *\nfn main() {\n    print(f())\n}\n")
        .module("a", a)
        .module("b", b)
        .run();
    assert_eq!(used.count("semantic:E0047"), 1, "{:?}", used.messages);
    assert!(
        used.messages
            .iter()
            .any(|m| m.contains("$app:a") && m.contains("$app:b")),
        "{:?}",
        used.messages
    );
    // Types are ambiguous the same way.
    let ty = prog("from a import *\nfrom b import *\nfn main() {\n    let p = P { x: 1 }\n}\n")
        .module("a", "pub record P { x: Int }\n")
        .module("b", "pub record P { x: Int }\n")
        .run();
    assert!(ty.has("semantic:E0047"), "{:?}", ty.messages);
    // Private names never enter a wildcard set.
    let private = prog("from s import *\nfn main() {\n    print(hidden())\n}\n")
        .module("s", SHAPES)
        .run();
    assert!(
        private.has("semantic:E0007") && !private.has("semantic:E0047"),
        "{:?}",
        private.messages
    );
}

#[test]
fn a_wildcard_name_is_ambiguous_with_the_prelude() {
    let lib = "pub fn Some(x: Int) -> Int {\n    return x\n}\n";
    let o = prog("from a import *\nfn main() {\n    print(Some(1))\n}\n")
        .module("a", lib)
        .run();
    assert!(o.has("semantic:E0047"), "{:?}", o.messages);
    assert!(
        o.messages.iter().any(|m| m.contains("prelude")),
        "{:?}",
        o.messages
    );
    // An explicit import is strong: it shadows the prelude shorthand in this module (E0041) and resolves.
    let strong = prog("from a import Some\nfn main() {\n    print(Some(1))\n}\n")
        .module("a", lib)
        .run();
    assert!(
        strong.ok() && strong.has("semantic:E0041"),
        "{:?}",
        strong.messages
    );
}

#[test]
fn a_dependency_adding_an_export_affects_only_users_of_that_name() {
    let before = "pub fn g() -> Int {\n    return 1\n}\n";
    let after = "pub fn g() -> Int {\n    return 1\n}\npub fn f() -> Int {\n    return 9\n}\n";
    let user_of_f = "from a import *\nfrom b import *\nfn main() {\n    print(f())\n}\n";
    let local_f =
        "from b import *\nfn f() -> Int {\n    return 2\n}\nfn main() {\n    print(f() + g())\n}\n";
    let b = "pub fn f() -> Int {\n    return 2\n}\n";
    assert!(prog(user_of_f)
        .module("a", before)
        .module("b", b)
        .run()
        .ok());
    let grown = prog(user_of_f).module("a", after).module("b", b).run();
    assert!(grown.has("semantic:E0047"), "{:?}", grown.messages);
    // A local declaration hides the new export: still accepted, with a warning.
    let hidden = prog(local_f).module("b", after).run();
    assert!(
        hidden.ok() && hidden.has("semantic:E0051"),
        "{:?}",
        hidden.messages
    );
}

#[test]
fn ambiguity_lists_at_most_eight_candidates_and_charges_every_one() {
    let mut entry = String::new();
    let mut p = prog("");
    for i in 0..10 {
        entry.push_str(&format!("from m{i} import *\n"));
        p = p.module(&format!("m{i}"), "pub fn x() -> Int {\n    return 1\n}\n");
    }
    entry.push_str("fn main() {\n    print(x())\n}\n");
    p.entry = entry;
    let o = p.run();
    let msg = o
        .messages
        .iter()
        .find(|m| m.starts_with("E0047"))
        .expect("ambiguity reported");
    assert_eq!(msg.matches(" from `$app:m").count(), 8, "{msg}");
    assert!(msg.contains("… and 2 more"), "{msg}");
}

// ---- budgets -----------------------------------------------------------------------------------------------------

fn wildcard_program(n: usize) -> Prog {
    // One wildcard over a module with `n` public functions.
    let mut lib = String::new();
    for i in 0..n {
        lib.push_str(&format!("pub fn f{i}() -> Int {{\n    return {i}\n}}\n"));
    }
    prog("from a import *\nfn main() {\n    print(f0())\n}\n").module("a", &lib)
}

#[test]
fn binding_work_is_charged_before_binding_at_the_exact_limit() {
    // Work for this program, from the charging rules: the entry's wildcard charges module `a`'s export table plus one
    // (21) and examines its 20 weak names (20). Own declarations are not charged. Total 41.
    let needed = 41;
    let at = wildcard_program(20)
        .limits(BindingLimits {
            max_binding_work: needed,
            max_binding_bytes: BindingLimits::CEILING.max_binding_bytes,
            max_declaration_name_bytes: BindingLimits::CEILING.max_declaration_name_bytes,
            max_lookup_work: 1,
        })
        .run();
    assert!(at.ok(), "{:?}", at.messages);
    let below = wildcard_program(20)
        .limits(BindingLimits {
            max_binding_work: needed - 1,
            max_binding_bytes: BindingLimits::CEILING.max_binding_bytes,
            max_declaration_name_bytes: BindingLimits::CEILING.max_declaration_name_bytes,
            max_lookup_work: 1,
        })
        .run();
    assert!(below.has("module:M0008"), "{:?}", below.messages);
    assert_eq!(at.model.expect("model").binding_work_used(), needed);
}

#[test]
fn ambiguous_lookups_are_charged_per_candidate_at_the_exact_limit() {
    let make = |limit: u64| {
        prog("from a import *\nfrom b import *\nfn main() {\n    print(f())\n    print(f())\n}\n")
            .module("a", "pub fn f() -> Int {\n    return 1\n}\n")
            .module("b", "pub fn f() -> Int {\n    return 2\n}\n")
            .limits(BindingLimits {
                max_binding_work: 1_000,
                max_binding_bytes: BindingLimits::CEILING.max_binding_bytes,
                max_declaration_name_bytes: BindingLimits::CEILING.max_declaration_name_bytes,
                max_lookup_work: limit,
            })
            .run()
    };
    // Two uses, two candidates each: four units.
    let at = make(4);
    assert_eq!(at.count("semantic:E0047"), 2, "{:?}", at.messages);
    assert!(!at.has("module:M0008"), "{:?}", at.messages);
    let below = make(3);
    assert!(below.has("module:M0008"), "{:?}", below.messages);
}

// ---- prelude per module ------------------------------------------------------------------------------------------

#[test]
fn a_module_shadowing_a_prelude_type_rejects_intrinsic_values_of_it() {
    // a module that declares its own `Option` cannot hold a value of the intrinsic `Option`, whatever
    // its source: an imported function, an imported generic instantiation, a closure parameter or a nested type
    // argument.
    let lib = "pub fn get() -> Option<Int> {\n    return Some(1)\n}\npub record Box<T> { v: T }\n\
               pub fn boxed() -> Box<Option<Int>> {\n    let n: Option<Int> = None\n    return Box { v: n }\n}\n\
               pub fn apply(f: fn(Option<Int>) -> Int) -> Int {\n    return f(None)\n}\n";
    for use_site in [
        "    let x = p.get()\n",
        "    let b = p.boxed()\n",
        "    print(p.get() == p.get())\n",
    ] {
        let src = format!("import p\nrecord Option {{ v: Int }}\nfn main() {{\n{use_site}}}\n");
        let o = prog(&src).module("p", lib).run();
        assert_eq!(o.count("semantic:E0050"), 1, "{use_site}\n{:?}", o.messages);
    }
    // Control: the same module may use the dependency's other items and its own `Option`.
    let ok = prog("import p\nrecord Option { v: Int }\nfn main() {\n    let o = Option { v: 1 }\n    print(o.v)\n    let b = p.Box { v: 2 }\n    print(b.v)\n}\n")
        .module("p", lib)
        .run();
    assert!(ok.ok(), "{:?}", ok.messages);
    // The dependency itself, which does not shadow, keeps using the intrinsic `Option`.
    let dep = prog("import p\nfn main() {\n    match p.get() {\n        Some(v) => print(v),\n        None => print(0),\n    }\n}\n")
        .module("p", lib)
        .run();
    assert!(dep.ok(), "{:?}", dep.messages);
}

#[test]
fn shadowing_is_local_to_its_module_and_there_is_one_intrinsic_identity() {
    // Module `a` shadows `Option`; modules `b` and the entry use the intrinsic one, which is registered once.
    let o = prog("import a\nimport b\nfn main() {\n    let x: Option<Int> = b.get()\n    print(a.mine().v)\n}\n")
        .module("a", "pub record Option { v: Int }\npub fn mine() -> Option {\n    return Option { v: 1 }\n}\n")
        .module("b", "pub fn get() -> Option<Int> {\n    return Some(1)\n}\n")
        .run();
    assert!(o.ok(), "{:?}", o.messages);
    let m = o.model.expect("model");
    assert_eq!(
        m.generic_enums()
            .iter()
            .filter(|e| e.name == "Option")
            .count(),
        1,
        "one intrinsic Option"
    );
}

#[test]
fn a_shadowed_error_type_hides_the_natives_that_use_it_in_that_module_only() {
    let o = prog("import a\nfn main() {\n    print(a.f())\n}\n")
        .module(
            "a",
            "pub record Error { code: Int }\npub fn f() -> Int {\n    return 1\n}\n",
        )
        .run();
    assert!(o.ok(), "{:?}", o.messages);
}

// ---- determinism -------------------------------------------------------------------------------------------------

#[test]
fn diagnostics_do_not_depend_on_import_order() {
    let a = "pub fn f() -> Int {\n    return 1\n}\npub record P { x: Int }\n";
    let b = "pub fn f() -> Int {\n    return 2\n}\npub record P { x: Int }\n";
    let one = prog("from a import *\nfrom b import *\nfn main() {\n    print(f())\n    let p = P { x: 1 }\n}\n")
        .module("a", a)
        .module("b", b)
        .run();
    let two = prog("from b import *\nfrom a import *\nfn main() {\n    print(f())\n    let p = P { x: 1 }\n}\n")
        .module("b", b)
        .module("a", a)
        .run();
    assert_eq!(one.ids, two.ids);
    assert_eq!(one.messages, two.messages);
    assert_eq!(one.errors().len(), 2);
}

#[test]
fn every_source_of_an_intrinsic_value_is_rejected_in_a_shadowing_module() {
    // a pattern binding of an imported payload, a field of an imported record, a generic instantiation and the
    // `?` operand each produce the intrinsic type; each is the first E0050 site of its program.
    let lib = "pub enum Wrap { W(Option<Int>) }\npub record Holder { o: Option<Int> }\n\
               pub fn wrapped() -> Wrap {\n    let n: Option<Int> = None\n    return Wrap::W(n)\n}\n\
               pub fn holder() -> Holder {\n    let n: Option<Int> = None\n    return Holder { o: n }\n}\n\
               pub fn id<T>(x: T) -> T {\n    return x\n}\n\
               pub fn some_of<T>(x: T) -> Option<T> {\n    return Some(x)\n}\n\
               pub fn res() -> Result<Int, String> {\n    return Ok(1)\n}\n";
    for (shadow, body) in [
        (
            "record Option { v: Int }",
            "    match p.wrapped() {\n        W(o) => print(1),\n    }\n",
        ),
        (
            "record Option { v: Int }",
            "    print(p.holder().o == p.holder().o)\n",
        ),
        ("record Option { v: Int }", "    let s = p.some_of(1)\n"),
        // Control: a generic instantiation that does not produce the intrinsic type.
        (
            "record Option { v: Int }",
            "    let w = p.id::<Wrap>(p.wrapped())\n",
        ),
        ("record Result { v: Int }", "    let r = p.res()\n"),
    ] {
        let src = format!("import p\nfrom p import Wrap\n{shadow}\nfn main() {{\n{body}}}\n");
        let o = prog(&src).module("p", lib).run();
        let expect = usize::from(!body.contains("id::<Wrap>"));
        assert_eq!(
            o.count("semantic:E0050"),
            expect,
            "{body}\n{:?}",
            o.messages
        );
    }
    // `?` in a module shadowing `Result`: the operand's type is the intrinsic `Result`.
    let q = prog("import p\nrecord Result { v: Int }\nfn f() -> Int {\n    let x = p.res()?\n    return x\n}\nfn main() {}\n")
        .module("p", lib)
        .run();
    assert!(q.has("semantic:E0050"), "{:?}", q.messages);
}

#[test]
fn one_module_through_absolute_and_relative_spellings_is_one_module() {
    // a second whole import of the same module, spelled relatively, is E0046; selective imports under both
    // spellings give the same type.
    let twice = prog("import geo.util\nfn main() {}\n")
        .module("geo.shapes", SHAPES)
        .module("geo.util", "import geo.shapes\nimport .shapes as s2\n")
        .run();
    assert_eq!(twice.count("semantic:E0046"), 1, "{:?}", twice.messages);
    let same = prog("import geo.util\nfn main() {\n    print(geo_ok())\n}\nfn geo_ok() -> Int {\n    return util.f()\n}\n")
        .module("geo.shapes", SHAPES)
        .module(
            "geo.util",
            "from geo.shapes import Point\nfrom .shapes import Point as P2\n\
             pub fn f() -> Int {\n    let p: Point = P2 { x: 1, y: 2 }\n    return p.x\n}\n",
        )
        .run();
    assert!(same.ok(), "{:?}", same.messages);
}

#[test]
fn analysis_is_deterministic() {
    let make = || {
        prog(
            "import a\nimport b\nfrom a import *\nfn main() {\n    print(a.f() + b.g() + f())\n}\n",
        )
        .module(
            "a",
            "pub fn f() -> Int {\n    return 1\n}\npub record P { x: Int }\n",
        )
        .module("b", "import a\npub fn g() -> Int {\n    return a.f()\n}\n")
        .run()
    };
    let (x, y) = (make(), make());
    let names = |o: &Out| {
        o.model
            .as_ref()
            .expect("model")
            .functions()
            .iter()
            .map(|f| f.name.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(names(&x), names(&y));
    assert_eq!(names(&x), ["$app:a.f", "$app:b.g", "main"]);
}

#[test]
fn a_program_without_imports_charges_no_binding_work() {
    let mut src = String::new();
    for i in 0..50 {
        src.push_str(&format!("fn f{i}() {{}}\n"));
    }
    src.push_str("fn main() {}\n");
    let o = prog(&src)
        .limits(BindingLimits {
            max_binding_work: 1,
            max_binding_bytes: BindingLimits::CEILING.max_binding_bytes,
            max_declaration_name_bytes: BindingLimits::CEILING.max_declaration_name_bytes,
            max_lookup_work: 1,
        })
        .run();
    assert!(o.ok(), "{:?}", o.messages);
    assert_eq!(o.model.expect("model").binding_work_used(), 0);
}

// ---- name-binding bytes (long names reaching many importers) ------------------------------------------------------

fn limits_bytes(bytes: u64) -> BindingLimits {
    BindingLimits {
        max_binding_bytes: bytes,
        ..BindingLimits::DEFAULT
    }
}

#[test]
fn binding_bytes_are_charged_before_binding_at_the_exact_limit() {
    // From the charging rules: the wildcard compares each exported name into the entry's candidate table (50 bytes for
    // f0..f19), each weak name is resolved once (50), and each is hashed into the entry's function view (50). Own
    // declarations are not charged. Total 150.
    let needed = 150;
    let at = wildcard_program(20).limits(limits_bytes(needed)).run();
    assert!(at.ok(), "{:?}", at.messages);
    assert_eq!(at.model.expect("model").binding_bytes_used(), needed);
    let below = wildcard_program(20).limits(limits_bytes(needed - 1)).run();
    assert!(below.has("module:M0008"), "{:?}", below.messages);
    assert!(
        below
            .messages
            .iter()
            .any(|m| m.contains("name-binding bytes")),
        "{:?}",
        below.messages
    );
    // A program without imports charges nothing.
    let single = prog("fn main() {\n    print(1)\n}\n")
        .limits(limits_bytes(1))
        .run();
    assert!(single.ok(), "{:?}", single.messages);
    assert_eq!(single.model.expect("model").binding_bytes_used(), 0);
}

fn aliased_long_name(importers: usize, len: usize) -> Prog {
    // Module `p` exports one function with a `len`-byte name; `importers` modules each alias `p` under their own name
    // and call it qualified; the entry imports them all.
    let long = "a".repeat(len);
    let mut entry = String::new();
    for k in 0..importers {
        entry.push_str(&format!("import k{k}\n"));
    }
    entry.push_str("fn main() {\n    print(1)\n}\n");
    let mut p = prog(&entry).module(
        "p",
        &format!("pub fn {long}() -> Int {{\n    return 1\n}}\n"),
    );
    for k in 0..importers {
        p = p.module(
            &format!("k{k}"),
            &format!("import p as q{k}\npub fn g{k}() -> Int {{\n    return q{k}.{long}()\n}}\n"),
        );
    }
    p
}

#[test]
fn qualified_access_cost_does_not_grow_with_the_number_of_aliasing_modules() {
    // Module `p`'s export table is built once per binding phase (its one name charged three times), whatever the number
    // of modules that alias it: no qualified name is materialized per importer. (Before the shared tables, every alias
    // materialized `q{k}.<name>`, a fresh copy of the 1000-byte name per importer.)
    for importers in [1, 8, 40] {
        let out = aliased_long_name(importers, 1000).run();
        assert!(out.ok(), "{importers}: {:?}", out.messages);
        let m = out.model.expect("model");
        // p's table: 3 × 1000, once. The entry also aliases each `k{k}`, whose own table holds `g{k}` (3 × its length).
        let own_tables: u64 = (0..importers)
            .map(|k| 3 * format!("g{k}").len() as u64)
            .sum();
        assert_eq!(
            m.binding_bytes_used(),
            3 * 1000 + own_tables,
            "{importers} importers"
        );
    }
}

#[test]
fn a_long_name_copied_into_a_wildcard_warning_is_presented_within_the_budget() {
    // E0051 at the wildcard names a declaration of another module; its 10,000-byte name is not written at the wildcard,
    // so it is shortened like every name copied into a diagnostic.
    let long = "b".repeat(10_000);
    let out = prog(&format!(
        "from a import *\nfn {long}() -> Int {{\n    return 1\n}}\nfn main() {{\n    print({long}())\n}}\n"
    ))
    .module("a", &format!("pub fn {long}() -> Int {{\n    return 2\n}}\n"))
    .run();
    let msg = out
        .messages
        .iter()
        .find(|m| m.contains("E0051"))
        .expect("E0051 reported");
    assert!(msg.len() < 5_000, "{} bytes", msg.len());
    assert!(msg.contains('…'), "shortened");
}

#[test]
fn an_ambiguity_lists_long_names_within_the_budget() {
    let long = "c".repeat(10_000);
    let out = prog(&format!(
        "from a import *\nfrom b import *\nfn main() {{\n    print({long}())\n}}\n"
    ))
    .module(
        "a",
        &format!("pub fn {long}() -> Int {{\n    return 1\n}}\n"),
    )
    .module(
        "b",
        &format!("pub fn {long}() -> Int {{\n    return 2\n}}\n"),
    )
    .run();
    let msg = out
        .messages
        .iter()
        .find(|m| m.contains("E0047"))
        .expect("E0047 reported");
    // The name as written at the use once, plus two shortened copies (≤ 4,096 bytes each).
    assert!(msg.len() < 10_000 + 2 * 4_096 + 400, "{} bytes", msg.len());
}

// ---- a weak `Option`/`Result` and the prelude shorthands ---------------------------------------------------------

#[test]
fn a_wildcard_imported_option_keeps_the_prelude_constructor_shorthands() {
    // `Option` (the type name) is ambiguous in the entry: a wildcard brings a record of that name. The value names
    // `Some`/`None`/`Ok`/`Err` have one candidate each (the prelude) and stay available; values of the intrinsic type
    // made here, or returned from another module, are matched as usual.
    let out = prog(
        "from a import *\nimport b\nfn main() {\n    let o = Some(1)\n    match o {\n        Some(x) => print(x),\n        None => print(0),\n    }\n    match b.none() {\n        Some(x) => print(x),\n        None => print(0),\n    }\n    match g() {\n        Ok(v) => print(v),\n        Err(e) => print(e),\n    }\n}\n",
    )
    .module(
        "a",
        "pub record Option { v: Int }\npub fn g() -> Result<Int, Error> {\n    return Ok(4)\n}\n",
    )
    .module("b", "pub fn none() -> Option<Int> {\n    return None\n}\n")
    .run();
    assert!(out.errors().is_empty(), "{:?}", out.messages);
}

#[test]
fn the_ambiguous_type_name_itself_is_still_reported_where_it_is_written() {
    // Writing `Option` in this module names the type: two candidates, E0047, even inside a shorthand's argument.
    for body in [
        "fn h(x: Option<Int>) {}\nfn main() {}\n",
        "fn main() {\n    let f = Some(fn(x: Option<Int>) -> Int {\n        return 1\n    })\n}\n",
    ] {
        let out = prog(&format!("from a import *\n{body}"))
            .module("a", "pub record Option { v: Int }\n")
            .run();
        assert!(out.has("semantic:E0047"), "{body}: {:?}", out.messages);
    }
}

#[test]
fn a_strong_option_still_removes_the_shorthands_in_its_module() {
    // A declaration named `Option` shadows the intrinsic type in its module: the shorthands are not available there.
    let out = prog("record Option { v: Int }\nfn main() {\n    let o = Some(1)\n}\n").run();
    assert!(!out.errors().is_empty(), "{:?}", out.messages);
}

// ---- declaration-name bytes (canonical module name × declarations) -----------------------------------------------

fn limits_decl_names(bytes: u64) -> BindingLimits {
    BindingLimits {
        max_declaration_name_bytes: bytes,
        ..BindingLimits::DEFAULT
    }
}

fn one_of_each_kind() -> Prog {
    // Module `a` (canonical `$app:a`, so every program-wide name is `$app:a.` + 1 byte = 8 bytes): a function (×2), a
    // generic function (×4), a record (×3), an enum (×3) and a constant (×0): 16 + 32 + 24 + 24 = 96 bytes.
    prog("import a\nfn main() {\n    a.f()\n}\n").module(
        "a",
        "pub fn f() {}\npub fn g<T>(x: T) -> T {\n    return x\n}\npub record R { v: Int }\npub enum E { A, B }\npub const C = 1\n",
    )
}

#[test]
fn declaration_names_are_charged_per_copy_before_registration_at_the_exact_limit() {
    let at = one_of_each_kind().limits(limits_decl_names(96)).run();
    assert!(at.ok(), "{:?}", at.messages);
    assert_eq!(at.model.expect("model").declaration_name_bytes_used(), 96);
    let below = one_of_each_kind().limits(limits_decl_names(95)).run();
    assert!(below.has("module:M0008"), "{:?}", below.messages);
    assert!(
        below
            .messages
            .iter()
            .any(|m| m.contains("declaration-name bytes")),
        "{:?}",
        below.messages
    );
    // Nothing is analyzed after the preflight fails: the only error is the limit.
    assert_eq!(below.errors().len(), 1, "{:?}", below.messages);
}

fn type_with_members() -> Prog {
    // `$app:a.R` (8 bytes) ×3 = 24; the method `$app:a.R::m` (11 bytes) ×2 = 22; the generic associated function
    // `$app:a.R::g` (11 bytes) ×4 = 44: 90 bytes.
    prog("import a\nfn main() {\n    a.f()\n}\n").module(
        "a",
        "pub record R {\n    v: Int,\n    pub fn m(self) {\n    }\n    pub fn g<T>(x: T) -> T {\n        return x\n    }\n}\npub fn f() {}\n",
    )
}

#[test]
fn member_function_names_are_charged_with_the_declarations_at_the_exact_limit() {
    // `$app:a.f` (8 bytes) ×2 = 16 more: 106 bytes in all.
    let at = type_with_members().limits(limits_decl_names(106)).run();
    assert!(at.ok(), "{:?}", at.messages);
    assert_eq!(at.model.expect("model").declaration_name_bytes_used(), 106);
    let below = type_with_members().limits(limits_decl_names(105)).run();
    assert!(below.has("module:M0008"), "{:?}", below.messages);
    assert_eq!(below.errors().len(), 1, "{:?}", below.messages);
}

#[test]
fn the_charge_grows_with_the_canonical_name_and_the_entry_is_not_charged() {
    // The same declarations one directory deeper cost their longer canonical name; declarations of the entry module
    // keep bare names and cost nothing.
    let deep = prog("import aa.bb\nfn main() {\n    bb.f()\n}\n")
        .module("aa.bb", "pub fn f() {}\n")
        .run();
    // `$app:aa.bb.f` is 12 bytes, ×2.
    assert_eq!(deep.model.expect("model").declaration_name_bytes_used(), 24);
    let entry_only = prog("fn f() {}\nrecord R { v: Int }\nfn main() {\n    f()\n}\n")
        .limits(limits_decl_names(1))
        .run();
    assert!(entry_only.ok(), "{:?}", entry_only.messages);
    assert_eq!(
        entry_only
            .model
            .expect("model")
            .declaration_name_bytes_used(),
        0
    );
}

// ---- limits validated at the public analysis boundary ---------------------------------------------------------------

#[test]
fn binding_limits_are_validated_before_any_work() {
    let c = BindingLimits::CEILING;
    type Setter = fn(&mut BindingLimits, u64);
    let fields: [(&str, Setter, u64); 4] = [
        (
            "max_binding_work",
            |l, v| l.max_binding_work = v,
            c.max_binding_work,
        ),
        (
            "max_binding_bytes",
            |l, v| l.max_binding_bytes = v,
            c.max_binding_bytes,
        ),
        (
            "max_declaration_name_bytes",
            |l, v| l.max_declaration_name_bytes = v,
            c.max_declaration_name_bytes,
        ),
        (
            "max_lookup_work",
            |l, v| l.max_lookup_work = v,
            c.max_lookup_work,
        ),
    ];
    for (name, set, ceiling) in fields {
        for (value, ok) in [
            (0, false),
            (1, true),
            (ceiling, true),
            (ceiling + 1, false),
            (u64::MAX, false),
        ] {
            let mut l = BindingLimits::DEFAULT;
            set(&mut l, value);
            assert_eq!(l.validate().is_ok(), ok, "{name} = {value}");
            if value == 1 {
                // The minimum is a supported configuration, even if a real program then exceeds it.
                continue;
            }
            let out = one_of_each_kind().limits(l).run();
            if ok {
                assert!(out.ok(), "{name} = {value}: {:?}", out.messages);
            } else {
                assert!(
                    out.has("module:M0010"),
                    "{name} = {value}: {:?}",
                    out.messages
                );
                assert!(out.model.is_none());
                assert_eq!(
                    out.ids.len(),
                    1,
                    "nothing else is analyzed: {:?}",
                    out.messages
                );
                assert!(out.messages[0].contains(name), "{:?}", out.messages);
            }
        }
    }
    assert_eq!(BindingLimits::DEFAULT.validate(), Ok(()));
    assert_eq!(BindingLimits::CEILING.validate(), Ok(()));
}

#[test]
fn binding_ceilings_are_the_resolution_ceilings() {
    let r = pura_modules::ResolutionLimits::CEILING;
    let b = BindingLimits::CEILING;
    assert_eq!(b.max_binding_work, r.max_binding_work);
    assert_eq!(b.max_binding_bytes, r.max_binding_bytes);
    assert_eq!(b.max_declaration_name_bytes, r.max_declaration_name_bytes);
    assert_eq!(b.max_lookup_work, r.max_resolution_work);
    let d = pura_modules::ResolutionLimits::DEFAULT;
    assert_eq!(
        BindingLimits::DEFAULT.max_binding_bytes,
        d.max_binding_bytes
    );
    assert_eq!(
        BindingLimits::DEFAULT.max_declaration_name_bytes,
        d.max_declaration_name_bytes
    );
}

#[test]
fn constructor_advice_never_names_a_type_that_cannot_be_written_here() {
    // Beside a wildcard-imported `Option`, `None` without an expected type cannot be inferred; the advice must not be
    // the turbofish `Option::<…>::None`, which this module cannot spell. Where the prelude type is nameable, the
    // turbofish advice stays.
    let weak = prog("from a import *\nfn main() {\n    let n = None\n}\n")
        .module("a", "pub record Option { v: Int }\n")
        .run();
    let msg = weak
        .messages
        .iter()
        .find(|m| m.contains("E0031"))
        .expect("E0031");
    assert!(!msg.contains("turbofish"), "{msg}");
    assert!(msg.contains("cannot be named in this module"), "{msg}");
    let plain = prog("fn main() {\n    let n = None\n}\n").run();
    let msg = plain
        .messages
        .iter()
        .find(|m| m.contains("E0031"))
        .expect("E0031");
    assert!(msg.contains("Option::<…>::None"), "{msg}");
    // `Err` beside a wildcard-imported `Result`: same rule.
    let weak = prog("from a import *\nfn main() {\n    let e = Err(error(\"x\"))\n}\n")
        .module("a", "pub record Result { v: Int }\n")
        .run();
    let msg = weak
        .messages
        .iter()
        .find(|m| m.contains("E0031"))
        .expect("E0031");
    assert!(!msg.contains("turbofish"), "{msg}");
}
