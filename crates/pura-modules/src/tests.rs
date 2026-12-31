//! Resolver tests with in-memory sources. Read counts prove when a decision is taken before any source access.

use std::rc::Rc;

use crate::graph::{codes, resolve, ModuleGraph, MD_CYCLES, MD_CYCLE_EDGES};
use crate::ids::{ModuleId, PackageId};
use crate::input::{AliasRecord, EntryInput, PackageRecord, ResolvedProgramInput};
use crate::limits::ResolutionLimits;
use crate::source::{MemoryEntry, MemoryPackage, SourceError};

fn lib_id(name: &str) -> PackageId {
    PackageId::Library {
        name: name.to_string(),
        disambiguator: String::new(),
    }
}

fn app_mod(path: &str) -> ModuleId {
    ModuleId::Path {
        package: PackageId::Application,
        path: path.split('.').map(str::to_string).collect(),
    }
}

struct Case {
    entry: String,
    entry_dir: Vec<String>,
    stem: String,
    app: Rc<MemoryPackage>,
    libs: Vec<(PackageId, Rc<MemoryPackage>)>,
    aliases: Vec<AliasRecord>,
    limits: ResolutionLimits,
}

impl Case {
    fn new(entry: &str, app: MemoryPackage) -> Self {
        Case {
            entry: entry.to_string(),
            entry_dir: Vec::new(),
            stem: "main".to_string(),
            app: Rc::new(app),
            libs: Vec::new(),
            aliases: Vec::new(),
            limits: ResolutionLimits::DEFAULT,
        }
    }

    fn lib(mut self, alias: &str, pkg: MemoryPackage) -> Self {
        let id = lib_id(alias);
        self.libs.push((id.clone(), Rc::new(pkg)));
        self.aliases.push(AliasRecord {
            importer: PackageId::Application,
            alias: alias.to_string(),
            target: id,
        });
        self
    }

    fn input(&self) -> ResolvedProgramInput {
        let mut packages = vec![PackageRecord {
            id: PackageId::Application,
            display_root: "src".to_string(),
            source: Box::new(self.app.clone()),
        }];
        for (id, p) in &self.libs {
            packages.push(PackageRecord {
                id: id.clone(),
                display_root: format!("libs/{}", id.canonical()),
                source: Box::new(p.clone()),
            });
        }
        ResolvedProgramInput {
            entry: EntryInput {
                display: "src/main.pr".to_string(),
                dir: self.entry_dir.clone(),
                stem: self.stem.clone(),
                source: Box::new(MemoryEntry::new(&self.entry)),
            },
            packages,
            aliases: self.aliases.clone(),
        }
    }

    fn run(&self) -> ModuleGraph {
        resolve(self.input(), self.limits, 100)
    }
}

fn ids(g: &ModuleGraph) -> Vec<String> {
    g.diagnostics.semantic_ids()
}

fn order_names(g: &ModuleGraph) -> Vec<String> {
    g.order
        .as_ref()
        .expect("order")
        .iter()
        .map(|&i| g.units[i].canonical.clone())
        .collect()
}

fn messages(g: &ModuleGraph) -> Vec<String> {
    g.diagnostics
        .items()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn a_single_entry_resolves_alone() {
    let g = Case::new("fn main() {}\n", MemoryPackage::new()).run();
    assert!(ids(&g).is_empty(), "{:?}", ids(&g));
    assert_eq!(order_names(&g), vec!["$entry"]);
    assert!(g.complete);
}

#[test]
fn a_diamond_reads_each_module_once_and_orders_dependencies_first() {
    let app = MemoryPackage::new()
        .with("a", "import c\n")
        .with("b", "import c\n")
        .with("c", "fn f() {}\n");
    let case = Case::new("import b\nimport a\nfn main() {}\n", app);
    let g = case.run();
    assert!(ids(&g).is_empty(), "{:?}", ids(&g));
    assert_eq!(case.app.reads(), 3);
    assert_eq!(
        order_names(&g),
        vec!["$app:c", "$app:a", "$app:b", "$entry"]
    );
}

#[test]
fn relative_paths_normalize_from_the_logical_directory() {
    let app = MemoryPackage::new()
        .with("app.util", "import ..geo.shapes\nimport .helper\n")
        .with("app.helper", "")
        .with("geo.shapes", "");
    let mut case = Case::new("import .util\nfn main() {}\n", app);
    case.entry_dir = vec!["app".to_string()];
    let g = case.run();
    assert!(ids(&g).is_empty(), "{:?}", ids(&g));
    let ui = g.index[&app_mod("app.util")];
    let util = &g.units[ui];
    assert_eq!(
        (0..2).map(|k| g.target(ui, k).cloned()).collect::<Vec<_>>(),
        vec![Some(app_mod("geo.shapes")), Some(app_mod("app.helper"))]
    );
    // The display name is built from the user's root spelling and the logical path.
    assert_eq!(util.display, "src/app/util.pr");
}

#[test]
fn many_spellings_one_identity() {
    // Absolute and relative spellings from the root entry, and two aliases of one library, each reach one module.
    let app = MemoryPackage::new().with("geo.shapes", "");
    let case = Case::new(
        "import geo.shapes\nfrom .geo.shapes import x\nimport @l1.m\nimport @l2.m as m2\nfn main() {}\n",
        app,
    );
    let lib = Rc::new(MemoryPackage::new().with("m", ""));
    let mut case = case;
    case.libs.push((lib_id("shared"), lib.clone()));
    for alias in ["l1", "l2"] {
        case.aliases.push(AliasRecord {
            importer: PackageId::Application,
            alias: alias.to_string(),
            target: lib_id("shared"),
        });
    }
    let g = case.run();
    assert!(ids(&g).is_empty(), "{:?}", ids(&g));
    let entry = &g.units[0];
    assert_eq!(entry.targets[0], entry.targets[1]);
    assert_eq!(entry.targets[2], entry.targets[3]);
    assert_eq!(case.app.reads(), 1);
    assert_eq!(lib.reads(), 1);
    assert_eq!(g.units.len(), 3);
}

#[test]
fn input_errors_are_reported_before_any_read() {
    let mut case = Case::new(
        "import x\nfn main() {}\n",
        MemoryPackage::new().with("x", ""),
    );
    // The same PackageId twice, with different sources: rejected, never resolved by input order.
    let a = Rc::new(MemoryPackage::new().with("m", "a"));
    let b = Rc::new(MemoryPackage::new().with("m", "b"));
    case.libs.push((lib_id("dup"), a.clone()));
    case.libs.push((lib_id("dup"), b.clone()));
    let g = case.run();
    assert_eq!(ids(&g), vec!["module:M0010"]);
    assert!(
        messages(&g)[0].contains("more than once"),
        "{:?}",
        messages(&g)
    );
    assert_eq!(case.app.reads() + a.reads() + b.reads(), 0);
    assert!(g.units.is_empty());

    // An application record supplied twice is rejected the same way.
    let mut input = Case::new("fn main() {}\n", MemoryPackage::new()).input();
    input.packages.push(PackageRecord {
        id: PackageId::Application,
        display_root: "other".to_string(),
        source: Box::new(MemoryPackage::new()),
    });
    let g = resolve(input, ResolutionLimits::DEFAULT, 100);
    assert_eq!(ids(&g), vec!["module:M0010"]);

    // Alias problems: an alias map for a library (not in A4), an alias to the application, `std`, an invalid name, a
    // duplicate alias, and an alias to a missing library.
    let mut case =
        Case::new("fn main() {}\n", MemoryPackage::new()).lib("ok", MemoryPackage::new());
    for (importer, alias, target) in [
        (lib_id("ok"), "back", PackageId::Application),
        (PackageId::Application, "me", PackageId::Application),
        (PackageId::Application, "std", lib_id("ok")),
        (PackageId::Application, "Bad", lib_id("ok")),
        (PackageId::Application, "ok", lib_id("ok")),
        (PackageId::Application, "gone", lib_id("missing")),
    ] {
        case.aliases.push(AliasRecord {
            importer,
            alias: alias.to_string(),
            target,
        });
    }
    let g = case.run();
    assert_eq!(ids(&g), vec!["module:M0010"; 6], "{:?}", messages(&g));

    // Invalid library names and disambiguators.
    let mut input = Case::new("fn main() {}\n", MemoryPackage::new()).input();
    for (name, dis) in [("std", ""), ("Lib", ""), ("ok2", "a:b")] {
        input.packages.push(PackageRecord {
            id: PackageId::Library {
                name: name.to_string(),
                disambiguator: dis.to_string(),
            },
            display_root: String::new(),
            source: Box::new(MemoryPackage::new()),
        });
    }
    let g = resolve(input, ResolutionLimits::DEFAULT, 100);
    assert_eq!(ids(&g), vec!["module:M0010"; 3]);
}

#[test]
fn path_errors_are_decided_without_reading() {
    let app = MemoryPackage::new().with("a", "import ..x\n");
    let case = Case::new(
        "import Geo.x\nimport @std.json\nimport @nope.m\nimport a\nimport main\nfn main() {}\n",
        app,
    );
    let g = case.run();
    assert_eq!(
        ids(&g),
        vec![
            // `$app:a` sorts before `$entry`: diagnostics are ordered by (module canonical name, offset).
            "module:M0011",
            "module:M0002",
            "module:M0003",
            "module:M0004",
            "module:M0012",
        ]
    );
    // Only `a` was read: every rejected path was decided logically.
    assert_eq!(case.app.reads(), 1);
}

#[test]
fn the_entry_file_name_is_unrestricted_and_only_its_own_location_is_unimportable() {
    // `Teste.pr` is not a logical name: nothing can denote it, so `teste` is an ordinary module.
    let app = MemoryPackage::new().with("teste", "");
    let mut case = Case::new("import teste\nfn main() {}\n", app);
    case.stem = "Teste".to_string();
    let g = case.run();
    assert!(ids(&g).is_empty(), "{:?}", ids(&g));
    // A nested entry `app/main.pr`: `app.main` denotes the entry and is rejected; `main` at the root is another module.
    let app = MemoryPackage::new()
        .with("main", "")
        .with("x", "import app.main\n");
    let mut case = Case::new("import main\nimport x\nfn main() {}\n", app);
    case.entry_dir = vec!["app".to_string()];
    let g = case.run();
    assert_eq!(ids(&g), vec!["module:M0012"]);
}

#[test]
fn a_relative_import_from_an_entry_outside_logical_directories_is_m0013() {
    let mut case = Case::new(
        "import .x\nfn main() {}\n",
        MemoryPackage::new().with("x", ""),
    );
    case.entry_dir = vec!["My Programs".to_string()];
    let g = case.run();
    assert_eq!(ids(&g), vec!["module:M0013"]);
    assert_eq!(case.app.reads(), 0);
    // Absolute imports still work from there.
    let mut case = Case::new(
        "import x\nfn main() {}\n",
        MemoryPackage::new().with("x", ""),
    );
    case.entry_dir = vec!["My Programs".to_string()];
    assert!(ids(&case.run()).is_empty());
}

#[test]
fn source_failures_are_reported_at_every_import_site() {
    let app = MemoryPackage::new()
        .with_error("link", SourceError::Rejected { reason: "symlink" })
        .with_bytes("bin", vec![0xff, 0xfe])
        .with_error("kern", SourceError::FacilityUnavailable)
        .with("a", "import missing\n");
    let case = Case::new(
        "import missing\nimport link\nimport bin\nimport kern\nimport a\nfn main() {}\n",
        app,
    );
    let g = case.run();
    assert_eq!(
        ids(&g),
        vec![
            "module:M0001", // in $app:a
            "module:M0001",
            "module:M0005",
            "module:M0006",
            "module:M0014",
        ]
    );
    // `missing` was looked up once, though imported twice.
    assert_eq!(case.app.reads(), 5);
    // Each diagnostic points into the file of its import.
    let d = &g.diagnostics.items()[0];
    let (_, sf, _) = g.sources.locate(d.span.lo).unwrap();
    assert_eq!(sf.name, "src/a.pr");
    assert_eq!(g.order, None);
}

#[test]
fn cycles_are_real_and_reported_with_their_sites() {
    let app = MemoryPackage::new()
        .with("a", "import b\n")
        .with("b", "import a\n");
    let g = Case::new("import a\nfn main() {}\n", app).run();
    assert_eq!(ids(&g), vec!["module:M0007"]);
    let m = &messages(&g)[0];
    assert!(m.starts_with("import cycle of 2 module(s): "), "{m}");
    assert!(
        m.contains("src/a.pr imports src/b.pr (src/a.pr:1:8)"),
        "{m}"
    );
    assert!(
        m.contains("src/b.pr imports src/a.pr (src/b.pr:1:8)"),
        "{m}"
    );
    assert_eq!(g.order, None);
    // A self-import is a cycle of one.
    let g = Case::new(
        "import s\nfn main() {}\n",
        MemoryPackage::new().with("s", "import s\n"),
    )
    .run();
    assert_eq!(ids(&g), vec!["module:M0007"]);
    assert!(messages(&g)[0].starts_with("import cycle of 1 module(s)"));
}

#[test]
fn a_reported_cycle_passes_through_its_start_even_with_an_inner_subcycle() {
    // a→b, b→c, c→b (inner subcycle), c→d, d→a. The report must be a→b→c→d→a, never a path ending in b↔c.
    let app = MemoryPackage::new()
        .with("a", "import b\n")
        .with("b", "import c\n")
        .with("c", "import b\nimport d\n")
        .with("d", "import a\n");
    let g = Case::new("import a\nfn main() {}\n", app).run();
    assert_eq!(ids(&g), vec!["module:M0007"]);
    let m = &messages(&g)[0];
    assert!(
        m.starts_with("import cycle of 4 module(s): src/a.pr imports src/b.pr"),
        "{m}"
    );
    assert!(m.contains("src/d.pr imports src/a.pr"), "{m}");
    assert!(!m.contains("src/c.pr imports src/b.pr"), "{m}");
}

#[test]
fn long_cycles_and_many_cycles_are_shortened_and_counted() {
    // One cycle of 20 modules: 8 + 8 shown, 4 elided.
    let mut app = MemoryPackage::new();
    for i in 0..20 {
        app = app.with(
            &format!("m{i:02}"),
            &format!("import m{:02}\n", (i + 1) % 20),
        );
    }
    let g = Case::new("import m00\nfn main() {}\n", app).run();
    let m = &messages(&g)[0];
    assert!(
        m.starts_with("import cycle of 20 module(s) (shortened): "),
        "{m}"
    );
    assert!(m.contains("… 4 more import(s) …"), "{m}");
    assert_eq!(m.matches(" imports ").count(), MD_CYCLE_EDGES);
    // Exactly 16 edges: not shortened.
    let mut app = MemoryPackage::new();
    for i in 0..16 {
        app = app.with(
            &format!("m{i:02}"),
            &format!("import m{:02}\n", (i + 1) % 16),
        );
    }
    let g = Case::new("import m00\nfn main() {}\n", app).run();
    assert!(!messages(&g)[0].contains("shortened"));
    // 17 independent self-cycles: 16 reported, then a count.
    let mut app = MemoryPackage::new();
    let mut entry = String::new();
    for i in 0..17 {
        app = app.with(&format!("s{i:02}"), &format!("import s{i:02}\n"));
        entry.push_str(&format!("import s{i:02}\n"));
    }
    entry.push_str("fn main() {}\n");
    let g = Case::new(&entry, app).run();
    assert_eq!(ids(&g).len(), MD_CYCLES + 1);
    assert!(messages(&g)
        .last()
        .unwrap()
        .contains("… and 1 more import cycle(s)"));
}

fn limited(f: impl FnOnce(&mut ResolutionLimits)) -> ResolutionLimits {
    let mut l = ResolutionLimits::DEFAULT;
    f(&mut l);
    l
}

#[test]
fn module_limit_at_and_above() {
    let app = || MemoryPackage::new().with("a", "").with("b", "");
    let mut case = Case::new("import a\nimport b\nfn main() {}\n", app());
    case.limits = limited(|l| l.max_modules = 3);
    assert!(case.run().complete);
    let mut case = Case::new("import a\nimport b\nfn main() {}\n", app());
    case.limits = limited(|l| l.max_modules = 2);
    let g = case.run();
    assert!(!g.complete);
    assert_eq!(ids(&g), vec!["module:M0008"]);
    assert!(messages(&g)[0].contains("modules"));
    // Refused before reading `b`, and before reading `a` too: the limit is checked when a module is queued.
    assert_eq!(case.app.reads(), 0);
}

#[test]
fn failed_lookups_count_only_failures() {
    // Five successful lookups under a failed-lookup limit of 1: complete.
    let mut app = MemoryPackage::new();
    let mut entry = String::new();
    for i in 0..5 {
        app = app.with(&format!("m{i}"), "");
        entry.push_str(&format!("import m{i}\n"));
    }
    entry.push_str("fn main() {}\n");
    let mut case = Case::new(&entry, app);
    case.limits = limited(|l| l.max_failed_lookups = 1);
    assert!(case.run().complete);
    // Two missing modules under a limit of 1: the second lookup is refused before it is attempted.
    let mut case = Case::new("import x1\nimport x2\nfn main() {}\n", MemoryPackage::new());
    case.limits = limited(|l| l.max_failed_lookups = 1);
    let g = case.run();
    assert_eq!(case.app.reads(), 1);
    assert!(!g.complete);
    assert!(ids(&g).contains(&"module:M0008".to_string()));
    assert!(messages(&g)
        .iter()
        .any(|m| m.contains("failed module lookups")));
}

#[test]
fn source_byte_limits_bound_each_read() {
    // Per file: a 10-byte limit admits exactly 10 bytes.
    let ten = "fn a() {}\n"; // 10 bytes
    assert_eq!(ten.len(), 10);
    let mut case = Case::new(
        "import a\nfn main() {}\n",
        MemoryPackage::new().with("a", ten),
    );
    case.limits = limited(|l| l.max_file_bytes = 22);
    assert!(case.run().complete, "entry 22 bytes, a 10");
    let long = "fn abcdefghijklmn() {}\n"; // 23 bytes
    assert_eq!(long.len(), 23);
    let mut case = Case::new(
        "import a\nfn main() {}\n",
        MemoryPackage::new().with("a", long),
    );
    case.limits = limited(|l| l.max_file_bytes = 22);
    let g = case.run();
    assert!(
        ids(&g).contains(&"module:M0008".to_string()),
        "{:?}",
        ids(&g)
    );
    // Aggregate: the remaining allowance bounds the read even when the file is under the per-file limit.
    let mut case = Case::new(
        "import a\nfn main() {}\n",
        MemoryPackage::new().with("a", ten),
    );
    case.limits = limited(|l| l.max_total_source_bytes = 22 + 9);
    let g = case.run();
    assert!(
        ids(&g).contains(&"module:M0008".to_string()),
        "{:?}",
        ids(&g)
    );
    assert_eq!(g.counters.1, 22, "only the entry's bytes are retained");
    // The read itself is bounded by what is left of the aggregate (9 bytes), not by the per-file limit: the provider
    // is never asked for more than the compilation could retain.
    assert_eq!(case.app.last_bound(), Some(9));
}

#[test]
fn path_segment_limits_apply_to_written_and_normalized_paths() {
    let mut case = Case::new(
        "import a.b.c\nfn main() {}\n",
        MemoryPackage::new().with("a.b.c", ""),
    );
    case.limits = limited(|l| l.max_path_segments = 3);
    assert!(case.run().complete);
    let mut case = Case::new("import a.b.c.d\nfn main() {}\n", MemoryPackage::new());
    case.limits = limited(|l| l.max_path_segments = 3);
    let g = case.run();
    assert_eq!(ids(&g), vec!["module:M0008"]);
    assert_eq!(case.app.reads(), 0);
    // `x.y.z` imports `.p.q`: written 2 segments, normalized 4 > 3, rejected before reading.
    let app = MemoryPackage::new().with("x.y.z", "import .p.q\n");
    let mut case = Case::new("import x.y.z\nfn main() {}\n", app);
    case.limits = limited(|l| l.max_path_segments = 3);
    let g = case.run();
    assert_eq!(ids(&g), vec!["module:M0008"]);
    assert_eq!(case.app.reads(), 1);
}

#[test]
fn occurrence_binding_and_work_limits_stop_discovery() {
    let mk = || {
        Case::new(
            "from a import x, y, z\nimport a\nfn main() {}\n",
            MemoryPackage::new().with("a", ""),
        )
    };
    let mut c = mk();
    c.limits = limited(|l| l.max_import_occurrences = 1);
    let g = c.run();
    assert!(
        !g.complete
            && messages(&g)
                .iter()
                .any(|m| m.contains("import declarations"))
    );
    let mut c = mk();
    c.limits = limited(|l| l.max_binding_work = 3);
    let g = c.run();
    assert!(!g.complete && messages(&g).iter().any(|m| m.contains("binding work")));
    let mut c = mk();
    c.limits = limited(|l| l.max_binding_work = 4);
    assert!(c.run().complete);
    let mut c = mk();
    c.limits = limited(|l| l.max_resolution_work = 2);
    let g = c.run();
    assert!(!g.complete && messages(&g).iter().any(|m| m.contains("resolution work")));
}

#[test]
fn unsupported_limits_are_rejected_not_clamped() {
    let mut case = Case::new("fn main() {}\n", MemoryPackage::new());
    case.limits = limited(|l| l.max_modules = 0);
    let g = case.run();
    assert_eq!(ids(&g), vec!["module:M0010"]);
    case.limits = limited(|l| l.max_modules = ResolutionLimits::CEILING.max_modules + 1);
    assert_eq!(ids(&case.run()), vec!["module:M0010"]);
}

#[test]
fn results_do_not_depend_on_source_insertion_order() {
    let files = [
        ("z", "import y\n"),
        ("y", ""),
        ("m", "import z\n"),
        ("q", "import missing\n"),
    ];
    let entry = "import m\nimport q\nimport gone\nfn main() {}\n";
    let mut a = MemoryPackage::new();
    for (p, s) in files {
        a = a.with(p, s);
    }
    let mut b = MemoryPackage::new();
    for (p, s) in files.iter().rev() {
        b = b.with(p, s);
    }
    let ga = Case::new(entry, a).run();
    let gb = Case::new(entry, b).run();
    let render = |g: &ModuleGraph| -> Vec<String> {
        g.diagnostics
            .items()
            .iter()
            .map(|d| d.render_in(&g.sources))
            .collect()
    };
    assert_eq!(render(&ga), render(&gb));
    assert_eq!(
        ga.units.iter().map(|u| &u.canonical).collect::<Vec<_>>(),
        gb.units.iter().map(|u| &u.canonical).collect::<Vec<_>>()
    );
}

#[test]
fn node_ids_and_spans_are_unique_across_units() {
    let app = MemoryPackage::new()
        .with("a", "fn f() {}\n")
        .with("b", "fn f() {}\n");
    let g = Case::new("import a\nimport b\nfn main() {}\n", app).run();
    assert!(ids(&g).is_empty());
    let mut seen = std::collections::BTreeSet::new();
    for u in &g.units {
        for item in &u.program.items {
            if let pura_ast::Item::Func(f) = item {
                assert!(seen.insert(f.name.id.0), "NodeId reused");
                let (file, _, _) = g.sources.locate(f.name.span.lo).unwrap();
                assert_eq!(file, u.file);
            }
        }
    }
    assert!(g.next_node_id > 0);
}

#[test]
fn library_modules_use_their_own_package_for_bare_paths() {
    let lib = MemoryPackage::new()
        .with("stats", "import internal.math\n")
        .with("internal.math", "");
    let app = MemoryPackage::new().with("internal.math", "");
    let case = Case::new("import @lib.stats\nfn main() {}\n", app).lib("lib", lib);
    let g = case.run();
    assert!(ids(&g).is_empty(), "{:?}", ids(&g));
    let si = g.index[&ModuleId::Path {
        package: lib_id("lib"),
        path: vec!["stats".into()],
    }];
    let stats = &g.units[si];
    assert_eq!(
        g.target(si, 0).cloned(),
        Some(ModuleId::Path {
            package: lib_id("lib"),
            path: vec!["internal".into(), "math".into()]
        })
    );
    assert_eq!(
        case.app.reads(),
        0,
        "the application's internal.math is not the library's"
    );
    assert_eq!(stats.display, "libs/lib/stats.pr");
    // A library module cannot name an alias: its alias map is empty in A4.
    let lib = MemoryPackage::new().with("stats", "import @lib.stats\n");
    let g = Case::new("import @lib.stats\nfn main() {}\n", MemoryPackage::new())
        .lib("lib", lib)
        .run();
    assert_eq!(ids(&g), vec!["module:M0004"]);
}

#[test]
fn the_diagnostic_budget_is_shared_and_bounded() {
    let mut entry = String::new();
    for i in 0..300 {
        entry.push_str(&format!("import gone{i}\n"));
    }
    entry.push_str("fn main() {}\n");
    let mut case = Case::new(&entry, MemoryPackage::new());
    case.limits = limited(|l| l.max_failed_lookups = 4_096);
    let g = resolve(case.input(), case.limits, 10);
    assert!(g.diagnostics.items().len() <= 10);
    assert!(g.diagnostics.budget_exhausted());
    let _ = codes::NOT_FOUND;
}

#[test]
fn deep_relative_imports_cost_an_index_per_occurrence_not_a_path() {
    // A module 31 directories deep imports its sibling 2,000 times through a 2-byte relative path. Every import must
    // resolve to the same interned identity: one stored path, 2,000 small references.
    let dir: Vec<String> = (0..31).map(|i| format!("d{i}")).collect();
    let deep = format!("{}.m", dir.join("."));
    let sib = format!("{}.s", dir.join("."));
    let mut body = String::new();
    for i in 0..2_000 {
        body.push_str(&format!("from .s import x{i}\n"));
    }
    let app = MemoryPackage::new().with(&deep, &body).with(&sib, "");
    let mut case = Case::new(&format!("import {deep}\nfn main() {{}}\n"), app);
    case.limits = limited(|l| l.max_import_occurrences = 4_096);
    let g = case.run();
    assert!(ids(&g).is_empty(), "{:?}", ids(&g));
    // Three distinct identities: the entry, `m` and `s`.
    assert_eq!(g.modules.len(), 3);
    let mi = g.index[&app_mod(&deep)];
    let refs: std::collections::BTreeSet<_> = g.units[mi].targets.iter().copied().collect();
    assert_eq!(refs.len(), 1, "every occurrence shares one reference");
}

#[test]
fn a_flood_of_failing_imports_keeps_at_most_twice_the_budget_of_diagnostics_in_memory() {
    let mut entry = String::new();
    for i in 0..500 {
        entry.push_str(&format!("import ..up{i}\n"));
    }
    entry.push_str("fn main() {}\n");
    let case = Case::new(&entry, MemoryPackage::new());
    let g = resolve(case.input(), case.limits, 7);
    // 500 failing imports never held more than twice the budget (14) at once.
    assert!(g.peak_held_diagnostics <= 14, "{}", g.peak_held_diagnostics);
    assert!(g.peak_held_diagnostics >= 7);
    // The output keeps the first diagnostics in (module, offset) order, within budget.
    let items = g.diagnostics.items();
    assert!(items.len() <= 7);
    assert!(items[..items.len() - 1].iter().all(|d| d.code == "M0011"));
    let offsets: Vec<u32> = items
        .iter()
        .filter(|d| d.code == "M0011")
        .map(|d| d.span.lo)
        .collect();
    let mut sorted = offsets.clone();
    sorted.sort_unstable();
    assert_eq!(offsets, sorted);
    // The first diagnostic is the first import, not a later one that survived compaction.
    assert_eq!(offsets[0], "import ".len() as u32);
}

#[test]
fn an_entry_that_cannot_be_loaded_reports_why() {
    use crate::graph::EntryFailure;
    let mut c = Case::new("", MemoryPackage::new());
    let mut input = c.input();
    input.entry.source = Box::new(MemoryEntry::error(SourceError::NotFound));
    let g = resolve(input, c.limits, 100);
    assert!(g.units.is_empty());
    assert_eq!(
        g.entry_failure,
        Some(EntryFailure::Source(SourceError::NotFound))
    );
    let mut input = c.input();
    input.entry.source = Box::new(MemoryEntry::bytes(vec![0xff, 0xfe]));
    assert_eq!(
        resolve(input, c.limits, 100).entry_failure,
        Some(EntryFailure::InvalidUtf8)
    );
    c.limits.max_file_bytes = 3;
    c.entry = "fn main() {}\n".to_string();
    assert_eq!(
        c.run().entry_failure,
        Some(EntryFailure::Source(SourceError::TooLarge))
    );
    // A loadable entry reports none, even when its imports fail.
    let ok = Case::new("import nope\nfn main() {}\n", MemoryPackage::new()).run();
    assert_eq!(ok.entry_failure, None);
}

#[test]
fn a_units_lexical_and_syntax_diagnostics_keep_the_parser_order() {
    // The lexer reports the unexpected `$` on line 3 before the parser reports the missing expression on line 2: the
    // resolver must not interleave them by offset, so a single file reports exactly what the parser reported.
    let src = "fn main() {\n    let a = )\n    let b = $\n}\n";
    let g = Case::new(src, MemoryPackage::new()).run();
    let (_, parsed) = pura_parser::parse_source("src/main.pr", src);
    let direct: Vec<(String, u32)> = parsed
        .diagnostics
        .items()
        .iter()
        .map(|d| (d.code.to_string(), d.span.lo))
        .collect();
    let resolved: Vec<(String, u32)> = g
        .diagnostics
        .items()
        .iter()
        .map(|d| (d.code.to_string(), d.span.lo))
        .collect();
    assert_eq!(resolved, direct);
    assert!(
        direct.windows(2).any(|w| w[0].1 > w[1].1),
        "the parser order is not offset order here: {direct:?}"
    );
}

#[test]
fn a_path_the_parser_rejects_is_never_resolved_or_read() {
    // Every spacing of a module path is rejected by the parser (S0017). The declaration is dropped, so no source is
    // read for the segments as if they had been written joined: the app package holds `a.b`, `a`, `b` and the library
    // holds `b`, and none of them is read.
    let app = || {
        MemoryPackage::new()
            .with("a.b", "pub fn x() {}\n")
            .with("a", "pub fn x() {}\n")
            .with("b", "pub fn x() {}\n")
    };
    for entry in [
        "import a . b\nfn main() {}\n",
        "import a .b\nfn main() {}\n",
        "import a. b\nfn main() {}\n",
        "import a.\nb\nfn main() {}\n",
        "import a\n.b\nfn main() {}\n",
        "from a . b import x\nfn main() {}\n",
        "from a .b import x as y\nfn main() {}\n",
        "import .a .b\nfn main() {}\n",
        "from . a import x\nfn main() {}\n",
        "import @lib .b\nfn main() {}\n",
        "import @lib. b\nfn main() {}\n",
    ] {
        let lib = Rc::new(MemoryPackage::new().with("b", "pub fn x() {}\n"));
        let mut case = Case::new(entry, app());
        case.libs.push((lib_id("lib"), Rc::clone(&lib)));
        case.aliases.push(AliasRecord {
            importer: PackageId::Application,
            alias: "lib".to_string(),
            target: lib_id("lib"),
        });
        let g = case.run();
        assert!(
            ids(&g).iter().any(|i| i == "syntax:S0017"),
            "{entry:?}: {:?}",
            ids(&g)
        );
        assert!(
            ids(&g).iter().all(|i| i.starts_with("syntax:")),
            "{entry:?}: {:?}",
            ids(&g)
        );
        assert_eq!(case.app.reads() + lib.reads(), 0, "{entry:?}");
    }
    // Control: the contiguous spelling is resolved and read.
    let case = Case::new("import a.b\nfn main() {}\n", app());
    let g = case.run();
    assert!(ids(&g).is_empty(), "{:?}", ids(&g));
    assert_eq!(case.app.reads(), 1);
}
