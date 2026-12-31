//! Multi-module programs end to end, through the real `pura run` path: real directory trees read by the Linux source
//! provider, module resolution, whole-program analysis, lowering, verification and execution. Each test checks a
//! relation across features, against program output, diagnostics and exit status.
#![cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

use pura_cli::{
    compile_path_to_bytecode, exit, run_path_with, ResourcePolicy, RunArgs, RunOptions,
};

static SEQ: AtomicU32 = AtomicU32::new(0);

/// A project tree in a fresh directory under the system temporary directory, removed on drop.
struct Tree(PathBuf);

impl Tree {
    fn new(files: &[(&str, &str)]) -> Self {
        let base = fs::canonicalize(std::env::temp_dir()).expect("temp");
        let root = base.join(format!(
            "pura-modrt-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&root).expect("create");
        assert!(fs::canonicalize(&root)
            .expect("canonical")
            .starts_with(&base));
        let t = Tree(root);
        for (p, s) in files {
            t.write(p, s);
        }
        t
    }
    fn write(&self, rel: &str, src: &str) {
        let p = self.0.join(rel);
        fs::create_dir_all(p.parent().expect("parent")).expect("dirs");
        fs::write(p, src).expect("write");
    }
    fn path(&self, rel: &str) -> String {
        self.0.join(rel).to_string_lossy().into_owned()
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

fn run_args(args: &RunArgs) -> Run {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_path_with(args, &mut out, &mut err, RunOptions::default());
    Run {
        code,
        out: String::from_utf8_lossy(&out).into_owned(),
        err: String::from_utf8_lossy(&err).into_owned(),
    }
}

fn run(t: &Tree, entry: &str) -> Run {
    run_args(&RunArgs {
        path: t.path(entry).into(),
        ..RunArgs::default()
    })
}

/// [`run`] with the source limit raised to the resolver's own default (64 MiB): for tests whose subject needs a program
/// larger than the command line's default source limit.
fn run_large(t: &Tree, entry: &str) -> Run {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let options = RunOptions {
        resources: ResourcePolicy {
            max_source_bytes: 64 << 20,
            ..ResourcePolicy::DEFAULT
        },
        ..RunOptions::default()
    };
    let args = RunArgs {
        path: t.path(entry).into(),
        ..RunArgs::default()
    };
    let code = run_path_with(&args, &mut out, &mut err, options);
    Run {
        code,
        out: String::from_utf8_lossy(&out).into_owned(),
        err: String::from_utf8_lossy(&err).into_owned(),
    }
}

fn ok(r: &Run) -> &str {
    assert_eq!(r.code, exit::SUCCESS, "stderr: {}", r.err);
    &r.out
}

#[test]
fn one_declaration_through_absolute_relative_reexported_and_wildcard_paths() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import geo.shapes\nimport geo.util\nfrom geo.shapes import area\nfrom geo.util import *\n\
             fn main() {\n    print(shapes.area(2, 3), area(2, 3), util.twice(1), surface(1, 1))\n    \
             print(shapes.area == area)\n}\n",
        ),
        (
            "geo/shapes.pr",
            "pub fn area(w: Int, h: Int) -> Int {\n    return w * h\n}\n",
        ),
        (
            "geo/util.pr",
            "from .shapes import area\npub from geo.shapes import area as surface\n\
             pub fn twice(n: Int) -> Int {\n    return area(n, 2)\n}\n",
        ),
    ]);
    assert_eq!(ok(&run(&t, "main.pr")), "6 6 2 1\ntrue\n");
}

#[test]
fn a_diamond_runs_one_shared_declaration() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import b\nimport c\nfn main() {\n    print(b.f() + c.g())\n}\n",
        ),
        (
            "b.pr",
            "import d\npub fn f() -> Int {\n    return d.base() + 1\n}\n",
        ),
        (
            "c.pr",
            "import d\npub fn g() -> Int {\n    return d.base() + 2\n}\n",
        ),
        (
            "d.pr",
            "pub const K: Int = 10\npub fn base() -> Int {\n    return K\n}\n",
        ),
    ]);
    assert_eq!(ok(&run(&t, "main.pr")), "23\n");
}

#[test]
fn same_named_declarations_in_several_modules_and_packages_stay_distinct() {
    // `P`, `f` and `main` exist in the entry, in two application modules and in a library module named like one of
    // them. Every one keeps its own identity through lowering: the right body runs, and chunk names are injective.
    let app = Tree::new(&[
        (
            "main.pr",
            "import a\nimport b\nimport @ext.a as xa\n\
             record P { v: Int }\nfn f() -> Int {\n    return 0\n}\n\
             fn main() {\n    print(f(), a.f(), b.f(), xa.f())\n    print(a.P { v: 1 } == a.P { v: 1 })\n    \
             let p = P { v: 5 }\n    print(p.v)\n    a.main()\n}\n",
        ),
        (
            "a.pr",
            "pub record P { v: Int }\npub fn f() -> Int {\n    return 1\n}\npub fn main() {\n    print(\"a.main\")\n}\n",
        ),
        ("b.pr", "pub fn f() -> Int {\n    return 2\n}\n"),
    ]);
    let lib = Tree::new(&[("a.pr", "pub fn f() -> Int {\n    return 3\n}\n")]);
    let args = RunArgs {
        path: app.path("main.pr").into(),
        package_root: None,
        roots: vec![("ext".to_string(), lib.0.clone())],
    };
    let r = run_args(&args);
    assert_eq!(ok(&r), "0 1 2 3\ntrue\n5\na.main\n");
    let bytes = compile_path_to_bytecode(&args, RunOptions::default()).expect("compiles");
    let m = pura_bytecode::decode(&bytes).expect("decodes");
    let mut names: Vec<&str> = m
        .functions
        .iter()
        .filter(|f| f.kind == pura_bytecode::FunctionKind::Plain)
        .map(|f| f.name.as_str())
        .collect();
    names.sort_unstable();
    assert_eq!(
        names,
        [
            "$app:a.f",
            "$app:a.main",
            "$app:b.f",
            "ext:a.f",
            "f",
            "main"
        ]
    );
}

#[test]
fn generic_functions_and_records_instantiate_across_modules() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import box\nimport u1\nimport u2\n\
             fn sum(a: box.Box<Int>, b: box.Box<Int>) -> Int {\n    return a.v + b.v\n}\n\
             fn main() {\n    print(sum(u1.make(), u2.make()))\n    print(box.unwrap::<Int>(u1.make()))\n    \
             print(box.unwrap::<String>(box.Box { v: \"s\" }))\n    print(u1.make() == u2.make())\n}\n",
        ),
        (
            "box.pr",
            "pub record Box<T> { v: T }\npub fn unwrap<T>(b: Box<T>) -> T {\n    return b.v\n}\n",
        ),
        ("u1.pr", "import box\npub fn make() -> box.Box<Int> {\n    return box.Box { v: 1 }\n}\n"),
        ("u2.pr", "from box import Box\npub fn make() -> Box<Int> {\n    return Box { v: 1 }\n}\n"),
    ]);
    assert_eq!(ok(&run(&t, "main.pr")), "2\n1\ns\ntrue\n");
}

#[test]
fn imported_enums_constants_patterns_and_function_values() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import s\nfrom s import Shape, LIMIT\n\
             fn area(x: Shape) -> Int {\n    return match x {\n        Circle(r) => r * 3,\n        Square(w) => w * w,\n    }\n}\n\
             fn main() {\n    print(area(s.Shape::Circle(2)), area(Shape::Square(3)))\n    \
             match 7 {\n        s.LIMIT => print(\"limit\"),\n        _ => print(\"other\"),\n    }\n    \
             let f = s.inc\n    let g: fn(Int) -> Int = s.inc\n    print(f(LIMIT), g(1))\n}\n",
        ),
        (
            "s.pr",
            "pub enum Shape { Circle(Int), Square(Int) }\npub const LIMIT: Int = 7\n\
             pub fn inc(x: Int) -> Int {\n    return x + 1\n}\n",
        ),
    ]);
    assert_eq!(ok(&run(&t, "main.pr")), "6 9\nlimit\n8 2\n");
}

#[test]
fn qualified_variant_patterns_name_imported_enums_by_identity() {
    // `m.Type::Variant` and an imported `Type::Variant` match the imported enum.
    let t = Tree::new(&[
        (
            "main.pr",
            "import s\nfrom s import Shape\n\
             fn area(x: Shape) -> Int {\n    return match x {\n        s.Shape::Circle(r) => r * 3,\n        \
             Shape::Square(w) => w * w,\n        s.Shape::Dot => 0,\n    }\n}\n\
             fn main() {\n    print(area(s.Shape::Circle(2)), area(Shape::Square(3)), area(s.Shape::Dot))\n}\n",
        ),
        (
            "s.pr",
            "pub enum Shape { Circle(Int), Square(Int), Dot }\n",
        ),
    ]);
    assert_eq!(ok(&run(&t, "main.pr")), "6 9 0\n");
    // A same-named enum of another module (or of the importing module) is a different type: the pattern is
    // rejected even though the variant names and payloads agree.
    for qualifier in ["b.Shape", "Shape"] {
        let main = format!(
            "import a\nimport b\nenum Shape {{ Dot, Big(Int) }}\n\
             fn main() {{\n    print(match a.Shape::Dot {{\n        {qualifier}::Dot => 1,\n        _ => 0,\n    }})\n}}\n"
        );
        let bad = Tree::new(&[
            ("main.pr", main.as_str()),
            ("a.pr", "pub enum Shape { Dot, Big(Int) }\n"),
            ("b.pr", "pub enum Shape { Dot, Big(Int) }\n"),
        ]);
        let r = run(&bad, "main.pr");
        assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
        assert!(
            r.err.contains("E0030") && r.err.contains("main.pr:6:9"),
            "{qualifier}: {}",
            r.err
        );
    }
}

#[test]
fn closures_from_imported_functions_keep_their_captures() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import k\nfn main() {\n    let add5 = k.adder(5)\n    let twice = k.compose(add5, add5)\n    \
             print(add5(1), twice(1))\n    var n = 0\n    let bump = fn() { n = n + 1 }\n    k.call3(bump)\n    print(n)\n}\n",
        ),
        (
            "k.pr",
            "pub fn adder(n: Int) -> fn(Int) -> Int {\n    return fn(x: Int) -> Int { return x + n }\n}\n\
             pub fn compose(f: fn(Int) -> Int, g: fn(Int) -> Int) -> fn(Int) -> Int {\n    \
             return fn(x: Int) -> Int { return g(f(x)) }\n}\n\
             pub fn call3(f: fn() -> Unit) {\n    f()\n    f()\n    f()\n}\n",
        ),
    ]);
    assert_eq!(ok(&run(&t, "main.pr")), "6 11\n3\n");
}

#[test]
fn optional_and_fallible_values_and_error_propagation_cross_modules() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import p\nfn twice(s: String) -> Result<Int, Error> {\n    let d = p.digit(s)?\n    return Ok(d * 2)\n}\n\
             fn first_even(x: Int) -> Option<Int> {\n    let h = p.half(x)?\n    return Some(h)\n}\n\
             fn main() {\n    print(twice(\"7\"))\n    print(twice(\"x\"))\n    print(first_even(4), first_even(3))\n}\n",
        ),
        (
            "p.pr",
            "pub fn digit(s: String) -> Result<Int, Error> {\n    if s == \"7\" {\n        return Ok(7)\n    }\n    \
             return Err(error(\"not a digit\"))\n}\n\
             pub fn half(x: Int) -> Option<Int> {\n    if x % 2 == 0 {\n        return Some(x / 2)\n    }\n    return None\n}\n",
        ),
    ]);
    let r = run(&t, "main.pr");
    let out = ok(&r);
    assert!(out.starts_with("Result::Ok(14)\nResult::Err("), "{out}");
    assert!(out.contains("not a digit"), "{out}");
    assert!(out.ends_with("Option::Some(2) Option::None\n"), "{out}");
}

#[test]
fn prelude_shadowing_is_local_to_its_module_at_run_time() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import mine\nimport std_user\nfn main() {\n    print(mine.make().v)\n    print(std_user.get())\n}\n",
        ),
        (
            "mine.pr",
            "pub record Option { v: Int }\npub fn make() -> Option {\n    return Option { v: 41 }\n}\n",
        ),
        ("std_user.pr", "pub fn get() -> Option<Int> {\n    return Some(1)\n}\n"),
    ]);
    assert_eq!(ok(&run(&t, "main.pr")), "41\nOption::Some(1)\n");
    // A shadowing module meeting an intrinsic value through an imported nested type: E0050, in that module's file.
    let bad = Tree::new(&[
        ("main.pr", "import mine\nfn main() {\n    mine.use_it()\n}\n"),
        (
            "mine.pr",
            "import std_user\nrecord Option { v: Int }\npub fn use_it() {\n    let b = std_user.boxed()\n}\n",
        ),
        (
            "std_user.pr",
            "pub record Box<T> { v: T }\npub fn boxed() -> Box<Option<Int>> {\n    let n: Option<Int> = None\n    \
             return Box { v: n }\n}\n",
        ),
    ]);
    let r = run(&bad, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
    assert!(
        r.err.contains("E0050") && r.err.contains("mine.pr:4:"),
        "{}",
        r.err
    );
}

#[test]
fn cleanups_run_in_order_across_module_boundaries() {
    let t = Tree::new(&[
        (
            "main.pr",
            "import w\nfn main() {\n    defer print(\"main exit\")\n    w.work(\"a\")\n    print(\"after\")\n}\n",
        ),
        (
            "w.pr",
            "pub fn work(tag: String) {\n    defer print(\"work cleanup\", tag)\n    inner()\n    print(\"work body\")\n}\n\
             fn inner() {\n    defer print(\"inner cleanup\")\n}\n",
        ),
    ]);
    assert_eq!(
        ok(&run(&t, "main.pr")),
        "inner cleanup\nwork body\nwork cleanup a\nafter\nmain exit\n"
    );
}

#[test]
fn runtime_failures_are_located_in_the_file_that_failed() {
    // Two modules whose failing expressions sit at the same position of their own files: each report names its file.
    let src = "pub fn fail(z: Int) -> Int {\n    return 10 / z\n}\n";
    let t = Tree::new(&[
        (
            "main.pr",
            "import a\nimport b\nfn main() {\n    print(b.fail(0))\n}\n",
        ),
        ("a.pr", src),
        ("b.pr", src),
    ]);
    let r = run(&t, "main.pr");
    assert_eq!(r.code, exit::RUNTIME_ERROR);
    let b = t.path("b.pr");
    assert!(r.err.contains(&format!("--> {b}:2:12")), "{}", r.err);
    assert!(!r.err.contains("a.pr"), "{}", r.err);
    // A failure inside a closure created by an imported generic function, and inside a cleanup.
    let t2 = Tree::new(&[
        (
            "main.pr",
            "import g\nfn main() {\n    let f = g.divider::<Int>(0)\n    print(f(1))\n}\n",
        ),
        (
            "g.pr",
            "pub fn divider<T>(z: Int) -> fn(Int) -> Int {\n    return fn(x: Int) -> Int { return x / z }\n}\n",
        ),
    ]);
    let r2 = run(&t2, "main.pr");
    assert_eq!(r2.code, exit::RUNTIME_ERROR);
    assert!(
        r2.err.contains(&format!("--> {}:2:", t2.path("g.pr"))),
        "{}",
        r2.err
    );
}

#[test]
fn compile_diagnostics_name_the_module_file() {
    let t = Tree::new(&[
        (
            "main.pr",
            "from a import *\nfrom b import *\nfn main() {\n    print(f())\n}\n",
        ),
        ("a.pr", "pub fn f() -> Int {\n    return 1\n}\n"),
        (
            "b.pr",
            "pub fn f() -> Int {\n    return 2\n}\nfn broken() {\n    let x: Int = \"s\"\n}\n",
        ),
    ]);
    let r = run(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR);
    assert!(
        r.err.contains(&format!("{}:5:", t.path("b.pr"))),
        "{}",
        r.err
    );
    assert!(
        r.err.contains("E0047") && r.err.contains(&format!("{}:4:", t.path("main.pr"))),
        "{}",
        r.err
    );
}

#[test]
fn compiled_bytecode_is_deterministic_and_independent_of_location() {
    let files: [(&str, &str); 3] = [
        (
            "app/main.pr",
            "import lib.m\nfn main() {\n    print(m.f(2))\n}\n",
        ),
        (
            "lib/m.pr",
            "import .n\npub fn f(x: Int) -> Int {\n    return n.g(x) * 2\n}\n",
        ),
        (
            "lib/n.pr",
            "pub fn g(x: Int) -> Int {\n    return x + 1\n}\n",
        ),
    ];
    let one = Tree::new(&files);
    // The same project created in another directory, files written in reverse order.
    let mut rev = files;
    rev.reverse();
    let two = Tree::new(&rev);
    let args = |t: &Tree| RunArgs {
        path: t.path("app/main.pr").into(),
        package_root: Some(t.0.clone()),
        roots: Vec::new(),
    };
    let a = compile_path_to_bytecode(&args(&one), RunOptions::default()).expect("compiles");
    let b = compile_path_to_bytecode(&args(&one), RunOptions::default()).expect("compiles");
    let c = compile_path_to_bytecode(&args(&two), RunOptions::default()).expect("compiles");
    assert_eq!(a, b);
    assert_eq!(a, c);
    // Decoded execution equals direct execution.
    let m = pura_bytecode::decode(&a).expect("decode");
    let host = pura_vm::NativeHost::standard();
    let reg = host.registry();
    let v = pura_bytecode::verify(&m, &reg).expect("verify");
    let mut out = Vec::new();
    pura_vm::run(&v, &host, &mut out, &pura_vm::Limits::default()).expect("run");
    assert_eq!(String::from_utf8(out).expect("utf8"), "6\n");
    assert_eq!(ok(&run_args(&args(&one))), "6\n");
}

// ---- entry file and roots -----------------------------------------------------------------------------------------

#[test]
fn legacy_entry_names_and_working_directory_independence() {
    let t = Tree::new(&[
        ("Teste.pr", "fn main() {\n    print(\"T\")\n}\n"),
        (
            "dir with space/hello-world.pr",
            "fn main() {\n    print(\"H\")\n}\n",
        ),
    ]);
    assert_eq!(ok(&run(&t, "Teste.pr")), "T\n");
    assert_eq!(ok(&run(&t, "dir with space/hello-world.pr")), "H\n");
    // The entry relative to another working directory gives the same output and the same display names.
    let rel = pathdiff(&t.0.join("Teste.pr"));
    assert_eq!(
        ok(&run_args(&RunArgs {
            path: rel.into(),
            ..RunArgs::default()
        })),
        "T\n"
    );
}

/// `path` relative to the current directory (`../..` steps from it), so the run does not depend on an absolute
/// spelling.
fn pathdiff(path: &Path) -> String {
    let cwd = fs::canonicalize(std::env::current_dir().expect("cwd")).expect("canonical cwd");
    let depth = cwd.components().count() - 1;
    let mut s = "../".repeat(depth);
    let rest: PathBuf = path.components().skip(1).collect();
    s.push_str(&rest.to_string_lossy());
    s
}

#[test]
fn entry_file_input_errors_keep_their_exit_status() {
    let t = Tree::new(&[("ok.pr", "fn main() {}\n")]);
    // Missing file: the operating system's wording, as before.
    let r = run(&t, "missing.pr");
    assert_eq!(r.code, exit::INPUT_ERROR);
    assert_eq!(
        r.err,
        format!(
            "error: cannot read `{}`: No such file or directory (os error 2)\n",
            t.path("missing.pr")
        )
    );
    // Missing directory.
    let r = run(&t, "nodir/x.pr");
    assert_eq!(r.code, exit::INPUT_ERROR);
    assert!(r.err.contains("No such file or directory"), "{}", r.err);
    // Invalid UTF-8: the legacy message.
    fs::write(t.0.join("bad.pr"), [0xff, 0xfe]).expect("write");
    let r = run(&t, "bad.pr");
    assert_eq!(
        (r.code, r.err.as_str()),
        (
            exit::INPUT_ERROR,
            format!("error: `{}` is not valid UTF-8\n", t.path("bad.pr")).as_str()
        )
    );
    // A directory named like a source file.
    fs::create_dir(t.0.join("d.pr")).expect("dir");
    let r = run(&t, "d.pr");
    assert_eq!(r.code, exit::INPUT_ERROR);
    assert!(r.err.contains("directory"), "{}", r.err);
}

#[test]
fn a_symbolic_link_entry_is_rejected_and_its_target_runs() {
    let t = Tree::new(&[("real.pr", "fn main() {\n    print(1)\n}\n")]);
    std::os::unix::fs::symlink(t.0.join("real.pr"), t.0.join("link.pr")).expect("symlink");
    let r = run(&t, "link.pr");
    assert_eq!(r.code, exit::INPUT_ERROR, "{}", r.err);
    assert!(r.err.contains("symbolic link"), "{}", r.err);
    assert_eq!(r.out, "");
    // The actual file path works.
    assert_eq!(ok(&run(&t, "real.pr")), "1\n");
    // A package root spelled through a symbolic link is acquired as given (authorized root acquisition).
    std::os::unix::fs::symlink(&t.0, t.0.with_extension("alias")).expect("dir symlink");
    let via = t.0.with_extension("alias");
    let r = run_args(&RunArgs {
        path: via.join("real.pr"),
        ..RunArgs::default()
    });
    let _ = fs::remove_file(&via);
    assert_eq!(ok(&r), "1\n");
}

#[test]
fn the_package_root_bounds_the_entry_and_its_imports() {
    let t = Tree::new(&[
        (
            "proj/app/main.pr",
            "import geo\nfn main() {\n    print(geo.k())\n}\n",
        ),
        ("proj/geo.pr", "pub fn k() -> Int {\n    return 4\n}\n"),
        ("outside.pr", "fn main() {}\n"),
    ]);
    let r = run_args(&RunArgs {
        path: t.path("proj/app/main.pr").into(),
        package_root: Some(t.path("proj").into()),
        roots: Vec::new(),
    });
    assert_eq!(ok(&r), "4\n");
    // An entry outside the package root is refused.
    let r = run_args(&RunArgs {
        path: t.path("outside.pr").into(),
        package_root: Some(t.path("proj").into()),
        roots: Vec::new(),
    });
    assert_eq!(r.code, exit::INPUT_ERROR);
    assert!(r.err.contains("not inside the package root"), "{}", r.err);
    // A module reached through a symbolic link beneath the root is rejected.
    std::os::unix::fs::symlink(t.0.join("proj/geo.pr"), t.0.join("proj/app/geo.pr"))
        .expect("symlink");
    let r = run(&t, "proj/app/main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
    assert!(
        r.err.contains("M0005") && r.err.contains("symbolic link"),
        "{}",
        r.err
    );
}

// ---- entry path derivation under `--package-root` -----------------------------------------------------------------

fn run_rooted(root: &Path, entry: &Path) -> Run {
    run_args(&RunArgs {
        path: entry.to_path_buf(),
        package_root: Some(root.to_path_buf()),
        roots: Vec::new(),
    })
}

#[test]
fn a_symbolic_link_beneath_the_root_in_the_entry_spelling_is_refused() {
    // The link sits between the root and the entry file. Deriving the relative path by canonicalization would resolve
    // it away and run the file; it must be refused, whether it points inside or outside the root.
    let t = Tree::new(&[
        ("proj/real/main.pr", "fn main() {\n    print(1)\n}\n"),
        ("elsewhere/main.pr", "fn main() {\n    print(2)\n}\n"),
    ]);
    std::os::unix::fs::symlink("real", t.0.join("proj/inside")).expect("link");
    std::os::unix::fs::symlink(t.0.join("elsewhere"), t.0.join("proj/outside")).expect("link");
    std::os::unix::fs::symlink(".", t.0.join("proj/up")).expect("link to the root itself");
    let root = t.0.join("proj");
    for via in ["inside/main.pr", "outside/main.pr", "up/real/main.pr"] {
        let r = run_rooted(&root, &root.join(via));
        assert_eq!(r.code, exit::INPUT_ERROR, "{via}: {} {}", r.out, r.err);
        assert!(r.err.contains("symbolic link"), "{via}: {}", r.err);
        assert_eq!(r.out, "", "{via}");
    }
    // The same file through its own path runs.
    assert_eq!(ok(&run_rooted(&root, &root.join("real/main.pr"))), "1\n");
}

#[test]
fn an_authorized_root_alias_is_accepted_however_the_entry_is_spelled() {
    let t = Tree::new(&[
        (
            "proj/app/main.pr",
            "import lib\nfn main() {\n    print(lib.k())\n}\n",
        ),
        ("proj/lib.pr", "pub fn k() -> Int {\n    return 3\n}\n"),
    ]);
    std::os::unix::fs::symlink(t.0.join("proj"), t.0.join("alias")).expect("root alias");
    let alias = t.0.join("alias");
    let real = t.0.join("proj");
    // Root through the alias, entry through the alias or through the real path.
    assert_eq!(ok(&run_rooted(&alias, &alias.join("app/main.pr"))), "3\n");
    assert_eq!(ok(&run_rooted(&alias, &real.join("app/main.pr"))), "3\n");
    // Root through the real path, entry through the alias: the alias is the root itself, not a link beneath it.
    assert_eq!(ok(&run_rooted(&real, &alias.join("app/main.pr"))), "3\n");
    // Root through the alias, entry through the real path and a link beneath the root back to the root: the shortest
    // ancestor that is the root is `proj`, so the link stays in the path the provider resolves and is refused. (A
    // longer ancestor, `proj/back`, is the root too and would hide it.)
    std::os::unix::fs::symlink(".", real.join("back")).expect("link back to the root");
    let r = run_rooted(&alias, &real.join("back/app/main.pr"));
    assert_eq!(r.code, exit::INPUT_ERROR, "{}", r.err);
    assert!(r.err.contains("symbolic link"), "{}", r.err);
}

#[test]
fn parent_components_are_accepted_in_the_root_spelling_and_refused_beneath_it() {
    let t = Tree::new(&[
        ("proj/app/main.pr", "fn main() {\n    print(4)\n}\n"),
        ("proj/sub/keep", ""),
    ]);
    let spelled_root = t.0.join("proj/sub/..");
    assert_eq!(
        ok(&run_rooted(
            &spelled_root,
            &spelled_root.join("app/main.pr")
        )),
        "4\n"
    );
    let root = t.0.join("proj");
    // `..` beneath the root is refused, also when it climbs back through a symbolic link to the root.
    std::os::unix::fs::symlink("sub", root.join("link")).expect("link");
    for via in ["app/../app/main.pr", "link/../app/main.pr"] {
        let r = run_rooted(&root, &root.join(via));
        assert_eq!(r.code, exit::INPUT_ERROR, "{via}: {}", r.err);
        assert!(r.err.contains("plain names"), "{via}: {}", r.err);
    }
}

#[test]
fn an_alias_of_a_directory_inside_the_root_is_not_the_root() {
    // A link outside the root that points into it is neither the root nor beneath it as spelled: refused, rather than
    // resolved into the root as canonicalization would.
    let t = Tree::new(&[("proj/real/main.pr", "fn main() {\n    print(1)\n}\n")]);
    std::os::unix::fs::symlink(t.0.join("proj/real"), t.0.join("side")).expect("link");
    let r = run_rooted(&t.0.join("proj"), &t.0.join("side/main.pr"));
    assert_eq!(r.code, exit::INPUT_ERROR, "{}", r.err);
    assert!(r.err.contains("not inside the package root"), "{}", r.err);
}

#[test]
fn relative_and_absolute_spellings_of_root_and_entry_agree() {
    let t = Tree::new(&[("proj/app/main.pr", "fn main() {\n    print(6)\n}\n")]);
    let abs_root = t.0.join("proj");
    let abs_entry = abs_root.join("app/main.pr");
    // Relative spellings are resolved against the process's working directory; derive them from the absolute ones.
    let cwd = std::env::current_dir().expect("cwd");
    let rel = |p: &Path| -> std::path::PathBuf {
        let mut up = std::path::PathBuf::new();
        for _ in cwd.components().skip(1) {
            up.push("..");
        }
        up.join(p.strip_prefix("/").expect("absolute"))
    };
    for (root, entry) in [
        (abs_root.clone(), abs_entry.clone()),
        (rel(&abs_root), rel(&abs_entry)),
        (abs_root.clone(), rel(&abs_entry)),
        (rel(&abs_root), abs_entry.clone()),
    ] {
        assert_eq!(
            ok(&run_rooted(&root, &entry)),
            "6\n",
            "{} {}",
            root.display(),
            entry.display()
        );
    }
}

#[test]
fn a_dot_root_with_an_absolute_entry_is_the_working_directory() {
    // `--package-root .` and an absolute entry: the root's spelling is relative and the entry's is absolute, so the
    // entry is placed beneath the root by identity, not by text (an empty relative spelling is a prefix of nothing).
    let t = Tree::new(&[("proj/app/main.pr", "fn main() {\n    print(7)\n}\n")]);
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_pura"))
        .current_dir(t.0.join("proj"))
        .arg("run")
        .arg(t.0.join("proj/app/main.pr"))
        .arg("--package-root")
        .arg(".")
        .output()
        .expect("spawn");
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stderr)
    );
    assert_eq!(o.stdout, b"7\n");
}

#[test]
fn diagnostics_are_phase_major_then_canonical_module_order_then_position() {
    // Canonical order is `other`, `dep`, `main` (dependencies first, the entry last). All name-binding diagnostics come
    // before any type-check diagnostic, whatever module they are in; within a phase, modules in canonical order;
    // within a module, by position.
    let t = Tree::new(&[
        (
            "dep.pr",
            "from other import missing\npub fn f() -> Int {\n    return \"s\"\n}\n",
        ),
        ("other.pr", "pub fn h() -> Int {\n    return true\n}\n"),
        (
            "main.pr",
            "from dep import f, nope\nfn main() {\n    let x: Int = \"t\"\n    print(f())\n}\n",
        ),
    ]);
    let r = run(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
    let order: Vec<(String, String)> = r
        .err
        .lines()
        .collect::<Vec<_>>()
        .windows(2)
        .filter_map(|w| {
            let code = w[0].strip_prefix("error[")?.split(']').next()?.to_string();
            let at = w[1].trim_start().strip_prefix("--> ")?;
            let file = Path::new(at.split(':').next()?)
                .file_name()?
                .to_string_lossy()
                .into_owned();
            let line = at.split(':').nth(1)?.to_string();
            Some((code, format!("{file}:{line}")))
        })
        .collect();
    let want: Vec<(String, String)> = [
        ("E0044", "dep.pr:1"),
        ("E0044", "main.pr:1"),
        ("E0017", "other.pr:2"),
        ("E0017", "dep.pr:3"),
        ("E0010", "main.pr:3"),
    ]
    .iter()
    .map(|(c, f)| ((*c).to_string(), (*f).to_string()))
    .collect();
    assert_eq!(order, want, "{}", r.err);
}

#[test]
fn a_root_above_a_relative_entry_is_found_from_the_working_directory() {
    // `cd proj/app && pura run main.pr --package-root ..`: the entry's spelling holds no part of the root, so the root
    // is found among the working directory's ancestors; the entry's directory beneath it is `app`.
    let t = Tree::new(&[
        (
            "proj/app/main.pr",
            "import .k\nimport lib\nfn main() {\n    print(k.v() + lib.w())\n}\n",
        ),
        ("proj/app/k.pr", "pub fn v() -> Int {\n    return 1\n}\n"),
        ("proj/lib.pr", "pub fn w() -> Int {\n    return 10\n}\n"),
    ]);
    let run_in = |dir: &Path, entry: &str, root: &str| {
        std::process::Command::new(env!("CARGO_BIN_EXE_pura"))
            .current_dir(dir)
            .args(["run", entry, "--package-root", root])
            .output()
            .expect("spawn")
    };
    let o = run_in(&t.0.join("proj/app"), "main.pr", "..");
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stderr)
    );
    assert_eq!(o.stdout, b"11\n");
    // A link beneath the root in the entry's spelling is still refused from there.
    std::os::unix::fs::symlink("app", t.0.join("proj/alias")).expect("link");
    let o = run_in(&t.0.join("proj"), "alias/main.pr", ".");
    assert_eq!(o.status.code(), Some(exit::INPUT_ERROR));
    assert!(String::from_utf8_lossy(&o.stderr).contains("symbolic link"));
    // An entry outside the root is refused.
    fs::create_dir(t.0.join("other")).expect("dir");
    let o = run_in(&t.0.join("proj/app"), "main.pr", "../../other");
    assert_eq!(o.status.code(), Some(exit::INPUT_ERROR));
    assert!(String::from_utf8_lossy(&o.stderr).contains("not inside the package root"));
}

#[test]
fn a_non_utf8_entry_directory_runs_but_cannot_anchor_relative_imports() {
    use std::os::unix::ffi::OsStrExt;
    let t = Tree::new(&[("proj/x.pr", "pub fn k() -> Int {\n    return 5\n}\n")]);
    let odd = t.0.join("proj").join(std::ffi::OsStr::from_bytes(b"d\xff"));
    fs::create_dir(&odd).expect("dir");
    fs::write(
        odd.join("main.pr"),
        "import x\nfn main() {\n    print(x.k())\n}\n",
    )
    .expect("write");
    fs::write(odd.join("rel.pr"), "import .y\nfn main() {}\n").expect("write");
    let root = t.0.join("proj");
    let r = run_rooted(&root, &odd.join("main.pr"));
    assert_eq!(ok(&r), "5\n");
    let r = run_rooted(&root, &odd.join("rel.pr"));
    assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
    assert!(r.err.contains("M0013"), "{}", r.err);
}

#[test]
fn the_binary_accepts_non_utf8_paths_and_refuses_a_non_utf8_alias() {
    // Arguments reach the program as the operating system gives them: a non-UTF-8 path is a path, not a crash.
    use std::os::unix::ffi::OsStrExt;
    let t = Tree::new(&[("lib/k.pr", "pub fn k() -> Int {\n    return 8\n}\n")]);
    let odd = t.0.join(std::ffi::OsStr::from_bytes(b"e\xfe"));
    fs::create_dir(&odd).expect("dir");
    fs::write(
        odd.join("main.pr"),
        "import @ext.k\nfn main() {\n    print(k.k())\n}\n",
    )
    .expect("write");
    let mut spec = b"ext=".to_vec();
    spec.extend_from_slice(t.0.join("lib").as_os_str().as_bytes());
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_pura"))
        .arg("run")
        .arg(odd.join("main.pr"))
        .arg("--root")
        .arg(std::ffi::OsStr::from_bytes(&spec))
        .output()
        .expect("spawn");
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stderr)
    );
    assert_eq!(o.stdout, b"8\n");
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_pura"))
        .arg("run")
        .arg(odd.join("main.pr"))
        .arg("--root")
        .arg(std::ffi::OsStr::from_bytes(b"e\xfext=/"))
        .output()
        .expect("spawn");
    assert_eq!(o.status.code(), Some(exit::USAGE));
    assert!(o.stdout.is_empty());
}

// ---- resources across modules (conformance native catalog) -------------------------------------------------------

fn run_conformance(t: &Tree, entry: &str) -> Run {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_path_with(
        &RunArgs {
            path: t.path(entry).into(),
            ..RunArgs::default()
        },
        &mut out,
        &mut err,
        RunOptions {
            conformance_catalog: true,
            ..RunOptions::default()
        },
    );
    Run {
        code,
        out: String::from_utf8_lossy(&out).into_owned(),
        err: String::from_utf8_lossy(&err).into_owned(),
    }
}

const STORE: &str = "import util\n\
pub fn done() {}\n\
pub fn save(name: String) -> Result<Unit, Error> {\n    using f = test_open(name)? {\n        defer print(\"store cleanup\", name)\n        util.write_twice(f)?\n    }\n    print(\"after using\", name)\n    return Ok(done())\n}\n\
pub fn with_lock<T: Printable>(x: T) -> T {\n    using l = test_lock(\"generic\") {\n        print(\"holding\", x)\n    }\n    return x\n}\n\
pub fn saver() -> fn(String) -> Result<Unit, Error> {\n    return fn(name: String) -> Result<Unit, Error> {\n        using f = test_open(name)? {\n            util.write_twice(f)?\n        }\n        return Ok(done())\n    }\n}\n";

const UTIL: &str = "pub fn write_twice(f: TestFile) -> Result<Unit, Error> {\n    test_write(f, \"one\")?\n    test_write(f, \"two\")?\n    return Ok(ok_unit())\n}\n\
fn ok_unit() {}\n";

#[test]
fn resources_are_acquired_used_and_disposed_across_module_boundaries() {
    // Acquisition in an imported function, the handle borrowed by a function of a third module, disposal after the
    // body's cleanups on success, on `?` propagation (with the close failure appended as a secondary), on a failed
    // acquisition (nothing registered), through a generic function and through an imported closure.
    let t = Tree::new(&[
        (
            "main.pr",
            "import store\n\
             fn report(what: String, r: Result<Unit, Error>) {\n    match r {\n        Ok(u) => print(what, \"ok\"),\n        Err(e) => print(what, \"err:\", e),\n    }\n}\n\
             fn main() {\n    defer print(\"main cleanup\")\n    report(\"clean\", store.save(\"data\"))\n    \
             report(\"close\", store.save(\"fail-close\"))\n    report(\"write\", store.save(\"fail-write-fail-close\"))\n    \
             report(\"open\", store.save(\"fail-open\"))\n    print(store.with_lock(3))\n    \
             let s = store.saver()\n    report(\"closure\", s(\"c\"))\n}\n",
        ),
        ("store.pr", STORE),
        ("util.pr", UTIL),
    ]);
    let r = run_conformance(&t, "main.pr");
    assert_eq!(
        ok(&r),
        "open data\nwrite data: one\nwrite data: two\nstore cleanup data\nclose data\nafter using data\nclean ok\n\
         open fail-close\nwrite fail-close: one\nwrite fail-close: two\nstore cleanup fail-close\nclose fail-close\n\
         close err: close failed: fail-close\n\
         open fail-write-fail-close\nstore cleanup fail-write-fail-close\nclose fail-write-fail-close\n\
         write err: write failed: fail-write-fail-close (also: close failed: fail-write-fail-close)\n\
         open err: cannot open fail-open\n\
         lock generic\nholding 3\nunlock generic\n3\n\
         open c\nwrite c: one\nwrite c: two\nclose c\nclosure ok\n\
         main cleanup\n"
    );
}

#[test]
fn a_panic_inside_an_imported_using_body_disposes_and_names_the_module_file() {
    let t = Tree::new(&[
        ("main.pr", "import worker\nfn main() {\n    worker.crash(0)\n}\n"),
        (
            "worker.pr",
            "pub fn crash(z: Int) {\n    using l = test_lock(\"held\") {\n        defer print(\"worker cleanup\")\n        print(10 / z)\n    }\n}\n",
        ),
    ]);
    let r = run_conformance(&t, "main.pr");
    assert_eq!(r.code, exit::RUNTIME_ERROR, "{}", r.err);
    assert_eq!(r.out, "lock held\nworker cleanup\nunlock held\n");
    assert!(
        r.err.contains(&format!("--> {}:4:", t.path("worker.pr"))),
        "{}",
        r.err
    );
}

#[test]
fn handles_cannot_escape_through_imported_signatures() {
    // A handle can be neither returned, stored in a public record or enum, passed through an imported generic function,
    // captured by a closure, nor reached through a function value of an imported function, whichever module declares
    // the function; each is rejected as in a single file.
    let cases: [(&str, &str, &str, &str); 6] = [
        (
            "import h\nfn main() {}\n",
            "h.pr",
            "pub fn leak() -> TestLock {\n    using l = test_lock(\"x\") {\n        return l\n    }\n}\n",
            "E0042",
        ),
        ("import h\nfn main() {}\n", "h.pr", "pub record Holder { l: TestLock }\n", "E0042"),
        (
            "import g\nfn main() {\n    using l = test_lock(\"x\") {\n        g.id(l)\n    }\n}\n",
            "g.pr",
            "pub fn id<T>(x: T) -> T {\n    return x\n}\n",
            "E0042",
        ),
        (
            "import u\nfn main() {\n    using l = test_lock(\"x\") {\n        u.call(fn() { test_unlock(l) })\n    }\n}\n",
            "u.pr",
            "pub fn call(f: fn() -> Unit) {\n    f()\n}\n",
            "E0040",
        ),
        (
            "import u\nfn main() {\n    let f = u.release\n    using l = test_lock(\"x\") {\n        f(l)\n    }\n}\n",
            "u.pr",
            "pub fn release(l: TestLock) {\n    test_unlock(l)\n}\n",
            "E0040",
        ),
        ("import h\nfn main() {}\n", "h.pr", "pub enum Slot {\n    Held(TestLock),\n    Empty,\n}\n", "E0042"),
    ];
    for (main, file, lib, code) in cases {
        let t = Tree::new(&[("main.pr", main), (file, lib)]);
        let r = run_conformance(&t, "main.pr");
        assert_eq!(r.code, exit::COMPILE_ERROR, "{lib}\n{}", r.err);
        assert!(r.err.contains(code), "{lib}\n{}", r.err);
        assert_eq!(r.out, "");
    }
    // Control: borrowing the handle into an imported function of exactly its type is permitted.
    let t = Tree::new(&[
        ("main.pr", "import u\nfn main() {\n    using l = test_lock(\"x\") {\n        u.release(l)\n    }\n}\n"),
        ("u.pr", "pub fn release(l: TestLock) {\n    test_unlock(l)\n}\n"),
    ]);
    assert_eq!(ok(&run_conformance(&t, "main.pr")), "lock x\nunlock x\n");
}

// ---- long names reaching many importers --------------------------------------------------------------------------

#[test]
fn long_names_reaching_many_importers_are_charged_or_shared_not_copied() {
    // A 1 MiB function name. Thirty modules alias its module and call it qualified: the program runs (qualified names
    // are found through one shared table, not copied per importer). Thirty modules importing it by wildcard propagate
    // the name into thirty scopes: the name-binding bytes run out first, a controlled `module:M0008`.
    let long = "a".repeat(1 << 20);
    let p = format!("pub fn {long}() -> Int {{\n    return 1\n}}\n");
    let mut files: Vec<(String, String)> = vec![("p.pr".to_string(), p)];
    let mut entry = String::new();
    for k in 0..30 {
        files.push((
            format!("k{k}.pr"),
            format!("import p as q{k}\npub fn g{k}() -> Int {{\n    return q{k}.{long}()\n}}\n"),
        ));
        entry.push_str(&format!("import k{k}\n"));
    }
    entry.push_str("fn main() {\n    print(k0.g0() + k29.g29())\n}\n");
    files.push(("main.pr".to_string(), entry));
    let refs: Vec<(&str, &str)> = files
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    let t = Tree::new(&refs);
    assert_eq!(ok(&run_large(&t, "main.pr")), "2\n");

    let mut files: Vec<(String, String)> = vec![(
        "p.pr".to_string(),
        format!("pub fn {long}() -> Int {{\n    return 1\n}}\n"),
    )];
    let mut entry = String::new();
    for k in 0..30 {
        files.push((
            format!("w{k}.pr"),
            format!("from p import *\npub fn g{k}() -> Int {{\n    return 1\n}}\n"),
        ));
        entry.push_str(&format!("import w{k}\n"));
    }
    entry.push_str("fn main() {\n    print(1)\n}\n");
    files.push(("main.pr".to_string(), entry));
    let refs: Vec<(&str, &str)> = files
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    let t = Tree::new(&refs);
    let r = run_large(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
    assert!(
        r.err.contains("name-binding bytes"),
        "{}",
        &r.err[..r.err.len().min(300)]
    );
    assert_eq!(r.out, "");
}

// ---- entry spellings and configuration order ------------------------------------------------------------------------

fn pura_in(dir: &Path, args: &[&std::ffi::OsStr]) -> std::process::Output {
    std::process::Command::new(env!("CARGO_BIN_EXE_pura"))
        .current_dir(dir)
        .arg("run")
        .args(args)
        .output()
        .expect("spawn")
}

#[test]
fn a_spelling_that_requires_a_directory_is_not_a_file_entry() {
    // `main.pr/` and `main.pr/.` require a directory; normalization must not turn them into the file `main.pr`.
    let t = Tree::new(&[("app/main.pr", "fn main() {\n    print(1)\n}\n")]);
    let app = t.0.join("app");
    for spelled in ["main.pr/", "main.pr/.", ".", "..", "./..", ""] {
        let o = pura_in(&app, &[std::ffi::OsStr::new(spelled)]);
        assert_eq!(o.status.code(), Some(exit::INPUT_ERROR), "{spelled:?}");
        assert!(o.stdout.is_empty(), "{spelled:?}");
        let err = String::from_utf8_lossy(&o.stderr);
        let want = if spelled.is_empty() {
            "the entry path is empty"
        } else {
            "this spelling requires a directory"
        };
        assert!(err.contains(want), "{spelled:?}: {err}");
    }
    // Legitimate dot components still name the file, relative and absolute, with an implicit or explicit root.
    for spelled in ["./main.pr", "././main.pr"] {
        let o = pura_in(&app, &[std::ffi::OsStr::new(spelled)]);
        assert_eq!(
            o.stdout,
            b"1\n",
            "{spelled:?}: {}",
            String::from_utf8_lossy(&o.stderr)
        );
    }
    let abs = app.join("main.pr");
    let o = pura_in(&t.0, &[abs.as_os_str()]);
    assert_eq!(o.stdout, b"1\n");
    let o = pura_in(
        &t.0,
        &[
            std::ffi::OsStr::new("app/./main.pr"),
            std::ffi::OsStr::new("--package-root"),
            std::ffi::OsStr::new("."),
        ],
    );
    assert_eq!(o.stdout, b"1\n", "{}", String::from_utf8_lossy(&o.stderr));
    let slash = format!("{}/", abs.display());
    let o = pura_in(&t.0, &[std::ffi::OsStr::new(&slash)]);
    assert_eq!(o.status.code(), Some(exit::INPUT_ERROR));
}

#[test]
fn an_entry_without_the_module_extension_has_no_importable_location() {
    // The entry file `main` is not `main.pr`: `import main` names the separate module file `main.pr`.
    let t = Tree::new(&[
        ("main", "import x\nfn main() {\n    print(x.k())\n}\n"),
        (
            "x.pr",
            "import main\npub fn k() -> Int {\n    return main.z()\n}\n",
        ),
        ("main.pr", "pub fn z() -> Int {\n    return 3\n}\n"),
    ]);
    assert_eq!(ok(&run(&t, "main")), "3\n");
    // The genuine self-import is still refused when the entry is `main.pr`.
    let t = Tree::new(&[
        ("main.pr", "import x\nfn main() {\n    print(1)\n}\n"),
        (
            "x.pr",
            "import main\npub fn k() -> Int {\n    return 1\n}\n",
        ),
    ]);
    let r = run(&t, "main.pr");
    assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
    assert!(r.err.contains("M0012"), "{}", r.err);
    // A legacy entry name (not a module file name) runs and is not importable either.
    let t = Tree::new(&[("hello-world.pr", "fn main() {\n    print(5)\n}\n")]);
    assert_eq!(ok(&run(&t, "hello-world.pr")), "5\n");
}

#[test]
fn invalid_library_aliases_are_rejected_before_their_roots_are_opened() {
    // An alias the resolver rejects (reserved, invalid, repeated) is `module:M0010` even when its directory does not
    // exist: the directory is never opened. A valid alias with a missing directory is an input error.
    let t = Tree::new(&[
        ("main.pr", "fn main() {\n    print(1)\n}\n"),
        ("lib/k.pr", ""),
    ]);
    let lib = t.path("lib");
    for roots in [
        vec![("std", "/nonexistent-root")],
        vec![("Bad", "/nonexistent-root")],
        vec![("ok", lib.as_str()), ("ok", "/nonexistent-root")],
    ] {
        let r = run_args(&RunArgs {
            path: t.path("main.pr").into(),
            package_root: None,
            roots: roots
                .iter()
                .map(|(a, d)| ((*a).to_string(), PathBuf::from(d)))
                .collect(),
        });
        assert_eq!(r.code, exit::COMPILE_ERROR, "{roots:?}: {}", r.err);
        assert!(r.err.contains("M0010"), "{roots:?}: {}", r.err);
        assert!(!r.err.contains("nonexistent"), "{roots:?}: {}", r.err);
    }
    let r = run_args(&RunArgs {
        path: t.path("main.pr").into(),
        package_root: None,
        roots: vec![("ok".to_string(), PathBuf::from("/nonexistent-root"))],
    });
    assert_eq!(r.code, exit::INPUT_ERROR, "{}", r.err);
}

#[test]
fn a_rejected_import_path_reads_no_file_through_the_cli() {
    // `a/b.pr` is not valid UTF-8: reading it would add `module:M0006`. Each malformed spelling reports only S0017.
    let t = Tree::new(&[("main.pr", "")]);
    fs::create_dir(t.0.join("a")).expect("dir");
    fs::write(t.0.join("a/b.pr"), [0xff, 0xfe]).expect("write");
    for src in [
        "import a . b\nfn main() {\n    print(1)\n}\n",
        "from a . b import x\nfn main() {\n    print(1)\n}\n",
        "import a.\nb\nfn main() {\n    print(1)\n}\n",
    ] {
        fs::write(t.0.join("main.pr"), src).expect("write");
        let r = run(&t, "main.pr");
        assert_eq!(r.code, exit::COMPILE_ERROR, "{src:?}");
        assert!(r.err.contains("S0017"), "{src:?}: {}", r.err);
        assert!(
            !r.err.contains("M0006") && !r.err.contains("M0001"),
            "{src:?}: {}",
            r.err
        );
    }
    // Control: the joined spelling does read the trap.
    fs::write(t.0.join("main.pr"), "import a.b\nfn main() {}\n").expect("write");
    let r = run(&t, "main.pr");
    assert!(r.err.contains("M0006"), "{}", r.err);
}

#[test]
fn a_rejected_root_configuration_opens_no_library_root() {
    // A repeated alias whose directories do not exist is the configuration error (M0010), not a failure to open the
    // first one; and 300 roots (more packages than the resolver accepts) under a descriptor limit of 64 are refused as
    // configuration before any root is opened — opening them would exhaust the descriptors first.
    let t = Tree::new(&[
        ("main.pr", "fn main() {\n    print(1)\n}\n"),
        ("lib/k.pr", ""),
    ]);
    let r = run_args(&RunArgs {
        path: t.path("main.pr").into(),
        package_root: None,
        roots: vec![
            ("x".to_string(), PathBuf::from("/nonexistent-root")),
            ("x".to_string(), PathBuf::from("/nonexistent-root")),
        ],
    });
    assert_eq!(r.code, exit::COMPILE_ERROR, "{}", r.err);
    assert!(r.err.contains("M0010"), "{}", r.err);
    assert!(!r.err.contains("No such file"), "{}", r.err);
    let mut cmd = format!(
        "ulimit -n 64; exec '{}' run '{}'",
        env!("CARGO_BIN_EXE_pura"),
        t.path("main.pr")
    );
    for k in 0..300 {
        cmd.push_str(&format!(" --root a{k}='{}'", t.path("lib")));
    }
    let o = std::process::Command::new("bash")
        .args(["-c", &cmd])
        .output()
        .expect("spawn");
    let err = String::from_utf8_lossy(&o.stderr);
    assert_eq!(o.status.code(), Some(exit::COMPILE_ERROR), "{err}");
    assert!(
        err.contains("M0010") && err.contains("packages exceed"),
        "{err}"
    );
    assert!(!err.contains("Too many open files"), "{err}");
    // Control: the same 300 roots under the same descriptor limit, but only 100 of them (a valid configuration), are
    // opened and the program runs.
    let mut cmd = format!(
        "ulimit -n 256; exec '{}' run '{}'",
        env!("CARGO_BIN_EXE_pura"),
        t.path("main.pr")
    );
    for k in 0..100 {
        cmd.push_str(&format!(" --root a{k}='{}'", t.path("lib")));
    }
    let o = std::process::Command::new("bash")
        .args(["-c", &cmd])
        .output()
        .expect("spawn");
    assert_eq!(o.stdout, b"1\n", "{}", String::from_utf8_lossy(&o.stderr));
}
