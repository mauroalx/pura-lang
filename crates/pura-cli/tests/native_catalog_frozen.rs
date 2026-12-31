//! The frozen native catalog: every bytecode-visible fact about the natives — index, name, identity (catalog name and
//! contract version), contract, parameter types, parametric signature, handle types and their identities — of the
//! four hosts (language and conformance catalogs, each with and without the collection natives), the compiler's
//! registries, the catalog semantic analysis types calls against, and the native index the compiler emits for each
//! collection member and each language native, as one text. A native index and a contract version are bytecode
//! identifiers, so this text may change only together with a bytecode format or contract decision.

use pura_bytecode::{BytecodeModule, Instr, NativeRegistry};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::{analyze_with_options, AnalysisOptions};
use pura_vm::NativeHost;

fn registry_lines(
    out: &mut String,
    label: &str,
    reg: &NativeRegistry,
    name: &dyn Fn(usize) -> String,
) {
    out.push_str(&format!(
        "{label} len={} handles={}\n",
        reg.len(),
        reg.handle_type_count()
    ));
    // The identity (catalog name and contract version) is frozen with the contract: changing a native's or a handle
    // type's contract version is an explicit change of this text.
    let id = |c: Option<&pura_bytecode::ContractId>| {
        c.map_or_else(|| "-".to_string(), ToString::to_string)
    };
    for i in 0..reg.len() {
        out.push_str(&format!(
            "{label} {i} name={} id={} sig={:?} params={:?} psig={:?}\n",
            name(i),
            id(reg.identity(i)),
            reg.get(i),
            reg.param_types(i),
            reg.param_sig(i)
        ));
    }
    for h in 0..reg.handle_type_count() {
        out.push_str(&format!(
            "{label} handle {h} id={} {:?}\n",
            id(reg.handle_identity(h as u16)),
            reg.handle_type(h as u16)
        ));
    }
    for v in 0..reg.value_type_count() {
        out.push_str(&format!(
            "{label} value {v} id={} caps={:?}\n",
            id(reg.value_type_identity(v as u16)),
            reg.value_type_caps(v as u16)
        ));
    }
}

fn host_lines(out: &mut String, label: &str, host: &NativeHost) {
    let reg = host.registry();
    assert_eq!(reg.len(), host.len());
    registry_lines(out, label, &reg, &|i| {
        host.name(i)
            .expect("every host entry has a name")
            .to_string()
    });
    for id in 0..reg.handle_type_count() {
        assert_eq!(
            host.handle_type(id as u16).as_ref(),
            reg.handle_type(id as u16)
        );
    }
}

fn compile(src: &str, conformance: bool) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze_with_options(
        &parsed.program,
        usize::MAX,
        AnalysisOptions {
            conformance_catalog: conformance,
        },
    );
    assert!(
        !a.diagnostics.has_errors(),
        "analysis of {src}: {:?}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    // The snapshot records the generic native-call emission (every member call a native call with its index); the
    // proven collection key operations (`CollKey`, format v10) are lowered generically here so the emitted indices
    // stay comparable line by line. `CollKey` lowering has its own tests (pura-vm `coll_key_tests`).
    pura_compile::set_coll_key_for_tests(false);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    pura_compile::set_coll_key_for_tests(true);
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

/// The native indices of every native call instruction of `main`, in code order (`T` marks a typed call).
fn emitted(src: &str, conformance: bool) -> String {
    let m = compile(src, conformance);
    let main = m.functions.iter().find(|f| f.name == "main").expect("main");
    let mut v = Vec::new();
    for i in &main.code {
        match i {
            Instr::CallNative { native, .. } => v.push(format!("{}", native.0)),
            Instr::CallNativeT { native, .. } => v.push(format!("T{}", native.0)),
            _ => {}
        }
    }
    v.join(",")
}

const SITES: &[(&str, &str)] = &[
    ("print", "print(1)"),
    ("error", "let e = error(\"x\")"),
    ("error_message", "let s = error_message(error(\"x\"))"),
    (
        "error_secondary_count",
        "let n = error_secondary_count(error(\"x\"))",
    ),
    (
        "error_secondary",
        "let o = error_secondary(error(\"x\"), 0)",
    ),
    (
        "error_omitted_count",
        "let n = error_omitted_count(error(\"x\"))",
    ),
    ("List.push", "let xs: List<Int> = []\n xs.push(1)"),
    (
        "List.remove",
        "let xs: List<Int> = []\n let r = xs.remove(0)",
    ),
    ("List.get", "let xs: List<Int> = []\n let r = xs.get(0)"),
    (
        "List.is_empty",
        "let xs: List<Int> = []\n let r = xs.is_empty()",
    ),
    ("List.clear", "let xs: List<Int> = []\n xs.clear()"),
    ("List.clone", "let xs: List<Int> = []\n let r = xs.clone()"),
    ("Map.get", "let m: Map<Int, Int> = [:]\n let r = m.get(1)"),
    (
        "Map.insert",
        "let m: Map<Int, Int> = [:]\n let r = m.insert(1, 2)",
    ),
    (
        "Map.remove",
        "let m: Map<Int, Int> = [:]\n let r = m.remove(1)",
    ),
    (
        "Map.contains_key",
        "let m: Map<Int, Int> = [:]\n let r = m.contains_key(1)",
    ),
    (
        "Map.is_empty",
        "let m: Map<Int, Int> = [:]\n let r = m.is_empty()",
    ),
    ("Map.clear", "let m: Map<Int, Int> = [:]\n m.clear()"),
    (
        "Map.clone",
        "let m: Map<Int, Int> = [:]\n let r = m.clone()",
    ),
    (
        "Set.insert",
        "let s: Set<Int> = Set::of()\n let r = s.insert(1)",
    ),
    (
        "Set.remove",
        "let s: Set<Int> = Set::of()\n let r = s.remove(1)",
    ),
    (
        "Set.contains",
        "let s: Set<Int> = Set::of()\n let r = s.contains(1)",
    ),
    (
        "Set.from",
        "let xs: List<Int> = []\n let s: Set<Int> = Set::from(xs)",
    ),
    (
        "Set.is_empty",
        "let s: Set<Int> = Set::of()\n let r = s.is_empty()",
    ),
    ("Set.clear", "let s: Set<Int> = Set::of()\n s.clear()"),
    (
        "Set.clone",
        "let s: Set<Int> = Set::of()\n let r = s.clone()",
    ),
];

/// The sites of the test-only free natives of the conformance catalog (composite results use the typed call).
const CONFORMANCE_SITES: &[(&str, &str)] = &[
    ("test_split", "let p = test_split(\"a,b\")"),
    ("test_lookup", "let r = test_lookup(\"k=v\", \"k\")"),
    ("test_half", "let h = test_half(1.0)"),
    ("test_glob", "let g = test_glob(\"a,b\")"),
    ("test_path", "let p = test_path(\"a\")"),
    ("test_path_text", "let t = test_path_text(test_path(\"a\"))"),
    ("test_tag", "let t = test_tag(\"a\")"),
];

fn site_lines(out: &mut String, label: &str, conformance: bool) {
    let extra: &[(&str, &str)] = if conformance { CONFORMANCE_SITES } else { &[] };
    for (what, body) in SITES.iter().chain(extra) {
        let src = format!("fn main() {{\n {body}\n}}\n");
        out.push_str(&format!(
            "{label} site {what} -> {}\n",
            emitted(&src, conformance)
        ));
    }
}

// The free natives semantic analysis resolves by name, in the notation of the frozen text (independent of any
// layer's own types): the free functions of the language catalog and its handle types.

fn leaf(catalog: pura_natives::Catalog, l: pura_natives::Leaf) -> String {
    use pura_natives::Leaf as L;
    match l {
        L::Int => "Int".into(),
        L::Float => "Float".into(),
        L::Bool => "Bool".into(),
        L::Str => "String".into(),
        L::Unit => "Unit".into(),
        L::Error => "Error".into(),
        L::Handle(h) => format!(
            "Handle({})",
            catalog.handle_id(h).expect("a handle type of the catalog")
        ),
        L::Value(v) => format!(
            "Opaque({})",
            catalog
                .value_type_id(v)
                .expect("a value type of the catalog")
        ),
    }
}

fn shape(catalog: pura_natives::Catalog, s: &pura_natives::Shape) -> String {
    use pura_natives::Shape as S;
    match s {
        S::Leaf(l) => leaf(catalog, *l),
        S::Param(i) => format!("T{i}"),
        S::Coll(c, args) => format!(
            "{}<{}>",
            c.name(),
            args.iter()
                .map(|a| shape(catalog, a))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        S::Option(a) => format!("Option<{}>", shape(catalog, a)),
        S::Result(a, b) => format!("Result<{}, {}>", shape(catalog, a), shape(catalog, b)),
    }
}

fn sema_lines(out: &mut String, label: &str, conformance: bool) {
    use pura_natives::{Bound, CallForm, Catalog, Group};
    let catalog = Catalog::language(conformance);
    for (i, n) in catalog.functions().enumerate() {
        assert_eq!(
            catalog.index_of(n),
            Some(i as u32),
            "free natives come first"
        );
        let sig = n.signature();
        assert!(
            sig.tparams.is_empty(),
            "a free native has no type parameter"
        );
        let params: Vec<String> = sig.params.iter().map(|p| shape(catalog, p)).collect();
        out.push_str(&format!(
            "{label} {i} {}@{} ({}{}) -> {} form={} conformance_only={}\n",
            n.name(),
            n.contract_version(),
            params.join(", "),
            if sig.rest == Some(Bound::Printable) {
                "..printable"
            } else {
                ""
            },
            shape(catalog, &sig.ret),
            match sig.call_form() {
                CallForm::Plain => "plain",
                CallForm::Typed => "typed",
            },
            matches!(
                n.def().group,
                Group::TestResources | Group::TestKernels | Group::TestShapes
            )
        ));
    }
    for (id, h) in catalog.handle_types().enumerate() {
        let d = h.def();
        out.push_str(&format!(
            "{label} handle {id} {}@{} disposer={} fallible={}\n",
            d.name,
            d.contract_version,
            d.disposer.name(),
            d.fallible
        ));
    }
    for (id, v) in catalog.value_types().enumerate() {
        let d = v.def();
        out.push_str(&format!(
            "{label} value {id} {}@{} caps={}\n",
            d.name,
            d.contract_version,
            d.caps.bits()
        ));
    }
}

fn render() -> String {
    let mut out = String::new();
    host_lines(&mut out, "host.standard", &NativeHost::standard());
    host_lines(
        &mut out,
        "host.standard+collections",
        &NativeHost::standard().with_collections(),
    );
    host_lines(&mut out, "host.conformance", &NativeHost::conformance());
    host_lines(
        &mut out,
        "host.conformance+collections",
        &NativeHost::conformance().with_collections(),
    );
    host_lines(&mut out, "host.print", &NativeHost::with_print());
    host_lines(&mut out, "host.empty", &NativeHost::new());
    host_lines(
        &mut out,
        "host.print+collections",
        &NativeHost::with_print().with_collections(),
    );
    host_lines(
        &mut out,
        "host.empty+collections",
        &NativeHost::new().with_collections(),
    );
    registry_lines(
        &mut out,
        "compile.standard",
        &pura_compile::native_registry(false),
        &|_| "-".to_string(),
    );
    registry_lines(
        &mut out,
        "compile.conformance",
        &pura_compile::native_registry(true),
        &|_| "-".to_string(),
    );
    sema_lines(&mut out, "sema.standard", false);
    sema_lines(&mut out, "sema.conformance", true);
    site_lines(&mut out, "emit.standard", false);
    site_lines(&mut out, "emit.conformance", true);
    out
}

/// The text recorded from an earlier tree (by this file's `render`, with that tree's own catalog in place of
/// `sema_lines`' source): the hosts, the compiler's registries, the free natives and the emitted indices are
/// unchanged, line by line.
#[test]
fn the_native_catalog_is_the_frozen_one() {
    let frozen = include_str!("data/native_catalog.snapshot");
    let now = render();
    for (i, (a, b)) in frozen.lines().zip(now.lines()).enumerate() {
        assert_eq!(a, b, "line {}", i + 1);
    }
    assert_eq!(frozen.lines().count(), now.lines().count());
    assert_eq!(frozen, now);
    assert_eq!(frozen.lines().count(), 284);
}
