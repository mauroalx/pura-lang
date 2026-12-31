//! Opaque value types of the native catalog through the whole pipeline (conformance catalog; the types and their
//! natives are test-only): the analyser gives each value type exactly the capabilities the catalog declares and keeps
//! distinct types distinct; the verifier reads the capabilities from the host's registry and binds every value type a
//! module names to the registry by identity (bytecode v13 imports); the format carries the types and their imports.
//!
//! `TestPath` declares `Equatable` and `Printable`; `TestTag` declares nothing.

use pura_bytecode::{
    decode, encode, verify, BytecodeModule, CapabilityBits, ContractId, DecodeError, Imports,
    Instr, NativeRegistry, VerifyError,
};
use pura_compile::{evaluate_consts, lower_module};
use pura_natives::{Catalog, Native, ValueType};
use pura_parser::parse_source;
use pura_sema::{analyze_with_options, codes, AnalysisOptions};
use pura_vm::{run, Limits};

fn codes_of(src: &str, conformance: bool) -> Vec<String> {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze_with_options(
        &parsed.program,
        usize::MAX,
        AnalysisOptions {
            conformance_catalog: conformance,
        },
    );
    a.diagnostics
        .semantic_ids()
        .into_iter()
        .map(|c| c.to_string())
        .collect()
}

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    let a = analyze_with_options(
        &parsed.program,
        usize::MAX,
        AnalysisOptions {
            conformance_catalog: true,
        },
    );
    assert!(
        !a.diagnostics.has_errors(),
        "analysis: {src}: {:?}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

fn reg() -> NativeRegistry {
    pura_cli::native_host(true)
        .expect("the driver provides every kernel")
        .registry()
}

fn idx(n: Native) -> u32 {
    Catalog::language(true)
        .index_of(n)
        .expect("a conformance native")
}

fn vid(v: ValueType) -> u16 {
    Catalog::language(true)
        .value_type_id(v)
        .expect("a conformance value type")
}

fn sem(code: &str) -> String {
    format!("semantic:{code}")
}

/// Every module-level use of an undeclared capability, and every confusion of two opaque types or of an opaque type
/// with a primitive, is refused by the analyser; the declared ones are accepted.
#[test]
fn capabilities_are_the_declared_ones_and_types_stay_distinct() {
    let ok = "fn main() {\n let a = test_path(\"x\")\n let b: TestPath = test_path(\"y\")\n print(a == b, a != b)\n print(a)\n let ps: List<TestPath> = [a]\n print(ps)\n let t: TestTag = test_tag(\"t\")\n let ts: List<TestTag> = [t]\n}\n";
    assert!(codes_of(ok, true).is_empty(), "{:?}", codes_of(ok, true));
    let refused = [
        // `TestTag` declares neither equality nor printing.
        "let t = test_tag(\"a\")\n let u = test_tag(\"b\")\n let e = t == u",
        "print(test_tag(\"a\"))",
        "let ts: List<TestTag> = [test_tag(\"a\")]\n print(ts)",
        // Neither type is hashable or ordered.
        "let s: Set<TestPath> = Set::of()",
        "let m: Map<TestPath, Int> = [:]",
        "let e = test_path(\"a\") < test_path(\"b\")",
        // Opaque A where B is expected, and opaque where a primitive is expected (and the reverse).
        "let s = test_path_text(test_tag(\"a\"))",
        "let s = test_path_text(\"a\")",
        "let p: TestPath = test_tag(\"a\")",
        "let s: String = test_path(\"a\")",
        "let e = test_path(\"a\") == test_tag(\"a\")",
    ];
    for body in refused {
        let src = format!("fn main() {{\n {body}\n}}\n");
        let c = codes_of(&src, true);
        assert!(!c.is_empty(), "accepted: {src}");
    }
    assert_eq!(
        codes_of(
            "fn main() {\n let s = test_path_text(test_tag(\"a\"))\n}\n",
            true
        ),
        [sem(codes::ARG_TYPE)]
    );
    // A generic function bounded by a capability the type does not declare.
    let generic = "fn same<T: Equatable>(a: T, b: T) -> Bool {\n return a == b\n}\nfn main() {\n print(same(test_path(\"a\"), test_path(\"a\")))\n let e = same(test_tag(\"a\"), test_tag(\"a\"))\n}\n";
    assert_eq!(
        codes_of(generic, true).len(),
        1,
        "{:?}",
        codes_of(generic, true)
    );
    // The types are not in the language catalog.
    let unknown = codes_of("fn f(p: TestPath) {\n}\nfn main() {\n}\n", false);
    assert!(
        !unknown.is_empty() && unknown.iter().all(|c| *c == sem(codes::UNKNOWN_TYPE)),
        "{unknown:?}"
    );
}

/// A legitimate module verifies and runs; its imports bind the opaque types it names by identity.
#[test]
fn a_legitimate_module_imports_its_value_types_and_runs() {
    let src = "fn main() {\n match test_glob(\"a,b\") {\n  Result::Ok(ps) => print(ps),\n  Result::Err(e) => print(error_message(e)),\n }\n print(test_path(\"x\") == test_path(\"x\"))\n}\n";
    let m = compile(src);
    let names: Vec<String> = m
        .imports
        .value_types
        .iter()
        .map(|i| format!("{}:{}", i.ty, i.id))
        .collect();
    assert_eq!(names, [format!("{}:TestPath@1", vid(ValueType::TestPath))]);
    let host = pura_cli::native_host(true).expect("the driver provides every kernel");
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut out = Vec::new();
    run(&v, &host, &mut out, &Limits::default()).expect("runs");
    assert_eq!(String::from_utf8(out).unwrap(), "[\"a\", \"b\"]\ntrue\n");
}

const PROBE: &str = "fn main() {\n print(\"start\")\n let p = test_path(\"x\")\n print(p)\n}\n";

/// The identity controls of the value-type imports: an altered name or contract version, an import missing for a
/// named type, an id the registry does not have, a reordered list, and a registry whose type of the same capabilities
/// is another type are each refused by verification (so no instruction of the module runs: a module that does not
/// verify is never executed).
#[test]
fn value_type_identities_are_bound_before_execution() {
    let good = compile(PROBE);
    let reg = reg();
    assert!(verify(&good, &reg).is_ok());
    let path = vid(ValueType::TestPath);
    assert_eq!(good.imports.value_types.len(), 1);

    let mut renamed = good.clone();
    renamed.imports.value_types[0].id = ContractId::new("TestTag", 1);
    assert_eq!(
        verify(&renamed, &reg).err(),
        Some(VerifyError::ValueTypeIdentityMismatch {
            ty: path,
            expected: ContractId::new("TestTag", 1),
            found: ContractId::new("TestPath", 1),
        })
    );
    let mut bumped = good.clone();
    bumped.imports.value_types[0].id = ContractId::new("TestPath", 2);
    assert!(matches!(
        verify(&bumped, &reg),
        Err(VerifyError::ValueTypeIdentityMismatch { ty, .. }) if ty == path
    ));
    // The imported native's contract names the type: dropping the import is refused.
    let mut missing = good.clone();
    missing.imports.value_types.clear();
    assert_eq!(
        verify(&missing, &reg).err(),
        Some(VerifyError::ValueTypeNotImported { ty: path })
    );
    let mut unbound = good.clone();
    unbound.imports.value_types[0].ty = 7;
    assert_eq!(
        verify(&unbound, &reg).err(),
        Some(VerifyError::ValueTypeImportUnbound { ty: 7 })
    );
    // Two imports out of order (the second type imported too).
    let mut reordered = good.clone();
    reordered.imports.value_types.insert(
        0,
        pura_bytecode::ValueTypeImport {
            ty: vid(ValueType::TestTag),
            id: ContractId::new("TestTag", 1),
        },
    );
    assert!(matches!(
        verify(&reordered, &reg),
        Err(VerifyError::ImportsMalformed { .. })
    ));
    // A registry whose value type at that id has the same capabilities but another identity.
    let caps = reg.value_type_caps_all().to_vec();
    let mut ids: Vec<ContractId> = (0..reg.value_type_count())
        .map(|i| reg.value_type_identity(i as u16).unwrap().clone())
        .collect();
    ids[usize::from(path)] = ContractId::new("OtherPath", 1);
    let other = reg.clone().with_value_types(caps, ids);
    assert_ne!(other, reg);
    assert!(matches!(
        verify(&good, &other),
        Err(VerifyError::ValueTypeIdentityMismatch { ty, .. }) if ty == path
    ));
}

/// A module's own type positions are bound too: a function parameter of an opaque value type that no native of the
/// module names must still be imported.
#[test]
fn a_value_type_named_only_in_a_signature_must_be_imported() {
    let good = compile("fn keep(t: TestTag) -> TestTag {\n return t\n}\nfn main() {\n}\n");
    let reg = reg();
    assert!(verify(&good, &reg).is_ok(), "{:?}", verify(&good, &reg));
    let tag = vid(ValueType::TestTag);
    assert_eq!(good.imports.value_types.len(), 1);
    let mut missing = good.clone();
    missing.imports.value_types.clear();
    assert_eq!(
        verify(&missing, &reg).err(),
        Some(VerifyError::ValueTypeNotImported { ty: tag })
    );
}

/// The verifier reads capabilities from the registry: a module that compares or prints `TestTag` values (built from a
/// legitimate module by calling `test_tag` where it called `test_path`, imports recomputed as the compiler would) is
/// refused; so is passing a `TestTag` where `TestPath` is declared.
#[test]
fn undeclared_capabilities_and_type_confusions_are_refused_by_the_verifier() {
    let reg = reg();
    let retarget = |src: &str| {
        let mut m = compile(src);
        for f in &mut m.functions {
            for i in &mut f.code {
                if let Instr::CallNative { native, .. } = i {
                    if native.0 == idx(Native::TestPathOf) {
                        native.0 = idx(Native::TestTagOf);
                    }
                }
            }
        }
        m.imports = Imports::required(&m, &reg).expect("imports");
        m
    };
    let eq =
        "fn main() {\n let a = test_path(\"x\")\n let b = test_path(\"y\")\n print(a == b)\n}\n";
    assert!(verify(&compile(eq), &reg).is_ok());
    assert!(matches!(
        verify(&retarget(eq), &reg),
        Err(VerifyError::CapabilityNotAvailable { what: "ValueEq" })
    ));
    let pr = "fn main() {\n print(test_path(\"x\"))\n}\n";
    assert!(verify(&compile(pr), &reg).is_ok());
    assert!(matches!(
        verify(&retarget(pr), &reg),
        Err(VerifyError::CapabilityNotAvailable { .. })
    ));
    // Opaque A where B is declared: `test_path_text` receives a `TestTag`. The static type of a native argument is the
    // native's run-time contract for concrete types; the verifier records the obligation and the VM refuses it.
    let conf = "fn main() {\n print(test_path_text(test_path(\"x\")))\n}\n";
    let confused = retarget(conf);
    let host = pura_cli::native_host(true).expect("the driver provides every kernel");
    let v = verify(&confused, &reg)
        .expect("argument types of concrete values are a run-time obligation");
    let mut out = Vec::new();
    let r = run(&v, &host, &mut out, &Limits::default());
    assert!(r.is_err(), "{r:?}");
    assert!(out.is_empty());
}

/// A registry declaring a capability the VM does not implement for opaque values (hashing, ordering) is refused before
/// any module is examined; equality and printing can be declared.
#[test]
fn a_registry_declaring_an_unsupported_capability_is_refused() {
    let reg = reg();
    let ids: Vec<ContractId> = (0..reg.value_type_count())
        .map(|i| reg.value_type_identity(i as u16).unwrap().clone())
        .collect();
    let good = compile(PROBE);
    for (bit, ok) in [
        (CapabilityBits::EQUATABLE, true),
        (CapabilityBits::PRINTABLE, true),
        (CapabilityBits::HASHABLE, false),
        (CapabilityBits::COMPARABLE, false),
    ] {
        let caps = vec![bit; reg.value_type_count()];
        let r = reg.clone().with_value_types(caps, ids.clone());
        let res = verify(&good, &r);
        if ok {
            assert!(
                !matches!(res, Err(VerifyError::NativeCatalogMalformed { .. })),
                "{bit:?}: {res:?}"
            );
        } else {
            assert!(
                matches!(res, Err(VerifyError::NativeCatalogMalformed { .. })),
                "{bit:?}: {res:?}"
            );
        }
    }
    // Mismatched identity and capability lists.
    let r = reg.clone().with_value_types(vec![], ids);
    assert!(matches!(
        verify(&good, &r),
        Err(VerifyError::NativeCatalogMalformed { .. })
    ));
}

/// The format carries opaque value types and their imports: a module round-trips byte for byte; an import kind byte
/// other than 0/1 and a handle-type import after a value-type import are refused by the decoder.
#[test]
fn value_types_and_their_imports_round_trip_through_the_format() {
    let m = compile("fn keep(t: TestTag) -> TestTag {\n return t\n}\nfn main() {\n let g = test_glob(\"a\")\n}\n");
    assert_eq!(m.imports.value_types.len(), 2);
    let bytes = encode(&m).expect("encodes");
    let back = decode(&bytes).expect("decodes");
    assert_eq!(back.imports, m.imports);
    assert_eq!(back.functions[0].params_ty, m.functions[0].params_ty);
    assert_eq!(encode(&back).unwrap(), bytes);
    // Locate the first type-import entry: its kind byte precedes the `u16` id and the name length.
    let name = b"TestPath";
    let at = bytes
        .windows(name.len())
        .position(|w| w == name)
        .expect("the import name is in the bytes");
    // kind (1) + id (2) + name length (u32, 4) precede the name.
    let kind_at = at - 4 - 2 - 1;
    assert_eq!(bytes[kind_at], 1, "a value-type import");
    let mut bad = bytes.clone();
    bad[kind_at] = 2;
    assert_eq!(
        decode(&bad).err(),
        Some(DecodeError::MalformedImport { kind: 2 })
    );
    // A handle-type import after the value-type imports.
    let mut late = bytes.clone();
    late[kind_at + 7 + name.len() + 2] = 0;
    assert!(decode(&late).is_err());
}
