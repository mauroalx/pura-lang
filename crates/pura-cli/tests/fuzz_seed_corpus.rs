//! The format-v7 fuzz seed corpus (`examples/fuzz_seeds`) is generated deterministically from public
//! conformance programs, matches the tracked manifest, and exercises the v5 and v6 paths the bytecode fuzz
//! targets need: generic definitions, applied instances, open-type tables, call type arguments, the
//! value-polymorphic opcodes, verifier acceptance and rejection, and execution.

#[path = "../examples/fuzz_seeds/corpus.rs"]
mod corpus;
mod sha256;

use pura_bytecode::{decode, encode, verify, Instr, TypeRef};
use pura_vm::{run, Limits, NativeHost};

/// The `(digest, name)` entries of a `sha256sum`-format manifest.
fn manifest_entries(rel: &str) -> Vec<(String, String)> {
    let text = std::fs::read_to_string(corpus::repo_root().join(rel)).expect("manifest");
    text.lines()
        .map(|l| {
            let (hash, name) = l.split_once("  ").expect("`<sha256>  <name>` lines");
            (hash.to_string(), name.to_string())
        })
        .collect()
}

fn manifest_names(rel: &str) -> Vec<String> {
    let text = std::fs::read_to_string(corpus::repo_root().join(rel)).expect("manifest");
    text.lines()
        .map(|l| {
            let (hash, name) = l.split_once("  ").expect("`<sha256>  <name>` lines");
            assert_eq!(hash.len(), 64, "{l}");
            assert!(hash.bytes().all(|b| b.is_ascii_hexdigit()), "{l}");
            name.to_string()
        })
        .collect()
}

#[test]
fn the_test_sha256_matches_the_fips_180_4_examples() {
    assert_eq!(
        sha256::hex_digest(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256::hex_digest(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256::hex_digest(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    // The million-'a' vector (16,384 blocks; the length is a multiple of 64, so the padding takes a whole block).
    assert_eq!(
        sha256::hex_digest(&vec![b'a'; 1_000_000]),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
    // Padding boundaries (55 bytes: the length fits the same block; 56 and 63: an extra block; 64: a whole block),
    // pinned against independently computed digests (Python hashlib) of zero-filled inputs.
    for (n, want) in [
        (
            55,
            "02779466cdec163811d078815c633f21901413081449002f24aa3e80f0b88ef7",
        ),
        (
            56,
            "d4817aa5497628e7c77e6b606107042bbba3130888c5f47a375e6179be789fbb",
        ),
        (
            63,
            "c7723fa1e0127975e49e62e753db53924c1bd84b8ac1ac08df78d09270f3d971",
        ),
        (
            64,
            "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b",
        ),
    ] {
        assert_eq!(sha256::hex_digest(&vec![0u8; n]), want, "{n} zero bytes");
    }
}

#[test]
fn every_generated_seed_matches_its_manifest_digest() {
    // The manifest's digests, not only its names, are checked automatically: a lowering change that alters a seed's
    // bytes without regenerating the manifest fails here.
    let generated = corpus::generate().expect("every corpus program compiles");
    let manifest: std::collections::HashMap<String, String> =
        manifest_entries("fuzz/seeds/v8-corpus.sha256")
            .into_iter()
            .map(|(h, n)| (n, h))
            .collect();
    assert_eq!(generated.len(), manifest.len());
    for (name, bytes) in &generated {
        let want = manifest
            .get(name)
            .unwrap_or_else(|| panic!("{name} not in the manifest"));
        assert_eq!(
            &sha256::hex_digest(bytes),
            want,
            "{name}: regenerate fuzz/seeds/v8-corpus.sha256"
        );
    }
}

#[test]
fn corpus_generation_is_deterministic_and_matches_the_manifest() {
    let first = corpus::generate().expect("every corpus program compiles");
    let second = corpus::generate().expect("every corpus program compiles");
    assert_eq!(first, second, "byte-identical across generations");
    let names: Vec<String> = first.iter().map(|(n, _)| n.clone()).collect();
    let mut sorted = names.clone();
    sorted.sort();
    assert_eq!(
        sorted,
        manifest_names("fuzz/seeds/v8-corpus.sha256"),
        "manifest lists exactly the generated seeds"
    );
    assert_eq!(
        names.len(),
        corpus::PROGRAMS.len()
            + corpus::EXEC_PROGRAMS.len()
            + corpus::malformed().len()
            + corpus::collections().len()
    );
}

#[test]
fn corpus_exercises_the_v5_and_v6_paths() {
    let (mut generic_defs, mut applied, mut open_tables, mut targs) = (0, 0, 0, 0);
    let (mut value_eq, mut value_cmp, mut composite_eq, mut open_constructions) = (0, 0, 0, 0);
    let (mut verified, mut ran, mut rejected) = (0, 0, 0);
    let (mut make_func, mut call_indirect, mut func_types) = (0, 0, 0);
    let (mut make_closure, mut get_capture, mut cell_ops, mut load_self) = (0, 0, 0, 0);
    let mut upval_close = 0;
    let (mut generic_bodies, mut open_value_targs, mut cell_slots) = (0, 0, 0);
    let (mut push_closure, mut push_dispose, mut cleanup_run, mut err_append) = (0, 0, 0, 0);
    let (mut run_ctx, mut intrinsic_defs, mut handle_leaves) = (0, 0, 0);
    let programs = corpus::generate()
        .unwrap()
        .into_iter()
        .filter(|(n, _)| n.starts_with("v8_"));
    for (name, bytes) in programs {
        let m = decode(&bytes).unwrap_or_else(|e| panic!("{name}: decode {e:?}"));
        assert_eq!(encode(&m).unwrap(), bytes, "{name}: re-encoding");
        generic_defs += m.type_defs.iter().filter(|d| d.n_params() > 0).count();
        intrinsic_defs += m
            .type_defs
            .iter()
            .filter(|d| {
                matches!(
                    d,
                    pura_bytecode::TypeDef::Enum {
                        intrinsic: Some(_),
                        ..
                    }
                )
            })
            .count();
        handle_leaves += m
            .closed
            .iter()
            .flat_map(|e| e.args())
            .filter(|a| matches!(a, pura_bytecode::ClosedArg::Prim(p) if p.is_handle()))
            .count();
        func_types += m.closed.iter().filter(|e| e.as_func().is_some()).count();
        applied += m
            .closed
            .iter()
            .filter_map(|e| e.as_instance())
            .filter(|e| !e.args.is_empty())
            .count();
        for f in &m.functions {
            open_tables += usize::from(!f.type_exprs.is_empty());
            generic_bodies += usize::from(
                f.kind == pura_bytecode::FunctionKind::ClosureBody && !f.generic_params.is_empty(),
            );
            cell_slots += f
                .captures
                .iter()
                .filter(|c| c.kind == pura_bytecode::CaptureKind::Cell)
                .count();
            for i in &f.code {
                match i {
                    Instr::Call { targs: t, .. } if !t.is_empty() => targs += 1,
                    Instr::MakeFunc { targs: t, .. }
                        if t.iter()
                            .any(|x| matches!(x, pura_bytecode::TypeExpr::Param(_))) =>
                    {
                        open_value_targs += 1;
                        make_func += 1;
                    }
                    Instr::MakeFunc { .. } => make_func += 1,
                    Instr::MakeClosure { .. } => make_closure += 1,
                    Instr::GetCapture { .. } => get_capture += 1,
                    // Format v9: the compiler emits the open-upvalue forms for captured `var`s (the cell forms stay
                    // in the instruction set and are covered by hand-written modules).
                    Instr::CellNew { .. }
                    | Instr::CellGet { .. }
                    | Instr::CellSet { .. }
                    | Instr::UpvalOpen { .. }
                    | Instr::GetUpval { .. }
                    | Instr::SetUpval { .. } => cell_ops += 1,
                    Instr::UpvalClose { .. } => upval_close += 1,
                    Instr::LoadSelf { .. } => load_self += 1,
                    Instr::CleanupPushClosure { .. } => push_closure += 1,
                    Instr::CleanupPushDispose { .. } => push_dispose += 1,
                    Instr::CleanupRun { ctx, .. } => {
                        cleanup_run += 1;
                        run_ctx += usize::from(ctx.is_some());
                    }
                    Instr::ErrAppend { .. } => err_append += 1,
                    Instr::CallIndirect { .. } => call_indirect += 1,
                    Instr::ValueEq { .. } => value_eq += 1,
                    Instr::ValueCmp { .. } => value_cmp += 1,
                    Instr::CompositeEq { .. } => composite_eq += 1,
                    Instr::NewRecord {
                        ty: TypeRef::Open(_),
                        ..
                    }
                    | Instr::NewEnum {
                        ty: TypeRef::Open(_),
                        ..
                    } => open_constructions += 1,
                    _ => {}
                }
            }
        }
        // The conformance catalog extends the language catalog (same identities for the shared natives), so every
        // seed verifies and runs on the conformance host.
        let host = NativeHost::conformance();
        let reg = host.registry();
        match verify(&m, &reg) {
            Err(e) => {
                assert_eq!(name, "v8_generic_prohibited_growth.bc", "{name}: {e}");
                rejected += 1;
            }
            Ok(v) => {
                verified += 1;
                match run(&v, &host, &mut std::io::sink(), &Limits::default()) {
                    Ok(_) => ran += 1,
                    Err(e) => panic!("{name}: run {e}"),
                }
            }
        }
    }
    for (what, n) in [
        ("generic definitions", generic_defs),
        ("applied instances", applied),
        ("open-type tables", open_tables),
        ("calls with type arguments", targs),
        ("ValueEq", value_eq),
        ("ValueCmp", value_cmp),
        ("CompositeEq", composite_eq),
        ("open constructions", open_constructions),
        ("MakeFunc", make_func),
        ("CallIndirect", call_indirect),
        ("closed function types", func_types),
        ("CleanupPushClosure", push_closure),
        ("CleanupPushDispose", push_dispose),
        ("CleanupRun", cleanup_run),
        ("CleanupRun with a context", run_ctx),
        ("ErrAppend", err_append),
        ("intrinsic definitions", intrinsic_defs),
        ("handle leaves", handle_leaves),
        ("MakeClosure", make_closure),
        ("GetCapture", get_capture),
        ("cell or upvalue operations", cell_ops),
        (
            "UpvalClose (a captured binding declared in a loop)",
            upval_close,
        ),
        ("cell capture slots", cell_slots),
        ("LoadSelf", load_self),
        ("generic closure bodies", generic_bodies),
        ("function values with open type arguments", open_value_targs),
    ] {
        assert!(n > 0, "the corpus has no {what}");
    }
    assert_eq!((verified, ran, rejected), (41, 41, 1));
}

/// Every malformed or boundary seed reaches the boundary it targets and is decided there for the intended
/// reason: the decoder's rejection, or — after decoding and an exact re-encoding — the verifier's verdict.
#[test]
fn malformed_seeds_are_rejected_for_the_intended_reason() {
    // The conformance catalog: the v6 families use its resource natives and handle types.
    let host = NativeHost::conformance();
    let reg = host.registry();
    let seeds = corpus::malformed();
    assert_eq!(seeds.len(), 33);
    for (name, bytes, expect) in seeds {
        match (decode(&bytes), expect) {
            (Err(e), corpus::Expect::Decode(want)) => {
                assert!(format!("{e:?}").starts_with(want), "{name}: {e:?}");
            }
            (Ok(m), corpus::Expect::Verify(want)) => {
                assert_eq!(encode(&m).unwrap(), bytes, "{name}: re-encoding");
                match verify(&m, &reg) {
                    Ok(_) => assert_eq!(want, "none", "{name}: accepted"),
                    Err(e) => assert!(format!("{e:?}").starts_with(want), "{name}: {e:?}"),
                }
            }
            (Ok(m), corpus::Expect::Run(want)) => {
                assert_eq!(encode(&m).unwrap(), bytes, "{name}: re-encoding");
                let v = verify(&m, &reg).unwrap_or_else(|e| panic!("{name}: verify {e:?}"));
                match run(&v, &host, &mut std::io::sink(), &Limits::default()) {
                    Ok(_) => panic!("{name}: admitted"),
                    Err(e) => assert!(format!("{e:?}").starts_with(want), "{name}: {e:?}"),
                }
            }
            (got, want) => panic!("{name}: {:?} for {want:?}", got.map(|_| "decoded")),
        }
    }
}

/// The historical generated corpora are retained as rejection seeds, stored as hex text (`<seed>.bc.hex`,
/// materialized with `xxd -r -p`; each original manifest lists the binary files): format v4 in
/// `fuzz/seeds/v4-rejection/`, format v5 (the program seeds) in `fuzz/seeds/v5-rejection/`, format v6 (the
/// program seeds) in `fuzz/seeds/v6-rejection/` and format v7 (the program seeds) in `fuzz/seeds/v7-rejection/`. The
/// active pipeline accepts only v8, so every one of them stops at the version check with the exact found version
/// (no earlier module is reinterpreted under v8).
fn assert_retained_seeds_rejected(dir: &str, manifest: &str, version: u16, count: usize) {
    let dir = corpus::repo_root().join(dir);
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .expect("retained rejection seeds")
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().to_string())
        .filter_map(|n| n.strip_suffix(".hex").map(str::to_string))
        .collect();
    names.sort();
    assert_eq!(names, manifest_names(manifest));
    let digests: std::collections::HashMap<String, String> = manifest_entries(manifest)
        .into_iter()
        .map(|(h, n)| (n, h))
        .collect();
    assert_eq!(names.len(), count);
    let header = [b'P', b'U', b'R', b'b', version as u8, (version >> 8) as u8];
    for n in &names {
        let text = std::fs::read_to_string(dir.join(format!("{n}.hex"))).unwrap();
        let hex: Vec<u8> = text.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
        assert_eq!(hex.len() % 2, 0, "{n}");
        let bytes: Vec<u8> = hex
            .chunks(2)
            .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).expect("hex digit"))
            .collect();
        assert_eq!(&bytes[..6], &header, "{n}: a format-v{version} header");
        assert_eq!(
            Some(&sha256::hex_digest(&bytes)),
            digests.get(n),
            "{n}: the retained bytes match the manifest digest"
        );
        assert_eq!(
            decode(&bytes).unwrap_err(),
            pura_bytecode::DecodeError::UnsupportedVersion {
                found: version,
                expected: pura_bytecode::BYTECODE_FORMAT_VERSION
            },
            "{n}"
        );
    }
}

#[test]
fn retained_v4_seeds_are_rejected_by_version() {
    assert_retained_seeds_rejected(
        "fuzz/seeds/v4-rejection",
        "fuzz/seeds/v4-rejection/v4-corpus.sha256",
        4,
        14,
    );
}

#[test]
fn retained_v6_seeds_are_rejected_by_version() {
    assert_retained_seeds_rejected(
        "fuzz/seeds/v6-rejection",
        "fuzz/seeds/v6-rejection/v6-corpus.sha256",
        6,
        42,
    );
}

#[test]
fn retained_v7_seeds_are_rejected_by_version() {
    assert_retained_seeds_rejected(
        "fuzz/seeds/v7-rejection",
        "fuzz/seeds/v7-rejection/v7-corpus.sha256",
        7,
        42,
    );
}

#[test]
fn retained_v5_seeds_are_rejected_by_version() {
    assert_retained_seeds_rejected(
        "fuzz/seeds/v5-rejection",
        "fuzz/seeds/v5-rejection/v5-corpus.sha256",
        5,
        28,
    );
}

/// Every collection seed (format v8) reaches its intended outcome on the conformance catalog extended with the
/// generic collection natives (the catalog of the decoder, verifier and execution fuzz targets): it runs to
/// completion, stops with its controlled error, or is rejected by the verifier or the decoder for its reason.
#[test]
fn collection_seeds_reach_their_intended_outcome() {
    let host = pura_cli::native_host(true).expect("the driver provides every kernel");
    let reg = host.registry();
    let seeds = corpus::collections();
    assert_eq!(seeds.len(), 14);
    for (name, bytes, expect) in seeds {
        match (decode(&bytes), expect) {
            (Err(e), corpus::CollExpect::Decode(want)) => {
                assert!(format!("{e:?}").starts_with(want), "{name}: {e:?}");
            }
            (Ok(m), corpus::CollExpect::Verify(want)) => {
                assert_eq!(encode(&m).unwrap(), bytes, "{name}: re-encoding");
                let e = verify(&m, &reg).expect_err(&name);
                assert!(format!("{e:?}").starts_with(want), "{name}: {e:?}");
            }
            (Ok(m), corpus::CollExpect::Ok) => {
                let v = verify(&m, &reg).unwrap_or_else(|e| panic!("{name}: verify {e:?}"));
                run(&v, &host, &mut std::io::sink(), &Limits::default())
                    .unwrap_or_else(|e| panic!("{name}: run {e:?}"));
            }
            (Ok(m), corpus::CollExpect::RunErr(want)) => {
                let v = verify(&m, &reg).unwrap_or_else(|e| panic!("{name}: verify {e:?}"));
                let e = run(&v, &host, &mut std::io::sink(), &Limits::default()).expect_err(&name);
                assert!(format!("{e:?}").starts_with(want), "{name}: {e:?}");
            }
            (got, want) => panic!("{name}: {:?} for {want:?}", got.map(|_| "decoded")),
        }
    }
}

/// Whether `t` contains a node satisfying `pred` (iterative walk).
fn type_expr_any(
    t: &pura_bytecode::TypeExpr,
    pred: &dyn Fn(&pura_bytecode::TypeExpr) -> bool,
) -> bool {
    use pura_bytecode::TypeExpr;
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        if pred(t) {
            return true;
        }
        match t {
            TypeExpr::Prim(_) | TypeExpr::Param(_) => {}
            TypeExpr::App { args, .. } | TypeExpr::Coll { args, .. } => stack.extend(args.iter()),
            TypeExpr::Func { params, ret } => {
                stack.extend(params.iter());
                stack.push(ret);
            }
        }
    }
    false
}

/// The `x_opaque_open` seed carries opaque value leaves (the conformance catalog's `TestPath`) inside the open type
/// expressions of generic functions — in a signature, in a type application next to a type parameter, in a
/// collection type and in an enum payload — so the decoder's opaque leaf of an open `TypeExpr` is reached by the
/// bytecode fuzz targets; the module then verifies against the catalog the targets use and runs to its output.
#[test]
fn the_opaque_open_seed_puts_opaque_leaves_in_open_type_expressions() {
    use pura_bytecode::{PrimTy, TypeExpr};
    let name = corpus::exec_seed_name("fuzz/seeds/exec_programs/opaque_open.pr");
    let bytes = corpus::generate()
        .unwrap()
        .into_iter()
        .find(|(n, _)| *n == name)
        .unwrap_or_else(|| panic!("{name} is generated"))
        .1;
    let m = decode(&bytes).unwrap_or_else(|e| panic!("{name}: decode {e:?}"));
    assert_eq!(encode(&m).unwrap(), bytes, "{name}: re-encoding");
    let opaque = |t: &TypeExpr| matches!(t, TypeExpr::Prim(PrimTy::Opaque(_)));
    let param = |t: &TypeExpr| matches!(t, TypeExpr::Param(_));
    let (mut in_signature, mut beside_param) = (0, 0);
    for f in m.functions.iter().filter(|f| !f.generic_params.is_empty()) {
        in_signature += f
            .params_ty
            .iter()
            .chain(std::iter::once(&f.ret_ty))
            .filter(|t| type_expr_any(t, &opaque))
            .count();
        beside_param += f
            .params_ty
            .iter()
            .chain(std::iter::once(&f.ret_ty))
            .chain(f.type_exprs.iter())
            .filter(|t| type_expr_any(t, &opaque) && type_expr_any(t, &param))
            .count();
    }
    assert!(
        in_signature > 0,
        "{name}: no opaque leaf in a generic signature"
    );
    assert!(
        beside_param > 0,
        "{name}: no open type expression with an opaque leaf and a type parameter"
    );
    let host = pura_cli::native_host(true).expect("the driver provides every kernel");
    let reg = host.registry();
    let v = verify(&m, &reg).unwrap_or_else(|e| panic!("{name}: verify {e:?}"));
    let mut out = Vec::new();
    run(&v, &host, &mut out, &Limits::default()).unwrap_or_else(|e| panic!("{name}: run {e:?}"));
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "Pair { a: 1, b: \"a/b\" }\na/b\nx c\n[\"a/b\", \"a/b\"]\ntrue false\n"
    );
}

/// The `refusal_*` seeds of the `modules` fuzz target are the conformance programs of the same names, and the
/// premise of the target's verification oracle holds for them: the front end and lowering accept each program without
/// a diagnostic and the verifier refuses it with exactly the error its contract assigns (the only two verifier errors
/// the target treats as controlled); the accepted side of the cleanup-depth boundary verifies.
#[test]
fn the_modules_refusal_seeds_pass_the_front_end_and_are_refused_by_the_verifier() {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    for (seed, program, refusal) in [
        (
            "refusal_cleanup_depth_over_limit",
            "conformance/runtime/cleanup_depth_over_limit.pr",
            Some("CleanupDepthExceeded"),
        ),
        (
            "refusal_generic_prohibited_growth",
            "conformance/runtime/generic_prohibited_growth.pr",
            Some("ExpandingInstantiation"),
        ),
        (
            "limit_cleanup_depth_at_limit",
            "conformance/runtime/cleanup_depth_at_limit.pr",
            None,
        ),
    ] {
        let root = corpus::repo_root();
        let hex = std::fs::read_to_string(root.join(format!("fuzz/seeds/modules/{seed}.hex")))
            .expect("seed file");
        let digits: Vec<u8> = hex.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
        assert_eq!(digits.len() % 2, 0, "{seed}: odd hex length");
        let bytes: Vec<u8> = digits
            .chunks(2)
            .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).expect("hex digit"))
            .collect();
        let src = std::fs::read(root.join(program)).expect("conformance program");
        assert_eq!(bytes, src, "{seed}: differs from {program}");
        let src = String::from_utf8(src).expect("UTF-8 program");
        let (_, parsed) = pura_parser::parse_source("main.pr", &src);
        assert!(!parsed.diagnostics.has_errors(), "{seed}: parse");
        let a = pura_sema::analyze_with_options(
            &parsed.program,
            usize::MAX,
            pura_sema::AnalysisOptions::default(),
        );
        let model = a.model.unwrap_or_else(|| panic!("{seed}: semantic errors"));
        let consts = pura_compile::evaluate_consts(&parsed.program, &model);
        assert!(!consts.diagnostics.has_errors(), "{seed}: const-eval");
        let low = pura_compile::lower_module(&parsed.program, &model, &consts, "main.pr");
        assert!(!low.diagnostics.has_errors(), "{seed}: lowering");
        match (verify(&low.module, &reg), refusal) {
            (Ok(_), None) => {}
            (Err(e), Some(want)) => {
                let shown = format!("{e:?}");
                assert!(shown.starts_with(want), "{seed}: {shown}");
                assert!(
                    matches!(
                        e,
                        pura_bytecode::VerifyError::CleanupDepthExceeded { .. }
                            | pura_bytecode::VerifyError::ExpandingInstantiation { .. }
                    ),
                    "{seed}: {shown}"
                );
            }
            (got, want) => panic!("{seed}: {:?} for {want:?}", got.map(|_| "verified")),
        }
    }
}
