//! The format-v6 fuzz seed corpus (`examples/fuzz_seeds`) is generated deterministically from public
//! conformance programs, matches the tracked manifest, and exercises the v5 and v6 paths the bytecode fuzz
//! targets need: generic definitions, applied instances, open-type tables, call type arguments, the
//! value-polymorphic opcodes, verifier acceptance and rejection, and execution.

#[path = "../examples/fuzz_seeds/corpus.rs"]
mod corpus;

use pura_bytecode::{decode, encode, verify, Instr, TypeRef};
use pura_vm::{run, Limits, NativeHost};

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
fn corpus_generation_is_deterministic_and_matches_the_manifest() {
    let first = corpus::generate().expect("every corpus program compiles");
    let second = corpus::generate().expect("every corpus program compiles");
    assert_eq!(first, second, "byte-identical across generations");
    let names: Vec<String> = first.iter().map(|(n, _)| n.clone()).collect();
    let mut sorted = names.clone();
    sorted.sort();
    assert_eq!(
        sorted,
        manifest_names("fuzz/seeds/v6-corpus.sha256"),
        "manifest lists exactly the generated seeds"
    );
    assert_eq!(
        names.len(),
        corpus::PROGRAMS.len() + corpus::malformed().len()
    );
}

#[test]
fn corpus_exercises_the_v5_and_v6_paths() {
    let (mut generic_defs, mut applied, mut open_tables, mut targs) = (0, 0, 0, 0);
    let (mut value_eq, mut value_cmp, mut composite_eq, mut open_constructions) = (0, 0, 0, 0);
    let (mut verified, mut ran, mut rejected) = (0, 0, 0);
    let (mut make_func, mut call_indirect, mut func_types) = (0, 0, 0);
    let (mut make_closure, mut get_capture, mut cell_ops, mut load_self) = (0, 0, 0, 0);
    let (mut generic_bodies, mut open_value_targs, mut cell_slots) = (0, 0, 0);
    let (mut push_closure, mut push_dispose, mut cleanup_run, mut err_append) = (0, 0, 0, 0);
    let (mut run_ctx, mut intrinsic_defs, mut handle_leaves) = (0, 0, 0);
    let programs = corpus::generate()
        .unwrap()
        .into_iter()
        .filter(|(n, _)| n.starts_with("v6_"));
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
                    Instr::CellNew { .. } | Instr::CellGet { .. } | Instr::CellSet { .. } => {
                        cell_ops += 1
                    }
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
                assert_eq!(name, "v6_generic_prohibited_growth.bc", "{name}: {e}");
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
        ("cell operations", cell_ops),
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
    assert_eq!(seeds.len(), 27);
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
/// `fuzz/seeds/v4-rejection/` and format v5 (the program seeds) in `fuzz/seeds/v5-rejection/`. The active
/// pipeline accepts only v6, so every one of them stops at the version check with the exact found version.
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
            decode(&bytes).unwrap_err(),
            pura_bytecode::DecodeError::UnsupportedVersion {
                found: version,
                expected: 6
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
fn retained_v5_seeds_are_rejected_by_version() {
    assert_retained_seeds_rejected(
        "fuzz/seeds/v5-rejection",
        "fuzz/seeds/v5-rejection/v5-corpus.sha256",
        5,
        28,
    );
}
