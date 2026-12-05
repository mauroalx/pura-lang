//! The format-v4 fuzz seed corpus (`examples/fuzz_seeds`) is generated deterministically from public
//! conformance programs, matches the tracked manifest, and exercises the v4 paths the bytecode fuzz
//! targets need: generic definitions, applied instances, open-type tables, call type arguments, the
//! value-polymorphic opcodes, verifier acceptance and rejection, and execution.

#[path = "../examples/fuzz_seeds/corpus.rs"]
mod corpus;

use pura_bytecode::{decode, encode, verify, Instr, TypeRef};
use pura_vm::{run, Limits, NativeHost, VmError};

fn manifest_names() -> Vec<String> {
    let text = std::fs::read_to_string(corpus::repo_root().join("fuzz/seeds/v4-corpus.sha256"))
        .expect("manifest");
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
        manifest_names(),
        "manifest lists exactly the generated seeds"
    );
    assert_eq!(names.len(), corpus::PROGRAMS.len());
}

#[test]
fn corpus_exercises_the_v4_paths() {
    let (mut generic_defs, mut applied, mut open_tables, mut targs) = (0, 0, 0, 0);
    let (mut value_eq, mut value_cmp, mut composite_eq, mut open_constructions) = (0, 0, 0, 0);
    let (mut verified, mut ran, mut rejected, mut refused) = (0, 0, 0, 0);
    for (name, bytes) in corpus::generate().unwrap() {
        let m = decode(&bytes).unwrap_or_else(|e| panic!("{name}: decode {e:?}"));
        assert_eq!(encode(&m).unwrap(), bytes, "{name}: re-encoding");
        generic_defs += m.type_defs.iter().filter(|d| d.n_params() > 0).count();
        applied += m.instances.iter().filter(|e| !e.args.is_empty()).count();
        for f in &m.functions {
            open_tables += usize::from(!f.type_exprs.is_empty());
            for i in &f.code {
                match i {
                    Instr::Call { targs: t, .. } if !t.is_empty() => targs += 1,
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
        let host = NativeHost::with_print();
        let reg = host.registry();
        match verify(&m, &reg) {
            Err(e) => {
                assert_eq!(name, "v4_generic_prohibited_growth.bc", "{name}: {e}");
                rejected += 1;
            }
            Ok(v) => {
                verified += 1;
                match run(&v, &host, &mut std::io::sink(), &Limits::default()) {
                    Ok(_) => ran += 1,
                    Err(VmError::UnsupportedGenerics { .. }) => {
                        assert_eq!(name, "v4_generic_entry_point_unsupported.bc");
                        refused += 1;
                    }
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
    ] {
        assert!(n > 0, "the corpus has no {what}");
    }
    assert_eq!((verified, ran, rejected, refused), (13, 12, 1, 1));
}
