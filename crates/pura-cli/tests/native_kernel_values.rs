//! An opaque value type with a binary representation across the boundary of kernels implemented **outside** the VM:
//! the `pura-std-kernels` crate's `test_blob_pack` (`String -> Result<List<TestBlob>, Error>`) and `test_blob_unpack`
//! (`TestBlob -> String`), injected into a host of the test catalog `Catalog::CONFORMANCE_WITH_KERNEL_VALUES`.
//!
//! The analyser does not select that catalog, so each program is compiled against the conformance language catalog
//! with stand-in natives of the same shapes (`test_glob`, `test_path_text`, `TestPath`) and re-bound to the test
//! catalog by native key and value type; the module's imports are then recomputed and the module is verified against
//! the test catalog's registry, so the verifier decides what runs. The re-binding is checked (a blob program imports
//! exactly `TestBlob`).
//!
//! A run that ends with a heap reservation still outstanding is an integrity error, so every run below that ends in a
//! resource limit (not an integrity error) also shows that the external kernels released what they had admitted.

use pura_bytecode::{
    verify, BytecodeModule, ClosedArg, ClosedEntry, Imports, Instr, NativeRegistry, PrimTy,
    TypeExpr,
};
use pura_natives::{Catalog, Native, ValueType};
use pura_vm::{HostServices, Limits, NativeHost, TerminationClass, VmError};

fn demo() -> Catalog {
    Catalog::CONFORMANCE_WITH_KERNEL_VALUES.with_collections()
}

fn host() -> NativeHost {
    NativeHost::with_services(
        demo(),
        HostServices {
            kernels: Some(&pura_std_kernels::KERNELS),
            platform: None,
        },
    )
    .expect("the kernel crate provides every kernel of the test catalog")
}

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = pura_parser::parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = pura_sema::analyze_with_options(
        &parsed.program,
        usize::MAX,
        pura_sema::AnalysisOptions {
            conformance_catalog: true,
        },
    );
    assert!(
        !a.diagnostics.has_errors(),
        "{:?}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("model");
    let consts = pura_compile::evaluate_consts(&parsed.program, &model);
    pura_compile::lower_module(&parsed.program, &model, &consts, "t.pr").module
}

fn remap_arg(a: &mut ClosedArg, from: u16, to: u16) {
    if let ClosedArg::Prim(PrimTy::Opaque(v)) = a {
        if *v == from {
            *v = to;
        }
    }
}

fn remap_te(t: &mut TypeExpr, from: u16, to: u16) {
    match t {
        TypeExpr::Prim(PrimTy::Opaque(v)) if *v == from => *v = to,
        TypeExpr::App { args, .. } | TypeExpr::Coll { args, .. } => {
            args.iter_mut().for_each(|a| remap_te(a, from, to));
        }
        TypeExpr::Func { params, ret } => {
            params.iter_mut().for_each(|a| remap_te(a, from, to));
            remap_te(ret, from, to);
        }
        _ => {}
    }
}

/// See the module documentation.
fn rebind(
    mut m: BytecodeModule,
    subst: &[(Native, Native)],
    value: Option<(ValueType, ValueType)>,
) -> BytecodeModule {
    let (src, dst) = (Catalog::language(true), demo());
    for f in &mut m.functions {
        for i in &mut f.code {
            if let Instr::CallNative { native, .. } | Instr::CallNativeT { native, .. } = i {
                let n = src
                    .native_at(native.0)
                    .expect("a native of the source catalog");
                let n = subst.iter().find(|(a, _)| *a == n).map_or(n, |(_, b)| *b);
                native.0 = dst.index_of(n).expect("a native of the test catalog");
            }
        }
    }
    if let Some((a, b)) = value {
        let from = src.value_type_id(a).expect("source value type");
        let to = dst.value_type_id(b).expect("test value type");
        for e in &mut m.closed {
            match e {
                ClosedEntry::Instance(i) => i.args.iter_mut().for_each(|x| remap_arg(x, from, to)),
                ClosedEntry::Func(f) => {
                    f.params.iter_mut().for_each(|x| remap_arg(x, from, to));
                    remap_arg(&mut f.ret, from, to);
                }
                ClosedEntry::Coll(c) => c.args.iter_mut().for_each(|x| remap_arg(x, from, to)),
            }
        }
        for f in &mut m.functions {
            f.params_ty.iter_mut().for_each(|t| remap_te(t, from, to));
            remap_te(&mut f.ret_ty, from, to);
            f.type_exprs.iter_mut().for_each(|t| remap_te(t, from, to));
            f.captures
                .iter_mut()
                .for_each(|c| remap_te(&mut c.ty, from, to));
        }
    }
    m.imports = Imports::required(&m, &NativeRegistry::of_catalog(dst)).expect("imports");
    m
}

fn blob_program(src: &str) -> BytecodeModule {
    let m = rebind(
        compile(src),
        &[
            (Native::TestGlob, Native::TestBlobPack),
            (Native::TestPathText, Native::TestBlobUnpack),
        ],
        Some((ValueType::TestPath, ValueType::TestBlob)),
    );
    let names: Vec<&str> = m
        .imports
        .value_types
        .iter()
        .map(|v| v.id.name.as_str())
        .collect();
    assert_eq!(names, ["TestBlob"], "the re-binding left no stand-in type");
    m
}

fn run(m: &BytecodeModule, limits: &Limits) -> (Result<(), VmError>, String) {
    let host = host();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies against the test catalog");
    let mut out = Vec::new();
    let r = pura_vm::run(&v, &host, &mut out, limits).map(|_| ());
    (r, String::from_utf8(out).expect("utf-8"))
}

const SRC: &str = "fn main() {\n\
    print(\"start\")\n\
    match test_glob(\"ab,cde,ab\") {\n\
      Result::Ok(bs) => {\n\
        for b in bs {\n print(test_path_text(b))\n }\n\
        print(bs.get(0) == bs.get(2), bs.get(0) == bs.get(0))\n\
      }\n\
      Result::Err(e) => print(error_message(e)),\n\
    }\n\
    match test_glob(\"x,,y\") {\n\
      Result::Ok(_) => print(\"ok\"),\n\
      Result::Err(e) => print(error_message(e)),\n\
    }\n\
}\n";

const OUT: &str = "start\nab\ncde\nab\nfalse true\nempty field\n";

/// The external kernels build blobs (a binary format of the kernel crate), the program iterates and compares them
/// (equality over the bytes: the two `ab` fields differ by their position), the other kernel reads them back, and the
/// `Err` path of the same kernel runs.
#[test]
fn external_kernels_build_and_read_an_opaque_binary_value() {
    let (r, out) = run(&blob_program(SRC), &Limits::default());
    assert_eq!(r, Ok(()));
    assert_eq!(out, OUT);
}

/// Every heap byte limit from far too small up to enough: the run either completes with the full output or ends in a
/// resource limit (the heap refused an admission, possibly in the middle of building the list), never in an integrity
/// error (so no admission of the external kernels was left outstanding), and refusals happen both before and after
/// the program printed.
#[test]
fn external_kernels_release_what_they_admitted_at_every_heap_limit() {
    let m = blob_program(SRC);
    let (mut complete, mut refused_mid) = (0, 0);
    for max in (0..=4096).step_by(8) {
        let limits = Limits {
            max_heap_bytes: max,
            ..Limits::default()
        };
        let (r, out) = run(&m, &limits);
        match r {
            Ok(()) => {
                assert_eq!(out, OUT, "{max}");
                complete += 1;
            }
            Err(e) => {
                assert_eq!(e.class(), TerminationClass::ResourceLimit, "{max}: {e:?}");
                assert!(OUT.starts_with(&out), "{max}: {out:?}");
                if out.starts_with("start\n") && out != OUT {
                    refused_mid += 1;
                }
            }
        }
    }
    assert!(complete > 0, "the program fits under the larger limits");
    assert!(
        refused_mid > 0,
        "some limits refuse the kernels' admissions during the run"
    );
}

/// A `TestPath` passed where `test_blob_unpack` declares a `TestBlob` (a module the verifier accepts: it leaves the
/// concrete argument types of an ordinary native call to the run-time check) is refused before the external kernel runs.
#[test]
fn an_argument_of_another_opaque_type_never_reaches_the_external_kernel() {
    let m = rebind(
        compile("fn main() {\n print(\"start\")\n print(test_path_text(test_path(\"abc\")))\n}\n"),
        &[(Native::TestPathText, Native::TestBlobUnpack)],
        None,
    );
    let (r, out) = run(&m, &Limits::default());
    assert!(
        matches!(r, Err(VmError::NativeArgumentContract { .. })),
        "{r:?}"
    );
    assert_eq!(out, "start\n");
}

/// The blob's identity is bound before the first instruction: another contract version, another name at its id, or a
/// host of a catalog without the type, are refused by verification.
#[test]
fn the_blob_type_identity_is_checked_before_the_program_runs() {
    let m = blob_program(SRC);
    let host = host();
    assert!(verify(&m, &host.registry()).is_ok());
    let mut v2 = m.clone();
    v2.imports.value_types[0].id.version = 2;
    assert!(verify(&v2, &host.registry()).is_err());
    let mut renamed = m.clone();
    renamed.imports.value_types[0].id.name = "TestTag".to_string();
    assert!(verify(&renamed, &host.registry()).is_err());
    let conformance = NativeHost::with_services(
        Catalog::language(true),
        HostServices {
            kernels: Some(&pura_std_kernels::KERNELS),
            platform: None,
        },
    )
    .expect("kernels");
    assert!(verify(&m, &conformance.registry()).is_err());
}
