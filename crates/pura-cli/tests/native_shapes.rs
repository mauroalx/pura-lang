//! Natives with composite signatures through the whole pipeline (conformance catalog; the natives are test-only and
//! absent from the language catalog `pura run` uses): the analyser types them from their shapes, the compiler emits
//! the typed call with the declared result type, and the verifier checks that declaration against the signature.

use pura_bytecode::{verify, BytecodeModule, Instr, TypeRef, VerifyError};
use pura_compile::{evaluate_consts, lower_module};
use pura_natives::{Catalog, Native};
use pura_parser::parse_source;
use pura_sema::{analyze_with_options, codes, AnalysisOptions};

/// The semantic diagnostic codes of `src` analysed against the language catalog (`conformance` selects the
/// conformance one).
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
    assert!(!a.diagnostics.has_errors(), "analysis: {src}");
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

fn main_code(m: &mut BytecodeModule) -> &mut Vec<Instr> {
    &mut m
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .expect("main")
        .code
}

/// Arguments are checked against the parameter shapes, and the result has the composite type: a `List<String>` is
/// not an `Int`, and `Result<Option<String>, Error>` is matched by its variants.
#[test]
fn composite_signatures_are_typed_statically() {
    assert!(codes_of(
        "fn main() {\n let p: List<String> = test_split(\"a\")\n let r: Result<Option<String>, Error> = test_lookup(\"a\", \"b\")\n let h: Float = test_half(1.0)\n}\n",
        true
    )
    .is_empty());
    assert_eq!(
        codes_of("fn main() {\n let p = test_split(1)\n}\n", true),
        [format!("semantic:{}", codes::ARG_TYPE)]
    );
    assert_eq!(
        codes_of("fn main() {\n let h = test_half(1)\n}\n", true),
        [format!("semantic:{}", codes::ARG_TYPE)]
    );
    let wrong_result = codes_of("fn main() {\n let p: Int = test_split(\"a\")\n}\n", true);
    assert_eq!(wrong_result.len(), 1, "{wrong_result:?}");
    let wrong_nested = codes_of(
        "fn main() {\n let r: Result<String, Error> = test_lookup(\"a\", \"b\")\n}\n",
        true,
    );
    assert_eq!(wrong_nested.len(), 1, "{wrong_nested:?}");
}

/// The test natives are not in the language catalog `pura run` uses: a program calling one there does not compile.
#[test]
fn the_test_natives_are_absent_from_the_language_catalog() {
    for n in [Native::TestSplit, Native::TestLookup, Native::TestHalf] {
        assert_eq!(Catalog::language(false).index_of(n), None);
        let src = format!("fn main() {{\n let x = {}(\"a\")\n}}\n", n.name());
        assert!(!codes_of(&src, false).is_empty(), "{src}");
    }
}

/// The declared result type of the typed call is checked against the signature: a module that declares another type
/// (here the type of the call's own argument, `String`) is refused, and so is an ordinary call of a typed native.
#[test]
fn the_declared_result_is_checked_against_the_signature() {
    let src = "fn main() {\n let r = test_lookup(\"k=v\", \"k\")\n let p = test_split(\"a\")\n}\n";
    let reg = pura_cli::native_host(true)
        .expect("the driver provides every kernel")
        .registry();
    let good = compile(src);
    assert!(verify(&good, &reg).is_ok());
    let split = Catalog::language(true)
        .index_of(Native::TestSplit)
        .expect("conformance native");
    let lookup = Catalog::language(true)
        .index_of(Native::TestLookup)
        .expect("conformance native");
    // The two typed calls declare different result types; swapping them makes each declaration wrong.
    let mut swapped = good.clone();
    let rets: Vec<(u32, TypeRef)> = main_code(&mut swapped)
        .iter()
        .filter_map(|i| match i {
            Instr::CallNativeT { native, ret, .. } => Some((native.0, *ret)),
            _ => None,
        })
        .collect();
    assert_eq!(rets.len(), 2, "{rets:?}");
    assert_ne!(rets[0].1, rets[1].1);
    for i in main_code(&mut swapped).iter_mut() {
        if let Instr::CallNativeT { native, ret, .. } = i {
            *ret = if native.0 == split {
                rets[0].1
            } else {
                rets[1].1
            };
        }
    }
    assert_eq!(rets[0].0, lookup);
    assert!(
        matches!(
            verify(&swapped, &reg),
            Err(VerifyError::NativeSignatureMismatch {
                what: "the declared return type differs from the native's signature at this site",
                ..
            })
        ),
        "{:?}",
        verify(&swapped, &reg)
    );
    // An ordinary call of a typed native.
    let mut plain = good.clone();
    for i in main_code(&mut plain).iter_mut() {
        if let Instr::CallNativeT {
            native,
            base,
            argc,
            dst,
            ..
        } = *i
        {
            if native.0 == split {
                *i = Instr::CallNative {
                    native,
                    base,
                    argc,
                    dst,
                };
            }
        }
    }
    assert!(
        matches!(
            verify(&plain, &reg),
            Err(VerifyError::CollectionContract {
                what: "a parametric native is called only with a typed native call",
                ..
            })
        ),
        "{:?}",
        verify(&plain, &reg)
    );
}
