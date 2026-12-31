//! Opaque value types of the native catalog, end to end: real programs compiled against the conformance catalog call
//! the test-only natives `test_glob: String -> Result<List<TestPath>, Error>`, `test_path: String -> TestPath`,
//! `test_path_text: TestPath -> String` and `test_tag: String -> TestTag`. `TestPath` declares equality and printing;
//! `TestTag` declares no capability. The negative tests run the same verified module on a host whose implementation of
//! one native was replaced by one that builds an opaque value of another type than the declared one: the VM refuses it
//! (`NativeReturnContract`, an integrity failure) and nothing built for it survives.

#![cfg(test)]

use std::rc::Rc;

use pura_bytecode::{verify, BytecodeModule, ValTy};
use pura_compile::{evaluate_consts, lower_module};
use pura_natives::{Catalog, Native, ValueType};
use pura_parser::parse_source;
use pura_sema::{analyze_with_options, AnalysisOptions};

use crate::native::{NativeCtx, NativeFailure, Out};
use crate::value::{OpaquePayload, OpaqueTy};
use crate::{Limits, NativeHost, TerminationClass, Value, VmError};

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze_with_options(
        &parsed.program,
        usize::MAX,
        AnalysisOptions {
            conformance_catalog: true,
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
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

fn host() -> NativeHost {
    NativeHost::of_catalog(Catalog::language(true))
}

fn index(n: Native) -> usize {
    Catalog::language(true)
        .index_of(n)
        .expect("a conformance native") as usize
}

fn value_ty(v: ValueType) -> OpaqueTy {
    OpaqueTy::in_catalog(Catalog::language(true), v).expect("a conformance value type")
}

fn run_on(host: &NativeHost, m: &BytecodeModule) -> (Result<Value, VmError>, String) {
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies against the conformance catalog");
    let mut out = Vec::new();
    let r = crate::run(&v, host, &mut out, &Limits::default());
    (r, String::from_utf8(out).expect("utf-8 output"))
}

/// Paths through a real program: built in a `Result<List<TestPath>, Error>` by typed construction, iterated, printed
/// nested and at top level, compared with `==`/`!=` (declared `Equatable`), passed back to a native; the `Err` branch
/// of the same native; a capability-less `TestTag` stored, passed and returned. Nothing leaks.
#[test]
fn opaque_values_run_through_real_programs() {
    let src = "fn keep(t: TestTag) -> TestTag {\n return t\n}\n\
        fn main() {\n\
        match test_glob(\"a/b,c\") {\n\
          Result::Ok(ps) => {\n\
            print(ps)\n\
            for p in ps {\n print(p, test_path_text(p))\n }\n\
          }\n\
          Result::Err(e) => print(error_message(e)),\n\
        }\n\
        match test_glob(\"\") {\n\
          Result::Ok(_) => print(\"ok\"),\n\
          Result::Err(e) => print(error_message(e)),\n\
        }\n\
        let a = test_path(\"x\")\n\
        let b = test_path(\"x\")\n\
        let c = test_path(\"y\")\n\
        print(a == b, a != b, a == c, a != c)\n\
        let t = keep(test_tag(\"secret\"))\n\
        let ts: List<TestTag> = [t]\n\
        print(ts.is_empty())\n\
    }\n";
    let m = compile(src);
    let (r, out) = run_on(&host(), &m);
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(
        out,
        "[\"a/b\", \"c\"]\na/b a/b\nc c\nempty glob\ntrue false false true\nfalse\n"
    );
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}

/// Runs `src` on the conformance host with native `n` replaced by `bad`, expecting the refusal of its result:
/// `NativeReturnContract` (integrity), only the output before the call, nothing left alive.
fn refused(
    src: &str,
    n: Native,
    bad: impl Fn(&[Value], &mut NativeCtx<'_>) -> Result<Value, NativeFailure> + 'static,
) -> (ValTy, ValTy) {
    let m = compile(src);
    let (ok, _) = run_on(&host(), &m);
    assert!(ok.is_ok(), "control: {ok:?}");
    let mut h = host();
    h.replace_impl(index(n), bad);
    let (r, out) = run_on(&h, &m);
    assert_eq!(out, "start\n", "nothing runs after the refused call");
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
    match r {
        Err(e @ VmError::NativeReturnContract { .. }) => {
            assert_eq!(e.class(), TerminationClass::Integrity);
            let VmError::NativeReturnContract {
                expected, found, ..
            } = e
            else {
                unreachable!()
            };
            (expected, found)
        }
        other => panic!("expected NativeReturnContract, got {other:?}"),
    }
}

const GLOB: &str = "fn main() {\n print(\"start\")\n let r = test_glob(\"a,b\")\n print(r)\n}\n";
const PATH: &str = "fn main() {\n print(\"start\")\n let p = test_path(\"a\")\n print(p)\n}\n";

/// Typed construction: an opaque value of another type (a `TestTag` where the declared `List<TestPath>` has
/// `TestPath`), after a correct element was built, is refused; so is a `String` where `TestPath` is declared.
#[test]
fn an_opaque_value_of_another_type_is_refused_by_typed_construction() {
    let (path, tag) = (value_ty(ValueType::TestPath), value_ty(ValueType::TestTag));
    assert_ne!(path.id(), tag.id());
    let (expected, found) = refused(GLOB, Native::TestGlob, move |_, cx| {
        cx.build(Out::Ok(Box::new(Out::List(vec![
            Out::Opaque {
                ty: path,
                payload: OpaquePayload::Text(Rc::from("a")),
            },
            Out::Opaque {
                ty: tag,
                payload: OpaquePayload::Text(Rc::from("b")),
            },
        ]))))
    });
    assert_eq!(
        (expected, found),
        (ValTy::Opaque(path.id()), ValTy::Opaque(tag.id()))
    );
    let (expected, found) = refused(GLOB, Native::TestGlob, |_, cx| {
        cx.build(Out::Ok(Box::new(Out::List(vec![Out::Str(Rc::from("a"))]))))
    });
    assert_eq!((expected, found), (ValTy::Opaque(path.id()), ValTy::Str));
}

/// The ordinary call: a native declared to return `TestPath` that returns a `TestTag` (or a `String`) is refused by the
/// return check, and the refused object is released.
#[test]
fn an_opaque_value_of_another_type_is_refused_by_the_return_check() {
    let (path, tag) = (value_ty(ValueType::TestPath), value_ty(ValueType::TestTag));
    let (expected, found) = refused(PATH, Native::TestPathOf, move |_, cx| {
        cx.new_opaque(tag, OpaquePayload::Text(Rc::from("a")))
    });
    assert_eq!(
        (expected, found),
        (ValTy::Opaque(path.id()), ValTy::Opaque(tag.id()))
    );
    let (expected, found) = refused(PATH, Native::TestPathOf, |_, cx| cx.new_str(Rc::from("a")));
    assert_eq!((expected, found), (ValTy::Opaque(path.id()), ValTy::Str));
}
