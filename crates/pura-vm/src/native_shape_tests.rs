//! Natives with composite signatures, end to end: real programs compiled against the conformance catalog call the
//! test-only natives `test_split: String -> List<String>`, `test_lookup: (String, String) -> Result<Option<String>,
//! Error>` and `test_half: Float -> Float`, whose results are built by typed construction against the call's declared
//! type. The negative tests run the same verified module on a host whose implementation of one native was replaced by
//! one that builds a result of the wrong shape: the VM refuses it (`NativeReturnContract`, an integrity failure) and
//! nothing built for it survives.

#![cfg(test)]

use pura_bytecode::{verify, BytecodeModule, Instr, ValTy};
use pura_compile::{evaluate_consts, lower_module};
use pura_natives::{Catalog, Native};
use pura_parser::parse_source;
use pura_sema::{analyze_with_options, AnalysisOptions};

use crate::native::{NativeCtx, NativeFailure, Out};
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
    crate::kernel::test_kernels::conformance_host()
}

fn index(n: Native) -> usize {
    Catalog::language(true)
        .index_of(n)
        .expect("a conformance native") as usize
}

fn run_on(host: &NativeHost, m: &BytecodeModule) -> (Result<Value, VmError>, String) {
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies against the conformance catalog");
    let mut out = Vec::new();
    let r = crate::run(&v, host, &mut out, &Limits::default());
    (r, String::from_utf8(out).expect("utf-8 output"))
}

/// The native call instructions of `main`: (native index, typed?).
fn native_calls(m: &BytecodeModule) -> Vec<(u32, bool)> {
    let main = m.functions.iter().find(|f| f.name == "main").expect("main");
    main.code
        .iter()
        .filter_map(|i| match i {
            Instr::CallNative { native, .. } => Some((native.0, false)),
            Instr::CallNativeT { native, .. } => Some((native.0, true)),
            _ => None,
        })
        .collect()
}

const SPLIT: &str =
    "fn main() {\n print(\"start\")\n let parts = test_split(\"a,b,c\")\n print(parts)\n}\n";
const LOOKUP: &str =
    "fn main() {\n print(\"start\")\n let r = test_lookup(\"x=1;k=v\", \"k\")\n print(r)\n}\n";

/// The three shapes through real programs: the composite results use the typed call (the call site declares the
/// result type), the `Float` leaf the ordinary one; the values are the ones the natives compute.
#[test]
fn composite_results_are_built_against_the_declared_type() {
    let src = "fn main() {\n\
        let parts = test_split(\"a,b,c\")\n\
        print(parts)\n\
        print(test_split(\"\"))\n\
        print(test_lookup(\"x=1;k=v\", \"k\"))\n\
        print(test_lookup(\"x=1\", \"k\"))\n\
        match test_lookup(\"fail\", \"k\") {\n\
          Result::Ok(_) => print(\"ok\"),\n\
          Result::Err(e) => print(error_message(e)),\n\
        }\n\
        print(test_half(3.0))\n\
    }\n";
    let m = compile(src);
    let calls = native_calls(&m);
    let split = index(Native::TestSplit) as u32;
    let lookup = index(Native::TestLookup) as u32;
    let half = index(Native::TestHalf) as u32;
    assert!(calls.contains(&(split, true)), "{calls:?}");
    assert!(calls.contains(&(lookup, true)), "{calls:?}");
    assert!(calls.contains(&(half, false)), "{calls:?}");
    let (r, out) = run_on(&host(), &m);
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(
        out,
        "[\"a\", \"b\", \"c\"]\n[\"\"]\nResult::Ok(Option::Some(\"v\"))\nResult::Ok(Option::None)\nlookup failed\n1.5\n"
    );
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}

/// Runs `src` on the conformance host with native `n` replaced by `bad`, expecting the refusal of a result of the
/// wrong shape: `NativeReturnContract` (integrity), only the output before the call, nothing left alive.
fn refused(
    src: &str,
    n: Native,
    bad: impl Fn(&[Value], &mut NativeCtx<'_>) -> Result<Value, NativeFailure> + 'static,
) -> (ValTy, ValTy) {
    let m = compile(src);
    // The legitimate implementation runs the same module.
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

/// A list element of the wrong type (an `Int` where the declared `List<String>` has `String`) is refused, after a
/// correct element was already built (which is released).
#[test]
fn a_list_element_of_the_wrong_type_is_refused() {
    let (expected, found) = refused(SPLIT, Native::TestSplit, |_, cx| {
        cx.build(Out::List(vec![Out::Str("a"), Out::Int(1)]))
    });
    assert_eq!((expected, found), (ValTy::Str, ValTy::Int));
}

/// A list described by the native (`Out::List`) is built against the declared `List<String>` and returned: the empty
/// list and a list of two strings, in order. No catalog native builds such a list today (an input-sized list uses a
/// list admission), so a replaced implementation is the only way a run reaches this construction path. Nothing leaks.
#[test]
fn a_list_described_by_the_native_is_built_and_returned() {
    let m = compile(SPLIT);
    let cases: [(&'static [&'static str], &str); 2] = [
        (&[], "start\n[]\n"),
        (&["x", "y"], "start\n[\"x\", \"y\"]\n"),
    ];
    for (items, want) in cases {
        let mut h = host();
        h.replace_impl(index(Native::TestSplit), move |_, cx| {
            cx.build(Out::List(items.iter().map(|s| Out::Str(s)).collect()))
        });
        let (r, out) = run_on(&h, &m);
        assert!(r.is_ok(), "{items:?}: {r:?}");
        assert_eq!(out, want, "{items:?}");
        assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
    }
}

/// A result of the wrong outer shape (an `Option` where a `List` is declared, and a `List` where a `Result` is
/// declared) is refused before anything is built.
#[test]
fn a_result_of_the_wrong_outer_shape_is_refused() {
    let (_, found) = refused(SPLIT, Native::TestSplit, |_, cx| cx.build(Out::None));
    assert_eq!(found, ValTy::Unit);
    let (expected, found) = refused(LOOKUP, Native::TestLookup, |_, cx| {
        cx.build(Out::List(vec![]))
    });
    assert!(matches!(expected, ValTy::Composite(_)), "{expected:?}");
    assert_eq!(found, ValTy::CollKind(pura_bytecode::CollCtor::List));
}

/// The variant of the wrong enum (`Some` where `Result` is declared, even with a payload that would fit the `Err` at the
/// same position), a payload of the wrong shape (`Ok(String)` where `Ok(Option<String>)` is declared), and an `Err`
/// payload that is not an `Error` are refused.
#[test]
fn nested_shapes_are_checked_at_every_level() {
    refused(LOOKUP, Native::TestLookup, |_, cx| {
        cx.build(Out::Some(Box::new(Out::Str("v"))))
    });
    // `Some` is variant 1 of `Option`, `Err` variant 1 of `Result`, and an `Error` payload fits `Err`: only the enum
    // comparison refuses it.
    let (expected, found) = refused(LOOKUP, Native::TestLookup, |_, cx| {
        cx.build(Out::Some(Box::new(Out::Error("e"))))
    });
    assert!(matches!(expected, ValTy::Composite(_)), "{expected:?}");
    assert_eq!(found, ValTy::Unit);
    let (expected, found) = refused(LOOKUP, Native::TestLookup, |_, cx| {
        cx.build(Out::Ok(Box::new(Out::Str("v"))))
    });
    assert!(matches!(expected, ValTy::Composite(_)), "{expected:?}");
    assert_eq!(found, ValTy::Str);
    let (expected, found) = refused(LOOKUP, Native::TestLookup, |_, cx| {
        cx.build(Out::Err(Box::new(Out::Str("e"))))
    });
    assert_eq!((expected, found), (ValTy::Error, ValTy::Str));
    let (expected, found) = refused(LOOKUP, Native::TestLookup, |_, cx| {
        cx.build(Out::Ok(Box::new(Out::Some(Box::new(Out::Int(7))))))
    });
    assert_eq!((expected, found), (ValTy::Str, ValTy::Int));
}

/// A tree deeper than the construction bound is refused at the top, before any work is charged or anything is built
/// (the refusal names the declared result type itself, not a nested position); a tree at the bound is pre-counted and
/// then refused by its shape at the first nested position.
#[test]
fn a_result_deeper_than_the_bound_is_refused() {
    let nest = |levels: u32| {
        let mut o = Out::Str("x");
        for _ in 0..levels {
            o = Out::List(vec![o]);
        }
        o
    };
    let max = crate::native::ctx_build_depth();
    let (expected, found) = refused(SPLIT, Native::TestSplit, move |_, cx| {
        cx.build(nest(max + 1))
    });
    assert!(matches!(expected, ValTy::Coll(_)), "{expected:?}");
    assert_eq!(found, ValTy::CollKind(pura_bytecode::CollCtor::List));
    let (expected, found) = refused(SPLIT, Native::TestSplit, move |_, cx| cx.build(nest(max)));
    assert_eq!(expected, ValTy::Str);
    assert_eq!(found, ValTy::CollKind(pura_bytecode::CollCtor::List));
}

/// The node count is charged before the first object exists: a step budget that does not cover a long result stops
/// the run with the step-budget limit and nothing alive, while a short one fits in the same budget.
#[test]
fn construction_work_is_charged_before_building() {
    let long = format!(
        "fn main() {{\n let p = test_split(\"{}\")\n}}\n",
        vec!["a"; 200_000].join(",")
    );
    let short = "fn main() {\n let p = test_split(\"a,b\")\n}\n";
    let limits = Limits {
        steps: crate::StepPolicy::finite(1_000).expect("a supported budget"),
        ..Limits::default()
    };
    let run = |src: &str| {
        let m = compile(src);
        let h = host();
        let reg = h.registry();
        let v = verify(&m, &reg).expect("verifies");
        let mut out = Vec::new();
        crate::run(&v, &h, &mut out, &limits)
    };
    assert!(run(short).is_ok());
    // One unit per node is charged on top of the list's own storage admission: 6 400 more parts cost at least
    // 2 · 6 400 / 64 = 200 more steps (the node pre-charge and the list's admission each charge 100).
    let steps = |parts: usize| {
        let src = format!(
            "fn main() {{\n let p = test_split(\"{}\")\n}}\n",
            vec!["a"; parts].join(",")
        );
        let m = compile(&src);
        let h = host();
        let reg = h.registry();
        let v = verify(&m, &reg).expect("verifies");
        let mut out = Vec::new();
        let big = Limits {
            steps: crate::StepPolicy::finite(1 << 40).expect("a supported budget"),
            ..Limits::default()
        };
        crate::run(&v, &h, &mut out, &big).expect("runs");
        crate::exec::test_hooks::last_steps()
    };
    let (one, many) = (steps(1), steps(6_401));
    assert!(many - one >= 200, "{one} {many}");
    let r = run(&long);
    assert!(
        matches!(&r, Err(e) if e.class() == TerminationClass::ResourceLimit),
        "{r:?}"
    );
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}
