//! Preparation failure and rollback.
//! * Every preparation reservation point fails in turn (`fail_prep_reservation(Some(k))`, a test-only seam that makes the
//!   point report the same controlled failure a refused `try_reserve_exact` reports). Each failure must be the controlled
//!   `VmError::HeapStorageUnavailable`, before any instruction runs (no output), with every heap object released by the
//!   teardown (live objects after the run == 0), and with no preparation charge recorded for a phase after the failing one.
//! * A REAL limit (no injection) fails the k-th constant's allocation (`max_objects = k - 1`): the k - 1 constants already
//!   materialized must be released (partial-aggregate rollback), live == 0.
//!
//! These are reservation failures, which `try_reserve_exact` reports recoverably (the type resolver is built through
//! its fallible constructor, whose own reservation points are covered in `pura-bytecode`). A general allocation failure
//! (an infallible `Vec`/`HashMap` allocation) is NOT recoverable: Rust's global allocator contract aborts the process
//! (`handle_alloc_error`); these tests make no claim about it.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::test_hooks::{fail_prep_reservation, prep_points, take_prepare, LAST_LIVE};
use crate::exec::PreparePhase;
use crate::{Limits, NativeHost, Value, VmError};

fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors());
    let a = analyze(&parsed.program);
    assert!(
        !a.diagnostics.has_errors(),
        "{:?}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("model");
    let consts = evaluate_consts(&parsed.program, &model);
    lower_module(&parsed.program, &model, &consts, "t.pr").module
}

const SRC: &str = "fn f(x: Int) -> Int { return x + 1 }\n\
fn main() {\n    let a = \"alpha\"\n    let b = \"beta\"\n    let c = \"gamma\"\n    var n = 0\n    while n < 3 { n = f(n) }\n    print(a)\n    print(b)\n    print(c)\n    print(n)\n}\n";

struct Out {
    result: Result<Value, VmError>,
    output: String,
    charges: Vec<(PreparePhase, u64, bool)>,
    live: Option<u32>,
    points: u32,
}

fn run(m: &BytecodeModule, limits: &Limits, fail: Option<u32>) -> Out {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).expect("verifies");
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out = Vec::new();
    LAST_LIVE.with(|l| l.set(None));
    let _ = take_prepare();
    fail_prep_reservation(fail);
    let result = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    let points = prep_points();
    fail_prep_reservation(None);
    Out {
        result,
        output: String::from_utf8(out).expect("utf-8"),
        charges: take_prepare(),
        live: LAST_LIVE.with(std::cell::Cell::get),
        points,
    }
}

#[test]
fn every_preparation_reservation_failure_is_controlled_and_rolls_back() {
    let m = compile(SRC);
    let ok = run(&m, &Limits::default(), None);
    assert!(ok.result.is_ok(), "{:?}", ok.result);
    assert_eq!(ok.output, "alpha\nbeta\ngamma\n3\n");
    assert_eq!(ok.live, Some(0));
    // The seam must be reached at every reservation point of the preparation path: type resolver, entry arguments,
    // reference-register sets (2), compact stream (2), constant table. A point that bypasses the seam changes this count.
    assert_eq!(ok.points, 7, "preparation reservation points reached");
    let phases_ok: Vec<PreparePhase> = ok.charges.iter().map(|c| c.0).collect();
    for k in 1..=ok.points {
        let r = run(&m, &Limits::default(), Some(k));
        assert!(
            matches!(r.result, Err(VmError::HeapStorageUnavailable)),
            "point {k}: {:?}",
            r.result
        );
        assert_eq!(r.output, "", "point {k}: no instruction may run");
        // Point 1 (entry arguments) fails before the run's heap exists: no teardown, nothing live.
        assert!(
            r.live.is_none() || r.live == Some(0),
            "point {k}: live objects after teardown {:?}",
            r.live
        );
        let phases: Vec<PreparePhase> = r.charges.iter().map(|c| c.0).collect();
        assert!(
            phases.len() <= phases_ok.len() && phases[..] == phases_ok[..phases.len()],
            "point {k}: charges {phases:?}"
        );
        assert_eq!(
            r.points, k,
            "point {k}: preparation stops at the failing point"
        );
    }
}

#[test]
fn a_real_object_limit_during_constants_releases_the_partial_constant_table() {
    let m = compile(SRC);
    // The string constants are the only objects preparation allocates here; refuse the k-th one with a real limit.
    let n_obj = m
        .consts
        .entries()
        .iter()
        .filter(|c| matches!(c, pura_bytecode::Const::Str(_)))
        .count() as u32;
    assert!(
        n_obj >= 3,
        "fixture has at least three string constants ({n_obj})"
    );
    for k in 0..n_obj {
        let limits = Limits {
            max_objects: k,
            ..Limits::default()
        };
        let r = run(&m, &limits, None);
        assert!(
            matches!(r.result, Err(VmError::ObjectLimitExceeded { .. })),
            "max_objects {k}: {:?}",
            r.result
        );
        assert_eq!(r.output, "", "max_objects {k}");
        assert_eq!(
            r.live,
            Some(0),
            "max_objects {k}: the {k} constants already materialized must be released"
        );
        assert_eq!(
            r.charges.last().map(|c| c.0),
            Some(PreparePhase::Constants),
            "max_objects {k}"
        );
    }
    let r = run(
        &m,
        &Limits {
            max_objects: n_obj,
            ..Limits::default()
        },
        None,
    );
    assert!(r.result.is_ok(), "exactly enough objects: {:?}", r.result);
}
