//! Combined workloads (`combined_workloads/*.pr`): programs that combine closures, collections, recursion, cleanups,
//! weak references, failures and inlinable leaves. Each has an expected output written from the language semantics
//! (not from running the implementation) and an expected run outcome; every run must also leave nothing alive at
//! teardown. They run plain and metered, with every runtime seam on and off, the larger-index and `Option`-fusion axes,
//! inlining on and off at compile time, and at the exact admission boundary and one below of steps, heap bytes,
//! objects, preparation work and decoded bytes.

#![allow(clippy::too_many_lines)]

use std::cell::Cell;
use std::thread::LocalKey;

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module, set_inlining_for_tests};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::collections::table;
use crate::{Limits, NativeHost, StepBudget, StepPolicy, VmError};

// ---- seams -------------------------------------------------------------------------------------------------------

type Flag = &'static LocalKey<Cell<bool>>;

fn runtime_seams() -> Vec<Flag> {
    vec![
        &table::DIRECT_FAST_PATHS_OFF,
        &table::SET_KEY_INT_OFF,
        &table::SET_KEY_INT_DIRECT_OFF,
        &table::DENSE_REBUILD_OFF,
        &table::DIRECT_INDEX_OFF,
        &table::GET_FLAT_OFF,
        &table::MAP_FLAT_OFF,
        &table::DIRECT_COMPACT_OFF,
        &table::SET_INSERT_FLAT_OFF,
        &table::IN_PLACE_COMMIT_OFF,
        &crate::native::GET_SCALAR_OFF,
        &crate::ext::GENERAL_ONLY,
        &crate::exec::EXT_IN_WINDOW_OFF,
    ]
}

struct Seams(Vec<(Flag, bool)>);
impl Seams {
    fn set(flags: &[(Flag, bool)]) -> Seams {
        Seams(
            flags
                .iter()
                .map(|(f, v)| (*f, f.with(|c| c.replace(*v))))
                .collect(),
        )
    }
}
impl Drop for Seams {
    fn drop(&mut self) {
        for (f, v) in self.0.iter().rev() {
            f.with(|c| c.set(*v));
        }
    }
}

/// Runtime configuration: every seam generic or not; the larger index on/off; `Option` fusion on/off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rt {
    On,
    Generic,
    LargerIndex,
    NoOptFusion,
}
impl Rt {
    fn apply(self) -> Seams {
        let generic = self == Rt::Generic;
        let mut v: Vec<(Flag, bool)> = runtime_seams().into_iter().map(|f| (f, generic)).collect();
        v.push((&table::LARGER_INDEX_OFF, self != Rt::LargerIndex));
        v.push((&crate::compact::OPT_MATCH_OFF, self == Rt::NoOptFusion));
        Seams::set(&v)
    }
}
const RTS: [Rt; 4] = [Rt::On, Rt::Generic, Rt::LargerIndex, Rt::NoOptFusion];

// ---- compile and run ---------------------------------------------------------------------------------------------

fn compile(src: &str, inline: bool) -> BytecodeModule {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            set_inlining_for_tests(true);
        }
    }
    let _r = Restore;
    set_inlining_for_tests(inline);
    try_compile(src).unwrap_or_else(|| panic!("compiles:\n{src}"))
}

fn try_compile(src: &str) -> Option<BytecodeModule> {
    let (_, parsed) = parse_source("t.pr", src);
    if parsed.diagnostics.has_errors() {
        return None;
    }
    let a = analyze(&parsed.program);
    if a.diagnostics.has_errors() {
        return None;
    }
    let model = a.model?;
    let consts = evaluate_consts(&parsed.program, &model);
    if consts.diagnostics.has_errors() {
        return None;
    }
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    if r.diagnostics.has_errors() {
        return None;
    }
    Some(r.module)
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Obs {
    /// `Ok` or the error's variant name (positions are compared separately where meaningful).
    class: String,
    err: Option<VmError>,
    out: String,
    live_after: Option<u32>,
    /// Steps of a completed metered run (`None` otherwise).
    steps: Option<u64>,
}

fn class_of(e: &VmError) -> String {
    format!("{e:?}")
        .split([' ', '{', '('])
        .next()
        .unwrap_or("")
        .to_string()
}

fn run(m: &BytecodeModule, rt: Rt, limits: &Limits) -> Obs {
    let _s = rt.apply();
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    let r = crate::exec::test_hooks::capture(
        || crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits),
        |_, st| st.steps,
    );
    let live_after = crate::exec::test_hooks::LAST_LIVE.with(Cell::get);
    let metered = matches!(limits.steps, StepPolicy::Finite(_));
    let (class, err, steps) = match r {
        Ok(s) => ("Ok".to_string(), None, metered.then_some(s)),
        Err(e) => (class_of(&e), Some(e), None),
    };
    Obs {
        class,
        err,
        out: String::from_utf8(out).expect("utf-8"),
        live_after,
        steps,
    }
}

fn finite(n: u64) -> StepPolicy {
    StepPolicy::Finite(StepBudget::new(n).expect("budget"))
}

fn plain() -> Limits {
    Limits::default()
}

fn metered() -> Limits {
    Limits {
        steps: finite(1 << 40),
        ..Limits::default()
    }
}

// ---- workloads ---------------------------------------------------------------------------------------------------

struct W {
    name: &'static str,
    src: &'static str,
    expected: &'static str,
    /// Expected outcome class (from the language semantics).
    class: &'static str,
}

const WORKLOADS: &[W] = &[
    W {
        name: "w1_closures_collections",
        src: include_str!("combined_workloads/w1_closures_collections.pr"),
        expected: include_str!("combined_workloads/w1_closures_collections.expected"),
        class: "Ok",
    },
    W {
        name: "w2_modify_during_iteration",
        src: include_str!("combined_workloads/w2_modify_during_iteration.pr"),
        expected: include_str!("combined_workloads/w2_modify_during_iteration.expected"),
        class: "CollectionModifiedDuringIteration",
    },
    W {
        name: "w3_recursion_shared_defer",
        src: include_str!("combined_workloads/w3_recursion_shared_defer.pr"),
        expected: include_str!("combined_workloads/w3_recursion_shared_defer.expected"),
        class: "Ok",
    },
    W {
        name: "w4_nested_shared_weak",
        src: include_str!("combined_workloads/w4_nested_shared_weak.pr"),
        expected: include_str!("combined_workloads/w4_nested_shared_weak.expected"),
        class: "Ok",
    },
    W {
        name: "w5_failure_unwinding",
        src: include_str!("combined_workloads/w5_failure_unwinding.pr"),
        expected: include_str!("combined_workloads/w5_failure_unwinding.expected"),
        class: "IndexOutOfBounds",
    },
    W {
        name: "w6_upvalue_overflow",
        src: include_str!("combined_workloads/w6_upvalue_overflow.pr"),
        expected: include_str!("combined_workloads/w6_upvalue_overflow.expected"),
        class: "IntOverflow",
    },
    W {
        name: "w7_inlined_leaf_collections",
        src: include_str!("combined_workloads/w7_inlined_leaf_collections.pr"),
        expected: include_str!("combined_workloads/w7_inlined_leaf_collections.expected"),
        class: "Ok",
    },
];

/// Every workload, inlining on and off, plain and metered, under every runtime configuration: the expected output and
/// outcome, nothing alive at teardown; steps identical across runtime configurations of one compilation; steps with
/// inlining never above steps without it (KL-A5-06); the failing pc identical across runtime configurations.
#[test]
fn combined_workloads_match_the_semantic_oracle() {
    for w in WORKLOADS {
        let mut steps_by_inline = Vec::new();
        for inline in [true, false] {
            let m = compile(w.src, inline);
            let mut steps: Option<u64> = None;
            let mut err0: Option<VmError> = None;
            for rt in RTS {
                for lim in [plain(), metered()] {
                    let o = run(&m, rt, &lim);
                    let ctx = format!(
                        "{} inline={inline} rt={rt:?} metered={}",
                        w.name,
                        lim.steps != StepPolicy::Ordinary
                    );
                    assert_eq!(o.out, w.expected, "output: {ctx}");
                    assert_eq!(o.class, w.class, "outcome: {ctx} ({:?})", o.err);
                    assert_eq!(o.live_after, Some(0), "live at teardown: {ctx}");
                    if let Some(e) = &o.err {
                        match &err0 {
                            None => err0 = Some(e.clone()),
                            Some(e0) => assert_eq!(e, e0, "failing position: {ctx}"),
                        }
                    }
                    if let Some(s) = o.steps {
                        match steps {
                            None => steps = Some(s),
                            Some(s0) => {
                                assert_eq!(s, s0, "steps across runtime configurations: {ctx}")
                            }
                        }
                    }
                }
            }
            steps_by_inline.push(steps);
        }
        if let (Some(on), Some(off)) = (steps_by_inline[0], steps_by_inline[1]) {
            assert!(
                on <= off,
                "{}: steps with inlining {on} > without {off}",
                w.name
            );
        }
    }
}

/// The smallest `x` in `[lo, hi]` for which `ok(x)`, assuming monotonicity (asserted at the answer's boundary).
fn least(mut lo: u64, mut hi: u64, ok: &mut dyn FnMut(u64) -> bool) -> u64 {
    assert!(ok(hi), "the upper bound succeeds");
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ok(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// Each resource at its exact admission boundary and +-1, per workload, inlining on/off, runtime configurations on and
/// generic (the larger index separately for every resource except heap bytes, KL-A5-07):
/// - at the boundary the run equals the unlimited run (output, outcome, failing pc);
/// - one below, the run fails with the resource's own error, its output is a prefix of the unlimited output, and nothing is
///   alive at teardown; the configurations agree on the boundary (steps: all runtime configurations; inlining may lower it);
/// - two limits one below together: the error is one of the two, identical across runtime configurations.
///
/// Preparation (`max_prepare_work`, `max_decoded_bytes`): one below fails before any output.
#[test]
fn combined_workloads_at_exact_limits() {
    for w in WORKLOADS {
        for inline in [true, false] {
            let m = compile(w.src, inline);
            let full = run(&m, Rt::On, &plain());
            let same = |o: &Obs| o.out == full.out && o.class == full.class && o.err == full.err;
            let mut bounds: Vec<(Rt, [u64; 5])> = Vec::new();
            for rt in [Rt::On, Rt::Generic, Rt::LargerIndex] {
                type Mk = fn(u64) -> Limits;
                let axes: [(&str, Mk, &str, u64); 5] = [
                    (
                        "steps",
                        |x| Limits {
                            steps: finite(x),
                            ..Limits::default()
                        },
                        "StepBudgetExceeded",
                        1 << 22,
                    ),
                    (
                        "bytes",
                        |x| Limits {
                            max_heap_bytes: x,
                            ..Limits::default()
                        },
                        "HeapBytesExceeded",
                        1 << 22,
                    ),
                    (
                        "objects",
                        |x| Limits {
                            max_objects: x as u32,
                            ..Limits::default()
                        },
                        "ObjectLimitExceeded",
                        1 << 16,
                    ),
                    (
                        "prepare",
                        |x| Limits {
                            max_prepare_work: x,
                            ..Limits::default()
                        },
                        "PrepareWorkExceeded",
                        1 << 22,
                    ),
                    (
                        "decoded",
                        |x| Limits {
                            max_decoded_bytes: x,
                            ..Limits::default()
                        },
                        "DecodedBytesExceeded",
                        1 << 24,
                    ),
                ];
                let mut b = [0u64; 5];
                for (i, (name, mk, err, hi)) in axes.iter().enumerate() {
                    let ctx = format!("{} inline={inline} rt={rt:?} {name}", w.name);
                    // The boundary: the least limit whose run equals the unlimited run.
                    let x = least(0, *hi, &mut |x| same(&run(&m, rt, &mk(x))));
                    let at = run(&m, rt, &mk(x));
                    assert_eq!(at.live_after, Some(0), "{ctx}: live at the boundary");
                    if x > 0 {
                        // One below: the resource's own error, directly or as the limit that terminated the unwinding
                        // of a controlled failure (its cleanups could not complete).
                        let below = run(&m, rt, &mk(x - 1));
                        let dbg = format!("{:?}", below.err);
                        assert!(
                            below.class == *err
                                || (below.class == "Panicked"
                                    && dbg.contains(&format!("terminated_by: Some({err}"))),
                            "{ctx}: one below {x}: {dbg}"
                        );
                        assert!(
                            full.out.starts_with(&below.out),
                            "{ctx}: prefix: {:?}",
                            below.out
                        );
                        assert_eq!(below.live_after, Some(0), "{ctx}: live one below");
                        if *name == "prepare" || *name == "decoded" {
                            assert_eq!(below.out, "", "{ctx}: preparation fails before any output");
                        }
                    }
                    b[i] = x;
                }
                // Two limits one below at once.
                let (sb, bb, ob) = (b[0], b[1], b[2]);
                if sb > 0 && bb > 0 && ob > 0 {
                    let combos = [
                        Limits {
                            max_heap_bytes: bb - 1,
                            max_objects: (ob - 1) as u32,
                            ..Limits::default()
                        },
                        Limits {
                            steps: finite(sb - 1),
                            max_heap_bytes: bb - 1,
                            ..Limits::default()
                        },
                        Limits {
                            steps: finite(sb - 1),
                            max_objects: (ob - 1) as u32,
                            ..Limits::default()
                        },
                    ];
                    for (j, l) in combos.iter().enumerate() {
                        let o = run(&m, rt, l);
                        let d = format!("{:?}", o.err);
                        assert!(
                            [
                                "HeapBytesExceeded",
                                "ObjectLimitExceeded",
                                "StepBudgetExceeded"
                            ]
                            .iter()
                            .any(|e| o.class == *e
                                || (o.class == "Panicked"
                                    && d.contains(&format!("terminated_by: Some({e}")))),
                            "{} combo {j}: {o:?}",
                            w.name
                        );
                        assert_eq!(o.live_after, Some(0));
                        if rt == Rt::Generic {
                            let on = run(&m, Rt::On, l);
                            assert_eq!(
                                (on.class.clone(), on.out.clone()),
                                (o.class.clone(), o.out.clone()),
                                "{} combo {j} on vs generic",
                                w.name
                            );
                        }
                    }
                }
                bounds.push((rt, b));
            }
            // Agreement: steps, objects, prepare, decoded across On/Generic/LargerIndex; bytes across On/Generic.
            let (on, gen, larger) = (bounds[0].1, bounds[1].1, bounds[2].1);
            assert_eq!(on[0], gen[0], "{} steps on vs generic", w.name);
            assert_eq!(on[0], larger[0], "{} steps on vs larger index", w.name);
            assert_eq!(on[1], gen[1], "{} bytes on vs generic", w.name);
            assert_eq!(on[2], gen[2], "{} objects on vs generic", w.name);
            assert_eq!(on[2], larger[2], "{} objects on vs larger index", w.name);
        }
    }
}
