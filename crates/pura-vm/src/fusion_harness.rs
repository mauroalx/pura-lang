//! Shared differential harness for the superinstructions: every program runs in the same binary with the fusions
//! enabled and disabled (`compact::FUSIONS_ON`), and every observable must be equal — result or error (with its function
//! and pc), output, objects at teardown — under the unmetered policy and at every step budget around the exact boundary
//! (or at every budget, for small programs). Each enabled run must execute the fusion under test (`exec::SUPERINSTRUCTION_HITS`);
//! each disabled run must execute none.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy};

pub(crate) fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(
        !a.diagnostics.has_errors(),
        "analysis: {:?}\n{src}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

fn finite(n: u64) -> StepPolicy {
    StepPolicy::Finite(StepBudget::new(n).expect("within the supported budget"))
}

/// Everything observable of one run.
#[derive(Debug, PartialEq, Eq, Clone)]
pub(crate) struct Outcome {
    pub(crate) result: String,
    pub(crate) output: String,
    pub(crate) live: Option<u32>,
}

/// Restores the fusion switch when dropped (also when an assertion unwinds).
struct Fuse;
impl Fuse {
    fn set(on: bool) -> Fuse {
        crate::compact::FUSIONS_ON.with(|c| c.set(on));
        Fuse
    }
}
impl Drop for Fuse {
    fn drop(&mut self) {
        crate::compact::FUSIONS_ON.with(|c| c.set(true));
    }
}

/// One run of `main` with the fusions `on` or off: the outcome and the hit counters.
pub(crate) fn run(m: &BytecodeModule, limits: &Limits, on: bool) -> (Outcome, [u64; 4]) {
    let _g = Fuse::set(on);
    let host = NativeHost::standard();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    crate::exec::test_hooks::LAST_LIVE.with(|l| l.set(None));
    crate::exec::SUPERINSTRUCTION_HITS.with(|c| c.set([0; 4]));
    let res = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    (
        Outcome {
            result: format!("{res:?}"),
            output: String::from_utf8(out).expect("utf-8"),
            live: crate::exec::test_hooks::LAST_LIVE.with(std::cell::Cell::get),
        },
        crate::exec::SUPERINSTRUCTION_HITS.with(std::cell::Cell::get),
    )
}

/// Both configurations under `limits`: equal outcomes; the enabled run executed fusion `idx` (when `must_hit`), the
/// disabled run executed no fusion.
fn both(
    m: &BytecodeModule,
    limits: &Limits,
    idx: usize,
    must_hit: bool,
    what: &str,
) -> (Outcome, u64) {
    let (on, hon) = run(m, limits, true);
    let (off, hoff) = run(m, limits, false);
    assert_eq!(on, off, "{what}: the fused and unfused runs differ");
    assert_eq!(hoff, [0; 4], "{what}: a disabled run executed a fusion");
    if must_hit {
        assert!(
            hon[idx] > 0,
            "{what}: the fusion under test did not run ({hon:?})"
        );
    }
    (on, hon[idx])
}

/// The smallest step budget under which the program gives `reference` (binary search), in one configuration.
fn boundary(m: &BytecodeModule, reference: &Outcome, on: bool) -> u64 {
    let same = |x: u64| {
        let l = Limits {
            steps: finite(x),
            ..Limits::default()
        };
        run(m, &l, on).0 == *reference
    };
    let hi = 1u64 << 24;
    assert!(same(hi), "the reference outcome at the upper bound");
    let (mut lo, mut hi) = (0u64, hi);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if same(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// The full differential comparison of one program for fusion `idx`: unmetered and generously metered reference runs,
/// the exact step boundary in each configuration (equal), and every step budget from 0 to the boundary + 1 (equal
/// outcomes; the fusion must have run whenever the budget reaches the end). Returns the reference outcome and the
/// number of fused executions in the reference run.
pub(crate) fn differential(name: &str, src: &str, idx: usize) -> (Outcome, u64) {
    let m = compile(src);
    let (reference, hits) = both(
        &m,
        &Limits::default(),
        idx,
        true,
        &format!("{name}: unmetered"),
    );
    let generous = Limits {
        steps: finite(1 << 24),
        ..Limits::default()
    };
    let (metered, mhits) = both(&m, &generous, idx, true, &format!("{name}: metered"));
    assert_eq!(
        metered, reference,
        "{name}: metered and unmetered outcomes differ"
    );
    assert_eq!(
        mhits, hits,
        "{name}: metered and unmetered fused counts differ"
    );
    let b_on = boundary(&m, &reference, true);
    let b_off = boundary(&m, &reference, false);
    assert_eq!(
        b_on, b_off,
        "{name}: the step boundary differs with the fusion"
    );
    assert!(
        b_on > 0 && b_on < 20_000,
        "{name}: boundary {b_on} is not small enough to enumerate"
    );
    for x in 0..=b_on + 1 {
        let l = Limits {
            steps: finite(x),
            ..Limits::default()
        };
        both(&m, &l, idx, x >= b_on, &format!("{name}: step budget {x}"));
    }
    (reference, hits)
}
