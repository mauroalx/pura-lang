//! The fused per-frame-class charge of the metered switch window's self calls (path probes and exactness).
use crate::exec::{FUSED_SELF_CALLS, FUSED_SELF_CALL_OFF, HEAD_SELF_CALLS};
use crate::switch_window_frame_tests::{run, ERRMID, FIB};

const TAK: &str = "fn tak(x: Int, y: Int, z: Int) -> Int { if y >= x { return z } return tak(tak(x - 1, y, z), tak(y - 1, z, x), tak(z - 1, x, y)) }\nfn main() { print(tak(7, 4, 0)) }\n";
const TAIL_ERR: &str = "fn t(n: Int, k: Int) -> Int {\n    if n < 1 { return k * 4611686018427387904 }\n    return t(n - 1, k + 1)\n}\nfn main() { print(t(30, 1)) }\n";
const MIXED: &str = "// Scalar Moves (proven) next to reference registers in the same frames, across calls with residues and ancestor\n// windows that hold live references.\nrecord Box { v: Int, s: String }\nfn leaf(a: Int, b: Int) -> Int {\n    let c = a\n    let d = b\n    return c + d\n}\nfn mid(x: Int, tag: String) -> Box {\n    let n = x\n    let t = tag\n    let k = leaf(n, n)\n    let b = Box { v: k, s: t }\n    let m = n\n    return Box { v: b.v + m, s: b.s }\n}\nfn deep(d: Int, tag: String) -> Int {\n    if d == 0 {\n        return mid(d, tag).v\n    }\n    let keep = Box { v: d, s: tag }\n    let z = d\n    let r = deep(d - 1, tag)\n    return r + keep.v + z\n}\nfn main() {\n    var i = 0\n    var acc = 0\n    while i < 3 {\n        acc = acc + deep(6, \"t\")\n        i = i + 1\n    }\n    print(acc)\n}\n";
const DEEP: &str = "fn d(n: Int) -> Int {\n    if n < 0 { return 0 }\n    return d(n + 1)\n}\nfn main() { print(d(0)) }\n";

fn counters() -> (u64, u64) {
    (
        FUSED_SELF_CALLS.with(std::cell::Cell::get),
        HEAD_SELF_CALLS.with(std::cell::Cell::get),
    )
}

fn reset() {
    FUSED_SELF_CALLS.with(|c| c.set(0));
    HEAD_SELF_CALLS.with(|c| c.set(0));
}

fn run_seam(
    src: &str,
    budget: Option<u64>,
    shadow_off: bool,
    no_fuse: bool,
) -> (String, String, u64) {
    FUSED_SELF_CALL_OFF.with(|c| c.set(no_fuse));
    let r = run(src, budget, shadow_off);
    FUSED_SELF_CALL_OFF.with(|c| c.set(false));
    r
}

/// The fused entry runs on tak with a large budget (metered), never in plain mode, and never with the seam set.
#[test]
fn fused_path_runs_on_tak() {
    for shadow_off in [true, false] {
        reset();
        let (res, out, _) = run_seam(TAK, Some(1_000_000_000), shadow_off, false);
        assert!(res.starts_with("Ok"), "{res}");
        assert_eq!(out, "4\n");
        let (fused, head) = counters();
        assert!(fused > 100, "fused entries: {fused}");
        assert_eq!(
            head, 0,
            "every switched self call fused with a large budget"
        );
        reset();
        let (res, out, _) = run_seam(TAK, None, shadow_off, false);
        assert!(res.starts_with("Ok"), "{res}");
        assert_eq!(out, "4\n");
        assert_eq!(counters(), (0, 0), "plain mode has no fused entry");
        reset();
        let (_, out, _) = run_seam(TAK, Some(1_000_000_000), shadow_off, true);
        assert_eq!(out, "4\n");
        assert_eq!(counters().0, 0, "the seam disables the fused entry");
        assert!(counters().1 > 100, "the seam takes the head");
    }
}

/// Every budget 0..=bound+1 and unbounded: result, output and final counter identical with and without the fused entry
/// (the seam), shadow off and on. tak(7, 4, 0)'s least completing budget is 9573 (the reference CLI's), and 9572 is
/// refused. Near the refusal point the head path runs (the counter after a switched call above `lim`).
#[test]
fn every_budget_exact() {
    let progs: [(&str, u64); 6] = [
        (TAK, 9573),
        (FIB, 3954),
        (ERRMID, 400),
        (TAIL_ERR, 310),
        (DEEP, 7164),
        (MIXED, 416),
    ];
    for (i, (src, bound)) in progs.into_iter().enumerate() {
        for shadow_off in [true, false] {
            let mut heads_near_limit = 0u64;
            let mut fused_any = 0u64;
            for b in (0..=bound + 1).map(Some).chain([None]) {
                reset();
                let on = run_seam(src, b, shadow_off, false);
                let (f, h) = counters();
                fused_any += f;
                if b.is_some() {
                    heads_near_limit += h;
                }
                let off = run_seam(src, b, shadow_off, true);
                assert_eq!(on, off, "budget {b:?}, shadow_off {shadow_off}: {src}");
            }
            if i == 0 {
                let ok = run_seam(src, Some(9573), shadow_off, false);
                assert!(ok.0.starts_with("Ok") && ok.1 == "4\n", "{ok:?}");
                let no = run_seam(src, Some(9572), shadow_off, false);
                assert!(no.0.contains("StepBudgetExceeded"), "{no:?}");
                assert!(fused_any > 0, "the fused entry ran in the sweep");
                assert!(
                    heads_near_limit > 0,
                    "the head path ran near the refusal point"
                );
            }
        }
    }
}
