//! The direct-mode fast paths of the map removal and index write (`table::map_remove_int_direct`, the direct
//! form of `table::map_set_int_flat`), the inlined work-unit charge, the transient admission of a reservation returned at
//! once (`Heap::admit_transient`, used by the scalar get and the direct removal of an absent key) and the index write's
//! skipped search of an empty overflow tree.
//!
//! Each program runs with the direct paths (the default) and with the seam set (every operation on the flattened paths,
//! which the earlier rounds compared with the generic ones): identical result (with the error and its pc), output and
//! exact step total, and identical outcome at every swept object limit, heap-byte limit, step budget and key-work limit.
//! Counters show which path ran: the direct paths on a direct-mode table, the flattened paths once the table has left
//! direct mode (a key outside the index) or was never direct.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::collections::table::{
    DIRECT_FAST_PATHS_OFF, DIRECT_REMOVES, DIRECT_REMOVES_ABSENT, DIRECT_SETS, DIRECT_SETS_NEW,
    GET_FLAT, MAP_REMOVE_FLAT, MAP_SET_FLAT,
};
use crate::rheap::TRANSIENT_ADMISSIONS;
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

fn lower(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(!a.diagnostics.has_errors(), "analysis: {src}");
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

fn run(m: &BytecodeModule, limits: &Limits) -> (String, String) {
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    let res = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    (format!("{res:?}"), String::from_utf8(out).expect("utf-8"))
}

fn finite(n: u64) -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(n).expect("budget")),
        ..Limits::default()
    }
}

/// The least step budget whose outcome equals the unlimited outcome (one less differs).
fn steps(m: &BytecodeModule, reference: &(String, String)) -> u64 {
    let ok = |n: u64| &run(m, &finite(n)) == reference;
    let mut hi = 1u64 << 12;
    while !ok(hi) {
        assert!(hi < 1 << 30, "completes within 2^30 steps");
        hi *= 2;
    }
    let mut lo = 1u64;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ok(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    assert!(!ok(lo - 1), "one step less differs");
    lo
}

fn fingerprint(m: &BytecodeModule) -> Vec<String> {
    let reference = run(m, &Limits::default());
    let total = steps(m, &reference);
    let mut fp = vec![format!("unlimited {reference:?}"), format!("steps {total}")];
    for n in 0..=24u32 {
        let l = Limits {
            max_objects: n,
            ..Limits::default()
        };
        fp.push(format!("objects {n} {:?}", run(m, &l)));
    }
    for b in (0..=16384u64).step_by(16) {
        let l = Limits {
            max_heap_bytes: b,
            ..Limits::default()
        };
        fp.push(format!("bytes {b} {:?}", run(m, &l)));
    }
    for s in 0..=total + 2 {
        fp.push(format!("budget {s} {:?}", run(m, &finite(s))));
    }
    for kw in 0..=6 {
        let l = Limits {
            max_key_work: kw,
            ..Limits::default()
        };
        fp.push(format!("keywork {kw} {:?}", run(m, &l)));
    }
    fp
}

/// Restores the direct-mode seam when dropped.
struct Off(bool);
impl Drop for Off {
    fn drop(&mut self) {
        DIRECT_FAST_PATHS_OFF.with(|c| c.set(self.0));
    }
}

/// The path counters, in order: direct removal, direct removal of an absent key, direct index write, direct new key
/// placed in place, transient admission, flattened get (every get), flattened removal (also counted by a direct one),
/// flattened index write (every index write).
fn take() -> [u64; 8] {
    let t = |c: &'static std::thread::LocalKey<std::cell::Cell<u64>>| c.with(|c| c.replace(0));
    [
        t(&DIRECT_REMOVES),
        t(&DIRECT_REMOVES_ABSENT),
        t(&DIRECT_SETS),
        t(&DIRECT_SETS_NEW),
        t(&TRANSIENT_ADMISSIONS),
        t(&GET_FLAT),
        t(&MAP_REMOVE_FLAT),
        t(&MAP_SET_FLAT),
    ]
}

/// A direct-mode map (dense `Int` keys): new keys, overwrites, gets (hits and misses), removals (hits, misses, enough to
/// compact), then a negative key that turns the index back into the hash mode, and the same operations again.
const DIRECT: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    var i = 0
    while i < 40 {
        m[i] = i * 3
        i = i + 1
    }
    var s = 0
    i = 0
    while i < 60 {
        m[i % 50] = i
        match m.get(i % 70) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        match m.remove((i * 7) % 64) {
            Some(v) => { s = s + v }
            None => { s = s + 1 }
        }
        i = i + 1
    }
    print(s, m.len())
    m[0 - 5] = 1
    i = 0
    while i < 30 {
        m[i % 45] = i
        match m.get(i % 47) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        match m.remove((i * 5) % 41) {
            Some(v) => { s = s + v }
            None => { s = s + 1 }
        }
        i = i + 1
    }
    print(s, m.len())
}
";

/// The admission of the `Option` that is not built is the only admission of each get and removal: under one object (the
/// map) the first one (an absent key's removal) refuses before any output. Each operation is followed by an output, so a
/// refusal moved to a later operation is visible: the first overwrite (its key-work charge refuses under one unit), the
/// first absent removal (its admission refuses under one object), the first get.
const TIGHT: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    var i = 0
    while i < 6 {
        m[i * 2] = i
        i = i + 1
    }
    m[2] = 7
    print(m.len())
    var s = 0
    i = 0
    while i < 10 {
        match m.remove(i + 1) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        print(s)
        match m.get(i) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        print(s)
        i = i + 1
    }
}
";

/// Gets first: the first get (it finds its key) is the first operation that charges a second unit of key work (under one
/// unit it refuses before any output; a get that charged less would print).
const GETS_FIRST: &str = "fn main() {
    let m: Map<Int, Int> = [:]
    var i = 0
    while i < 8 {
        m[i * 3] = i
        i = i + 1
    }
    var s = 0
    i = 0
    while i < 12 {
        match m.get(i) {
            Some(v) => { s = s + v }
            None => { s = s - 1 }
        }
        print(s)
        i = i + 1
    }
}
";

/// The direct-mode fast paths admit, charge and fail exactly as the flattened paths (the seam set): the same result
/// (with the pc), output and step total, and the same outcome at every swept limit. With the seam clear every direct
/// path ran (and the transient admission); with it set no direct path did and the flattened paths did. (The get does not
/// depend on the seam: it always takes the flattened lookup with the transient admission.)
#[test]
fn direct_paths_match_the_flat_paths_at_every_limit() {
    let progs = [lower(DIRECT), lower(TIGHT), lower(GETS_FIRST)];
    take();
    let a: Vec<String> = progs.iter().flat_map(fingerprint).collect();
    let on = take();
    for (i, what) in [
        "direct removal",
        "direct absent removal",
        "direct index write",
        "direct new key in place",
        "transient admission",
    ]
    .iter()
    .enumerate()
    {
        assert!(on[i] > 0, "{what} ran: {on:?}");
    }
    let b: Vec<String> = {
        let _g = Off(DIRECT_FAST_PATHS_OFF.with(|c| c.replace(true)));
        let b = progs.iter().flat_map(fingerprint).collect();
        let off = take();
        assert_eq!(
            &off[..4],
            &[0; 4],
            "no direct path with the seam set: {off:?}"
        );
        assert!(
            off[5] > 0 && off[6] > 0 && off[7] > 0,
            "the flattened paths ran: {off:?}"
        );
        b
    };
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter().zip(&b) {
        assert_eq!(x, y);
    }
    let one = run(
        &progs[1],
        &Limits {
            max_objects: 1,
            ..Limits::default()
        },
    );
    assert!(
        one.0.contains("ObjectLimitExceeded") && one.1 == "6\n",
        "the first absent removal's admission is the refusal: {one:?}"
    );
    let kw1 = run(
        &progs[1],
        &Limits {
            max_key_work: 1,
            ..Limits::default()
        },
    );
    assert!(
        kw1.0.contains("KeyWorkLimitExceeded") && kw1.1.is_empty(),
        "the first overwrite's key work is the refusal: {kw1:?}"
    );
    let g1 = run(
        &progs[2],
        &Limits {
            max_key_work: 1,
            ..Limits::default()
        },
    );
    assert!(
        g1.0.contains("KeyWorkLimitExceeded") && g1.1.is_empty(),
        "the first get (it finds its key) is the refusal: {g1:?}"
    );
    for kind in [
        "ObjectLimitExceeded",
        "HeapBytesExceeded",
        "StepBudgetExceeded",
        "KeyWorkLimitExceeded",
        "Ok(",
    ] {
        assert!(
            a.iter().any(|l| l.contains(kind)),
            "the sweep reaches {kind}"
        );
    }
}

/// The fallback: a table that leaves direct mode (a key outside its index) runs the flattened paths from then on, and a
/// table that is never direct (it holds a negative key throughout) runs only them; a table that stays direct runs the direct
/// paths for its gets and removals.
#[test]
fn the_fallback_runs_once_the_table_is_not_direct() {
    let stays = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    var s = 0\n    while i < 40 {\n        m[i] = i\n        i = i + 1\n    }\n    i = 0\n    while i < 40 {\n        match m.get(i + 1) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        match m.remove(i - 3) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        i = i + 1\n    }\n    print(s)\n}\n";
    let never = stays.replace(
        "let m: Map<Int, Int> = [:]\n",
        "let m: Map<Int, Int> = [:]\n    m[0 - 1000] = 0\n",
    );
    take();
    let r = run(&lower(stays), &Limits::default());
    assert!(r.0.starts_with("Ok("), "{r:?}");
    let c = take();
    assert!(c[0] > 0 && c[2] > 0, "direct removals and writes: {c:?}");
    assert!(
        c[5] == 40 && c[6] == 40 && c[7] == 40,
        "every operation counted once: {c:?}"
    );
    let r2 = run(&lower(&never), &Limits::default());
    assert!(r2.0.starts_with("Ok("), "{r2:?}");
    let c = take();
    assert_eq!(&c[..4], &[0; 4], "never direct: no direct path: {c:?}");
    assert!(
        c[5] == 40 && c[6] == 40 && c[7] == 41,
        "the flattened paths: {c:?}"
    );
    // Leaving direct mode: the operations before the negative key are direct, the ones after are not.
    let leaves = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    var s = 0\n    while i < 20 {\n        m[i] = i\n        i = i + 1\n    }\n    match m.remove(2) {\n        Some(v) => { s = s + v }\n        None => { }\n    }\n    m[0 - 7] = 1\n    match m.get(4) {\n        Some(v) => { s = s + v }\n        None => { }\n    }\n    match m.remove(5) {\n        Some(v) => { s = s + v }\n        None => { }\n    }\n    print(s)\n}\n";
    take();
    let r3 = run(&lower(leaves), &Limits::default());
    assert_eq!(r3.1, "11\n");
    let c = take();
    assert_eq!(
        c[0], 1,
        "only the removal before the negative key is direct: {c:?}"
    );
    assert_eq!(
        c[6], 2,
        "both removals ran the flattened removal's count: {c:?}"
    );
    assert_eq!(c[5], 1, "the get ran the flattened lookup: {c:?}");
}
