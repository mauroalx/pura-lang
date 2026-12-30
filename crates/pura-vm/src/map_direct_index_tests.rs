//! The direct-mapped `Int`-key index mode and the flattened `Int`-key get of the compiled / fused map match,
//! end to end.
//!
//! Each program runs in the same binary with both on and with both off (seams `DIRECT_INDEX_OFF`: every table stays in the
//! hash mode; `GET_FLAT_OFF`: the get takes `get_int_in`). Required: identical result (with the error and its pc),
//! output and exact step total, and identical result and output at every swept object limit, heap byte limit, step
//! budget and key-work limit; each new path is reached (counters) with the seams clear and none with them set.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::collections::table::{
    tree_only_guard, DIRECT_INDEX_OFF, DIRECT_PLACED, GET_FLAT, GET_FLAT_OFF, TO_DIRECT_INDEX,
    TO_HASH_INDEX,
};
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

/// The whole outcome: the result (an error with its pc) and the output.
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

struct Off(bool, bool);
impl Off {
    fn set(off: bool) -> Off {
        Off(
            DIRECT_INDEX_OFF.with(|c| c.replace(off)),
            GET_FLAT_OFF.with(|c| c.replace(off)),
        )
    }
}
impl Drop for Off {
    fn drop(&mut self) {
        DIRECT_INDEX_OFF.with(|c| c.set(self.0));
        GET_FLAT_OFF.with(|c| c.set(self.1));
    }
}

/// [to direct, direct placements, direct → hash conversions, flattened gets].
type Counts = [u64; 4];
fn take_counts() -> Counts {
    [
        TO_DIRECT_INDEX.with(|c| c.replace(0)),
        DIRECT_PLACED.with(|c| c.replace(0)),
        TO_HASH_INDEX.with(|c| c.replace(0)),
        GET_FLAT.with(|c| c.replace(0)),
    ]
}

/// One form's fingerprint: the unlimited outcome, the exact step total, and the outcome at every object limit
/// `0..=objs`, heap-byte limit `0..=bytes` (step `bstep`), step budget `0..=total + 2` and key-work limit `0..=6`, plus
/// the path counters of the unlimited run.
fn fingerprint(
    m: &BytecodeModule,
    off: bool,
    objs: u32,
    bytes: u64,
    bstep: usize,
) -> (Vec<String>, Counts) {
    let _g = Off::set(off);
    take_counts();
    let reference = run(m, &Limits::default());
    let counts = take_counts();
    let total = steps(m, &reference);
    let mut fp = vec![format!("unlimited {reference:?}"), format!("steps {total}")];
    for n in 0..=objs {
        let l = Limits {
            max_objects: n,
            ..Limits::default()
        };
        fp.push(format!("objects {n} {:?}", run(m, &l)));
    }
    for b in (0..=bytes).step_by(bstep) {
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
        fp.push(format!("key work {kw} {:?}", run(m, &l)));
    }
    take_counts();
    (fp, counts)
}

const P_HASH: &str = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    var s = 0\n    while i < 90 {\n        m[i % 37] = i\n        let k = (i * 7) % 23\n        match m.remove(k) {\n            Some(v) => { s = s + v }\n            None => { m[k + 50] = i }\n        }\n        match m.get(i % 41) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        if i % 30 == 0 { print(s, m.len()) }\n        i = i + 1\n    }\n    var j = 0\n    while j < 80 {\n        match m.remove(j) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        j = j + 1\n    }\n    print(s, m.len())\n}\n";
const P_HEAP: &str = "fn main() {\n    let m: Map<Int, String> = [:]\n    let w: List<String> = [\"a\", \"bb\", \"ccc\"]\n    var i = 0\n    var n = 0\n    while i < 60 {\n        m[i % 13] = w[i % 3]\n        match m.remove((i * 5) % 17) {\n            Some(v) => { n = n + 1 }\n            None => { }\n        }\n        if i % 20 == 0 { print(n, m.len()) }\n        i = i + 1\n    }\n    print(n, m.len())\n}\n";
const P_OW: &str = "fn main() {\n    let m: Map<Int, Int> = [:]\n    m[1] = 1\n    m[1] = 2\n    m[2] = 3\n    m[1] = 4\n    print(m.len())\n}\n";

/// Keys that outgrow the direct range (`3i + 1`, `3i + 2`): a table that enters direct mode at a growth turns back into
/// the hash mode in place at the first out-of-range key, re-enters at the next growth, and so on; gets and removals
/// (compiled matches) between; then negative keys (outside every direct range).
const P_GROW: &str = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    var s = 0\n    while i < 120 {\n        m[i * 3 + 1] = i\n        match m.get(i * 2) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        if i % 7 == 0 {\n            match m.remove(i + 1) {\n                Some(v) => { s = s + v }\n                None => { m[i * 3 + 2] = s }\n            }\n        }\n        i = i + 1\n    }\n    m[0 - 5] = s\n    m[0 - 9] = 1\n    match m.get(0 - 5) {\n        Some(v) => { s = s + v }\n        None => { }\n    }\n    match m.remove(0 - 9) {\n        Some(v) => { s = s + v }\n        None => { }\n    }\n    print(s, m.len())\n}\n";

/// A get that hits before any other operation charges two units of key work: under a key-work limit of one the get's hash
/// hit (one unit after the pre-walk's one) is the first refusal (the flattened get must charge it, as `get_int_in` does).
const P_GET_FIRST: &str = "fn main() {\n    let m: Map<Int, Int> = [:]\n    m[1] = 10\n    m[2] = 20\n    match m.get(1) {\n        Some(v) => { print(v) }\n        None => { print(0) }\n    }\n    match m.get(7) {\n        Some(v) => { print(v) }\n        None => { print(0) }\n    }\n    print(m.len())\n}\n";

/// A dense `Set<Int>` (shares the table): direct after its first growths; inserts, membership tests and removals.
const P_SET: &str = "fn main() {\n    let st: Set<Int> = Set::of()\n    var i = 0\n    var n = 0\n    while i < 100 {\n        if st.insert((i * 7) % 61) { n = n + 1 }\n        if st.contains(i % 50) { n = n + 2 }\n        if i % 3 == 0 { if st.remove(i % 40) { n = n + 3 } }\n        i = i + 1\n    }\n    print(n, st.len())\n}\n";

fn check(name: &str, src: &str, objs: u32, bytes: u64, bstep: usize) -> Counts {
    let m = lower(src);
    let (on, c_on) = fingerprint(&m, false, objs, bytes, bstep);
    let (off, c_off) = fingerprint(&m, true, objs, bytes, bstep);
    assert_eq!(on[0], off[0], "{name}: unlimited outcome");
    assert_eq!(on[1], off[1], "{name}: exact step total");
    assert_eq!(on.len(), off.len(), "{name}: sweep sizes");
    for (a, b) in on.iter().zip(off.iter()) {
        assert_eq!(a, b, "{name}: direct-mode paths vs the hash-mode paths");
    }
    assert_eq!(
        c_off,
        [0, 0, 0, 0],
        "{name}: seams set reach no direct-mode path"
    );
    c_on
}

/// The direct mode and the flattened get are reached, and every outcome equals the hash-mode paths' (result with its error
/// and pc, output, exact steps) at every swept object limit, byte limit, step budget and key-work limit.
#[test]
fn direct_mode_and_flat_get_match_the_hash_mode_paths_at_every_limit() {
    // This test pins the direct-index entry rule (the index exponent of the former growth rule); the larger direct index
    // at a growth, which has its own tests (`collections::direct_compaction_tests::larger_direct_index_*`,
    // `map_set_int_tests::larger_direct_index_*`), is off.
    struct LargerIndexOff(bool);
    impl Drop for LargerIndexOff {
        fn drop(&mut self) {
            crate::collections::table::LARGER_INDEX_OFF.with(|c| c.set(self.0));
        }
    }
    let _larger =
        LargerIndexOff(crate::collections::table::LARGER_INDEX_OFF.with(|c| c.replace(true)));
    let c = check("hash", P_HASH, 40, 16384, 16);
    assert!(
        c[0] > 0 && c[1] > 0 && c[3] > 0,
        "hash: direct mode entered, direct placements, flattened gets: {c:?}"
    );
    // Every key in the overflow tree (tree-only seam): no direct mode; the flattened get's bounded tree search.
    let c = {
        let _t = tree_only_guard();
        check("tree", P_HASH, 40, 16384, 16)
    };
    assert!(
        c[0] == 0 && c[1] == 0 && c[3] > 0,
        "tree: no direct mode, flattened gets: {c:?}"
    );
    let c = check("grow", P_GROW, 40, 16384, 16);
    assert!(
        c[0] > 1 && c[2] > 0 && c[3] > 0,
        "grow: direct mode entered more than once, conversions back: {c:?}"
    );
    let c = check("heap", P_HEAP, 40, 16384, 16);
    assert!(
        c[0] > 0 && c[1] > 0,
        "heap: direct mode with heap values: {c:?}"
    );
    let c = check("overwrite", P_OW, 8, 2048, 8);
    assert_eq!(c[2], 0, "overwrite: {c:?}");
    let c = check("get first", P_GET_FIRST, 8, 2048, 8);
    assert_eq!(c[3], 2, "get first: two flattened gets: {c:?}");
    let c = check("set", P_SET, 40, 16384, 16);
    assert!(c[0] > 0 && c[1] > 0, "set: direct mode in a set: {c:?}");
}
