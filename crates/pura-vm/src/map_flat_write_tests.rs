//! Flattened `Int`-key map index write (`table::map_set_int_flat`) and removal (`table::map_remove_int_flat`),
//! and the compaction that skips its child relabel with an empty overflow tree.
//!
//! Each program runs in the same binary with the flattened paths on and off (seam `MAP_FLAT_OFF`: `kind_of` + the generic
//! insertion, `coll_handle` + the generic removal, compaction always relabeling). Required: identical result (with the
//! error and its pc), output and exact step total, and identical result and output at every swept object limit, heap
//! byte limit, step budget and key-work limit; each new path is reached (counters), and is not reached with the seam set.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::collections::table::{
    tree_only_guard, COMPACTIONS, MAP_FLAT_OFF, MAP_REMOVE_FLAT, MAP_REMOVE_TREE, MAP_SET_FLAT,
    RELABEL_SKIPS,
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

struct Off(bool);
impl Off {
    fn set(off: bool) -> Off {
        Off(MAP_FLAT_OFF.with(|c| c.replace(off)))
    }
}
impl Drop for Off {
    fn drop(&mut self) {
        MAP_FLAT_OFF.with(|c| c.set(self.0));
    }
}

type Counts = [u64; 5];
fn take_counts() -> Counts {
    [
        MAP_SET_FLAT.with(|c| c.replace(0)),
        MAP_REMOVE_FLAT.with(|c| c.replace(0)),
        MAP_REMOVE_TREE.with(|c| c.replace(0)),
        COMPACTIONS.with(|c| c.replace(0)),
        RELABEL_SKIPS.with(|c| c.replace(0)),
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

/// Hash-index paths: inserts from an empty map (the index installed at the first growth), overwrites, removals that hit
/// and miss with re-insertion, compactions with an empty overflow tree, a drain to the advisory shrink.
const P_HASH: &str = "fn main() {\n    let m: Map<Int, Int> = [:]\n    var i = 0\n    var s = 0\n    while i < 90 {\n        m[i % 37] = i\n        let k = (i * 7) % 23\n        match m.remove(k) {\n            Some(v) => { s = s + v }\n            None => { m[k + 50] = i }\n        }\n        match m.get(i % 41) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        if i % 30 == 0 { print(s, m.len()) }\n        i = i + 1\n    }\n    var j = 0\n    while j < 80 {\n        match m.remove(j) {\n            Some(v) => { s = s + v }\n            None => { }\n        }\n        j = j + 1\n    }\n    print(s, m.len())\n}\n";

/// Heap values: replaced values released by the index write; removed values come from the generic member call.
const P_HEAP: &str = "fn main() {\n    let m: Map<Int, String> = [:]\n    let w: List<String> = [\"a\", \"bb\", \"ccc\"]\n    var i = 0\n    var n = 0\n    while i < 60 {\n        m[i % 13] = w[i % 3]\n        match m.remove((i * 5) % 17) {\n            Some(v) => { n = n + 1 }\n            None => { }\n        }\n        if i % 20 == 0 { print(n, m.len()) }\n        i = i + 1\n    }\n    print(n, m.len())\n}\n";

/// Overwrites before any other operation that charges two units of key work: under a key-work limit of one the second
/// write's hash hit (one unit after the pre-walk's one) is the first refusal.
const P_OW: &str = "fn main() {\n    let m: Map<Int, Int> = [:]\n    m[1] = 1\n    m[1] = 2\n    m[2] = 3\n    m[1] = 4\n    print(m.len())\n}\n";

/// The list path of an `Int`-index write (the flattened write hands the value back) and its out-of-range error.
const P_LIST: &str = "fn main() {\n    let xs: List<Int> = [1, 2, 3, 4]\n    var i = 0\n    while i < 20 {\n        xs[i % 4] = xs[(i + 1) % 4] + i\n        i = i + 1\n    }\n    print(xs[0], xs[3])\n    xs[4] = 1\n}\n";

fn check(name: &str, src: &str, tree: bool, objs: u32, bytes: u64, bstep: usize) -> Counts {
    let _t = tree.then(tree_only_guard);
    let m = lower(src);
    let (on, c_on) = fingerprint(&m, false, objs, bytes, bstep);
    let (off, c_off) = fingerprint(&m, true, objs, bytes, bstep);
    assert_eq!(on[0], off[0], "{name}: unlimited outcome");
    assert_eq!(on[1], off[1], "{name}: exact step total");
    assert_eq!(on.len(), off.len(), "{name}: sweep sizes");
    for (a, b) in on.iter().zip(off.iter()) {
        assert_eq!(a, b, "{name}: flattened vs generic");
    }
    assert_eq!(
        c_off[0..3],
        [0, 0, 0],
        "{name}: seam off reaches no flattened path"
    );
    assert_eq!(c_off[4], 0, "{name}: seam off skips no relabel");
    assert_eq!(c_on[3], c_off[3], "{name}: the same compactions");
    c_on
}

/// The flattened paths are reached and every outcome equals the generic paths' (result with its error and pc, output,
/// exact steps) at every swept object limit, byte limit and step budget.
#[test]
fn flattened_map_paths_match_the_generic_paths_at_every_limit() {
    let c = check("hash", P_HASH, false, 40, 16384, 16);
    assert!(
        c[0] > 0 && c[1] > 0,
        "hash: flattened write and removal reached: {c:?}"
    );
    assert_eq!(c[2], 0, "hash: no tree key");
    assert!(
        c[3] > 0 && c[4] == c[3],
        "hash: compactions, each with the relabel skipped: {c:?}"
    );
    let c = check("tree", P_HASH, true, 40, 16384, 16);
    assert!(
        c[0] > 0 && c[1] > 0 && c[2] > 0,
        "tree: flattened write, removal, tree unlink: {c:?}"
    );
    assert!(
        c[3] > 0 && c[4] == 0,
        "tree: compactions relabel (non-empty tree): {c:?}"
    );
    let c = check("heap", P_HEAP, false, 40, 16384, 16);
    // A heap-valued removal is neither compiled nor fused (inline-scalar payloads only): the generic native call.
    assert!(
        c[0] > 0 && c[1] == 0,
        "heap: flattened write reached, removal generic: {c:?}"
    );
    let c = check("overwrite", P_OW, false, 8, 2048, 8);
    assert!(
        c[0] == 4 && c[1] == 0,
        "overwrite: four flattened writes: {c:?}"
    );
    let c = check("list", P_LIST, false, 8, 2048, 8);
    assert!(
        c[0] > 0 && c[1] == 0,
        "list: the flattened write saw a list: {c:?}"
    );
}
