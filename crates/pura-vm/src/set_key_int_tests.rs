//! The typed `CollKey` paths of `Set.insert` / `Set.contains` with an `Int` key (`exec::set_key_int`,
//! `native::set_key_int`, `table::set_insert_int_flat`, `table::set_contains_int`) and their direct-mode lookup.
//!
//! Each program runs with the typed paths (the default) and with the seam `SET_KEY_INT_OFF` set (every set operation through the
//! generic member path, `member_apply` → `native::member`): identical result (with the error and its pc), output and
//! exact step total, and identical outcome at every swept object limit, heap-byte limit, step budget and key-work limit.
//! The same holds with `SET_KEY_INT_DIRECT_OFF` (the typed paths without the direct-mode lookup) and with every new key placed in
//! the overflow tree (`tree_only_guard`). Counters show which path ran: the direct lookup on a direct-mode set, the
//! general probe once the set has left direct mode (a key outside its index) or was never direct.

use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::collections::table::{
    SET_CONTAINS_INT, SET_CONTAINS_INT_DIRECT, SET_INSERT_FLAT, SET_INSERT_INT,
    SET_INSERT_INT_DIRECT, SET_KEY_INT_DIRECT_OFF, SET_KEY_INT_OFF,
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

/// Restores a seam when dropped.
struct Seam(&'static std::thread::LocalKey<std::cell::Cell<bool>>, bool);
impl Drop for Seam {
    fn drop(&mut self) {
        self.0.with(|c| c.set(self.1));
    }
}
fn seam(k: &'static std::thread::LocalKey<std::cell::Cell<bool>>) -> Seam {
    Seam(k, k.with(|c| c.replace(true)))
}

/// The path counters, in order: typed insert, typed insert with the direct lookup, typed contains, typed contains with
/// the direct lookup, flattened `Int`-key set insertion (the flattened path; the typed insert counts it too).
fn take() -> [u64; 5] {
    let t = |c: &'static std::thread::LocalKey<std::cell::Cell<u64>>| c.with(|c| c.replace(0));
    [
        t(&SET_INSERT_INT),
        t(&SET_INSERT_INT_DIRECT),
        t(&SET_CONTAINS_INT),
        t(&SET_CONTAINS_INT_DIRECT),
        t(&SET_INSERT_FLAT),
    ]
}

/// Dense keys (the set's index goes direct): new keys, repeated keys, contains hit and miss; then a negative key leaves
/// direct mode and the operations run again on the hash index; a string set (no typed path) alongside.
const DIRECT: &str = "fn main() {
    let st: Set<Int> = Set::of()
    let w: Set<String> = Set::of()
    var i = 0
    var s = 0
    while i < 70 {
        if st.insert(i % 50) { s = s + 1 }
        if st.contains(i % 64) { s = s + 2 } else { s = s - 1 }
        if i % 9 == 0 { if w.insert(\"k\") { s = s + 5 } }
        i = i + 1
    }
    print(s, st.len())
    if st.insert(0 - 5) { s = s + 1 }
    i = 0
    while i < 40 {
        if st.insert(i % 57) { s = s + 1 }
        if st.contains(i % 61) { s = s + 2 } else { s = s - 1 }
        if st.contains(0 - 5) { s = s + 3 }
        i = i + 1
    }
    print(s, st.len(), w.len())
}
";

/// Every operation followed by an output: the first repeated insert is the first operation that charges a second unit of
/// key work (under one unit it refuses before any output).
const TIGHT: &str = "fn main() {
    let st: Set<Int> = Set::of()
    var i = 0
    while i < 6 {
        if st.insert(i) { print(i) }
        i = i + 1
    }
    if st.insert(2) { print(1) } else { print(0) }
    if st.contains(9) { print(1) } else { print(0) }
    if st.contains(3) { print(1) } else { print(0) }
    print(st.len())
}
";

/// Contains first: the first contains (it finds its key) is the first operation that charges a second unit of key work.
const CON_FIRST: &str = "fn main() {
    let st: Set<Int> = Set::of()
    var i = 0
    while i < 12 {
        if st.insert(i) { }
        i = i + 1
    }
    var s = 0
    i = 0
    while i < 10 {
        if st.contains(i) { s = s + 1 }
        print(s)
        i = i + 1
    }
}
";

/// The typed paths admit, charge and fail exactly as the generic member path (the seam set): the same result (with the
/// pc), output and step total, and the same outcome at every swept limit; also without the direct lookup. With the seams
/// clear every typed and direct path ran; with `SET_KEY_INT_OFF` set no typed path did and the generic path's flattened insertion
/// did; with `SET_KEY_INT_DIRECT_OFF` set the typed paths ran without the direct lookup.
#[test]
fn typed_set_paths_match_the_member_path_at_every_limit() {
    let progs = [lower(DIRECT), lower(TIGHT), lower(CON_FIRST)];
    take();
    let a: Vec<String> = progs.iter().flat_map(fingerprint).collect();
    let on = take();
    for (i, what) in [
        "typed insert",
        "direct insert",
        "typed contains",
        "direct contains",
        "flattened insertion",
    ]
    .iter()
    .enumerate()
    {
        assert!(on[i] > 0, "{what} ran: {on:?}");
    }
    let b: Vec<String> = {
        let _g = seam(&SET_KEY_INT_OFF);
        let b = progs.iter().flat_map(fingerprint).collect();
        let off = take();
        assert_eq!(
            &off[..4],
            &[0; 4],
            "no typed path with the seam set: {off:?}"
        );
        assert!(
            off[4] > 0,
            "the member path's flattened insertion ran: {off:?}"
        );
        b
    };
    let c: Vec<String> = {
        let _g = seam(&SET_KEY_INT_DIRECT_OFF);
        let c = progs.iter().flat_map(fingerprint).collect();
        let nd = take();
        assert!(nd[0] > 0 && nd[2] > 0, "typed paths ran: {nd:?}");
        assert!(nd[1] == 0 && nd[3] == 0, "no direct lookup: {nd:?}");
        c
    };
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), c.len());
    for ((x, y), z) in a.iter().zip(&b).zip(&c) {
        assert_eq!(x, y);
        assert_eq!(x, z);
    }
    let kw1 = run(
        &progs[1],
        &Limits {
            max_key_work: 1,
            ..Limits::default()
        },
    );
    assert!(
        kw1.0.contains("KeyWorkLimitExceeded") && kw1.1 == "0\n1\n2\n3\n4\n5\n",
        "the first repeated insert's key work is the refusal: {kw1:?}"
    );
    let c1 = run(
        &progs[2],
        &Limits {
            max_key_work: 1,
            ..Limits::default()
        },
    );
    assert!(
        c1.0.contains("KeyWorkLimitExceeded") && c1.1.is_empty(),
        "the first contains (it finds its key) is the refusal: {c1:?}"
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

/// With every new key in the overflow tree (no direct mode, a non-empty tree): the typed paths search the tree exactly
/// as the member path does (same fingerprint), and take no direct lookup.
#[test]
fn typed_set_paths_match_on_the_overflow_tree() {
    let progs = [lower(DIRECT), lower(TIGHT)];
    let _t = crate::collections::table::tree_only_guard();
    take();
    let a: Vec<String> = progs.iter().flat_map(fingerprint).collect();
    let on = take();
    assert!(on[0] > 0 && on[2] > 0, "typed paths ran: {on:?}");
    assert!(
        on[1] == 0 && on[3] == 0,
        "no direct lookup on the tree: {on:?}"
    );
    let b: Vec<String> = {
        let _g = seam(&SET_KEY_INT_OFF);
        progs.iter().flat_map(fingerprint).collect()
    };
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter().zip(&b) {
        assert_eq!(x, y);
    }
}

/// The fallback: a set that leaves direct mode (a key outside its index) looks keys up through the general probe from
/// then on, and a set that is never direct (it holds a negative key throughout) never takes the direct lookup.
#[test]
fn the_direct_lookup_stops_once_the_set_is_not_direct() {
    let stays = "fn main() {\n    let st: Set<Int> = Set::of()\n    var i = 0\n    var s = 0\n    while i < 40 {\n        if st.insert(i) { s = s + 1 }\n        i = i + 1\n    }\n    i = 0\n    while i < 40 {\n        if st.contains(i + 1) { s = s + 1 }\n        if st.insert(i + 3) { s = s + 2 }\n        i = i + 1\n    }\n    print(s)\n}\n";
    let never = stays.replace(
        "let st: Set<Int> = Set::of()\n",
        "let st: Set<Int> = Set::of()\n    if st.insert(0 - 1000) { }\n",
    );
    take();
    let r = run(&lower(stays), &Limits::default());
    assert_eq!(r.1, "86\n");
    let c = take();
    assert_eq!((c[0], c[2]), (80, 40), "every operation typed: {c:?}");
    assert!(c[1] > 0 && c[3] == 40, "direct lookups: {c:?}");
    let r2 = run(&lower(&never), &Limits::default());
    assert_eq!(r2.1, "86\n");
    let c = take();
    assert_eq!((c[0], c[2]), (81, 40), "every operation typed: {c:?}");
    assert_eq!(
        (c[1], c[3]),
        (0, 0),
        "never direct: no direct lookup: {c:?}"
    );
    // Leaving direct mode: the contains before the negative key is direct, the ones after are not.
    let leaves = "fn main() {\n    let st: Set<Int> = Set::of()\n    var i = 0\n    var s = 0\n    while i < 20 {\n        if st.insert(i) { s = s + 1 }\n        i = i + 1\n    }\n    if st.contains(2) { s = s + 10 }\n    if st.insert(0 - 7) { s = s + 100 }\n    if st.contains(4) { s = s + 1000 }\n    if st.contains(0 - 7) { s = s + 10000 }\n    print(s)\n}\n";
    take();
    let r3 = run(&lower(leaves), &Limits::default());
    assert_eq!(r3.1, "11130\n");
    let c = take();
    assert_eq!(c[2], 3, "three typed contains: {c:?}");
    assert_eq!(
        c[3], 1,
        "only the contains before the negative key is direct: {c:?}"
    );
}

/// The extension tier lowers a set's `insert` / `contains` to their own slot and every other `CollKey`
/// operation (list push, set remove, map `containsKey`) to the `CollKey` slot, so those never execute the set dispatch;
/// the general tier (which selects at run time) ends identically and takes the typed paths too. Exact counts per slot.
#[test]
fn set_ops_have_their_own_slot_and_the_general_tier_agrees() {
    let src = "fn main() {\n    let st: Set<Int> = Set::of()\n    let xs: List<Int> = []\n    let m: Map<Int, Int> = [:]\n    m[3] = 4\n    var i = 0\n    var s = 0\n    while i < 10 {\n        xs.push(i)\n        if st.insert(i % 4) { s = s + 1 }\n        if st.contains(i % 6) { s = s + 10 }\n        if st.remove(i % 5) { s = s + 100 }\n        if m.contains_key(i) { s = s + 1000 }\n        i = i + 1\n    }\n    print(s, xs.len(), st.len())\n}\n";
    let m = lower(src);
    let slots = || crate::ext::SLOT_EXECUTED.with(|c| c.replace([0; 256]));
    let (set_slot, key_slot) = (
        crate::ext::SLOT_SET_KEY_FOR_TEST,
        crate::ext::SLOT_COLL_KEY_FOR_TEST,
    );
    slots();
    take();
    let ext = run(&m, &Limits::default());
    let s = slots();
    let c = take();
    assert_eq!(ext.0, "Ok(Unit)", "{ext:?}");
    assert_eq!(
        (s[usize::from(set_slot)], s[usize::from(key_slot)]),
        (20, 30),
        "10 inserts + 10 contains on the set slot; 10 pushes, 10 removes and 10 containsKey on the CollKey slot"
    );
    assert_eq!((c[0], c[2]), (10, 10), "typed insert / contains: {c:?}");
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        }
    }
    let gen = {
        let _r = Restore;
        crate::ext::GENERAL_ONLY.with(|g| g.set(true));
        run(&m, &Limits::default())
    };
    let s = slots();
    let c = take();
    assert_eq!(gen, ext, "the general tier ends identically");
    assert_eq!(
        s.iter().sum::<u64>(),
        0,
        "nothing lowered in the general tier"
    );
    assert_eq!(
        (c[0], c[2]),
        (10, 10),
        "general tier: typed insert / contains: {c:?}"
    );
}

/// Guard: a set `remove` (lowered to the `CollKey` slot) forged onto the set slot is an integrity error
/// before any effect — without the member guard the typed path would run it as a `contains` and print. The unforged run
/// is the control (prints 0).
#[test]
fn a_set_remove_forged_onto_the_set_slot_is_an_integrity_error() {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::ext::FORGED_SLOT.with(|f| f.set(None));
        }
    }
    let src = "fn main() {\n    let st: Set<Int> = Set::of()\n    if st.remove(3) { print(1) } else { print(0) }\n}\n";
    let m = lower(src);
    let control = run(&m, &Limits::default());
    assert_eq!(
        control,
        ("Ok(Unit)".to_string(), "0\n".to_string()),
        "control"
    );
    let forged = {
        let _reset = Reset;
        crate::ext::FORGED_SLOT.with(|f| f.set(Some(crate::ext::SLOT_SET_KEY_FOR_TEST)));
        run(&m, &Limits::default())
    };
    assert_eq!(forged.1, "", "nothing printed after the refused entry");
    assert!(forged.0.contains("HeapIntegrity"), "{forged:?}");
}

/// The extension tier (set and list operations in a stretch: the window's dispatch step charged against
/// the metered budget) and the general tier (nothing lowered) take exactly the same steps: the same outcome at every
/// budget around the least complete one, and the same least complete budget.
#[test]
fn extension_and_general_tiers_charge_the_same_steps() {
    let src = "fn main() {\n    let st: Set<Int> = Set::of()\n    let xs: List<Int> = []\n    var i = 0\n    var s = 0\n    while i < 12 {\n        xs.push(i)\n        if st.insert(i % 5) { s = s + 1 }\n        if st.contains(i % 7) { s = s + 10 }\n        i = i + 1\n    }\n    print(s, xs.len(), st.len())\n}\n";
    let m = lower(src);
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            crate::ext::GENERAL_ONLY.with(|g| g.set(false));
        }
    }
    let both = |limits: &Limits| {
        let ext = run(&m, limits);
        let gen = {
            let _r = Restore;
            crate::ext::GENERAL_ONLY.with(|g| g.set(true));
            run(&m, limits)
        };
        (ext, gen)
    };
    let (e, g) = both(&Limits::default());
    assert_eq!(e, g, "unlimited");
    assert_eq!(e.0, "Ok(Unit)");
    let n = steps(&m, &e);
    assert!(n > 40, "the program takes more than 40 steps: {n}");
    for b in n - 40..=n + 2 {
        let (e, g) = both(&finite(b));
        assert_eq!(e, g, "budget {b}");
    }
    let _r = Restore;
    crate::ext::GENERAL_ONLY.with(|g| g.set(true));
    assert_eq!(steps(&m, &g), n, "the general tier's least complete budget");
}
