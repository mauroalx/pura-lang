//! The direct-mapped `Int`-key index mode (same buffer as the hash index): the entry rule at its boundary
//! (inside, edge, edge ± 1, outside, negative), the fallback (an out-of-range key turns the index back into the hash
//! mode in place; a layout that would not fit restores the direct layout and the key goes to the overflow tree), and
//! growth and shrink of a direct table. Every state is checked with `Table::check` (which includes the direct-mode
//! invariants D0–D5) and exact accounting; every expectation comes from an independent model of the rule.

use super::keys::{KeyBudget, MAX_KEY_WORK};
use super::table::{
    self, idx_bits, idx_positions, MapEntry, DIRECT_INDEX_OFF, DIRECT_PLACED, FORCE_DIRECT_NOFIT,
    TO_DIRECT_INDEX, TO_HASH_INDEX, TO_HASH_INDEX_TRIED,
};
use super::Meter;
use crate::limits::Limits;
use crate::rheap::{Handle, Heap as RHeap, HeapLimits};
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

fn heap() -> Heap {
    RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes: u64::MAX,
    })
    .unwrap()
}
fn new_map(h: &mut Heap) -> Handle {
    let (mut st, l) = (0u64, Limits::default());
    table::new::<MapEntry>(h, 0, &mut Meter::start(&mut st, &l).unwrap()).unwrap()
}
fn ins(h: &mut Heap, m: &Handle, k: i64, v: i64) {
    let (mut st, l) = (0u64, Limits::default());
    let mut me = Meter::start(&mut st, &l).unwrap();
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    if table::insert::<MapEntry>(h, m, Value::Int(k), Value::Int(v), &mut kb, &mut me, None)
        .is_err()
    {
        panic!("insert {k}");
    }
}
fn get(h: &mut Heap, m: &Handle, k: i64) -> Option<i64> {
    let (mut st, l) = (0u64, Limits::default());
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    table::get(
        h,
        m,
        &Value::Int(k),
        &mut kb,
        &mut Meter::start(&mut st, &l).unwrap(),
    )
    .unwrap()
    .map(|v| match v {
        Value::Int(i) => i,
        o => panic!("{o:?}"),
    })
}
fn del(h: &mut Heap, m: &Handle, k: i64) -> bool {
    let (mut st, l) = (0u64, Limits::default());
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    table::remove::<MapEntry>(
        h,
        m,
        &Value::Int(k),
        &mut kb,
        &mut Meter::start(&mut st, &l).unwrap(),
        None,
    )
    .unwrap()
    .0
    .is_some()
}
fn body<'h>(h: &'h Heap, m: &Handle) -> &'h table::Table<MapEntry> {
    table::body::<MapEntry>(h, m).unwrap()
}
fn check(h: &Heap, m: &Handle) {
    body(h, m).check(h).unwrap();
    assert!(h.accounting_holds(), "exact charges");
}
/// The keys in insertion order (live slots in ascending order).
fn order(h: &Heap, m: &Handle) -> Vec<i64> {
    let t = body(h, m);
    let mut out = Vec::new();
    let mut p = 0;
    while let Some(q) = t.next_live(p) {
        match t.entry(q).unwrap().key {
            Value::Int(i) => out.push(i),
            ref o => panic!("{o:?}"),
        }
        p = q + 1;
    }
    out
}
fn counts() -> [u64; 4] {
    [
        TO_DIRECT_INDEX.with(|c| c.replace(0)),
        DIRECT_PLACED.with(|c| c.replace(0)),
        TO_HASH_INDEX_TRIED.with(|c| c.replace(0)),
        TO_HASH_INDEX.with(|c| c.replace(0)),
    ]
}

/// Inserts `keys` in order into a new map and returns it; every key is checked present with its value, the order is
/// the insertion order and the table is valid.
fn build(h: &mut Heap, keys: &[i64]) -> Handle {
    let m = new_map(h);
    for (i, k) in keys.iter().enumerate() {
        ins(h, &m, *k, i as i64);
    }
    check(h, &m);
    for (i, k) in keys.iter().enumerate() {
        assert_eq!(get(h, &m, *k), Some(i as i64), "key {k}");
    }
    assert_eq!(order(h, &m), keys, "insertion order");
    m
}

/// The rule at its boundary. Capacities from an empty map are 4, 8, 16, 32, 64 (growth doubles); the growth from 32 to
/// 64 slots (at the 33rd key) re-lays the index at exponent `idx_bits(64) = 7`, i.e. `P = 2^7 + 32 − 1 = 159`
/// positions. 31 keys `0..31`, then the key `top`, then the 33rd key `40`: after that growth the table is direct iff the
/// tree is empty and every live key is in `[0, 159)`, i.e. iff `0 ≤ top ≤ 158`.
#[test]
fn entry_rule_at_its_boundary() {
    // This test pins the direct-index entry rule (the index exponent of the former growth rule); the larger direct
    // index at a growth, which has its own tests (`collections::direct_compaction_tests::larger_direct_index_*`,
    // `map_set_int_tests::larger_direct_index_*`), is off.
    struct LargerIndexOff(bool);
    impl Drop for LargerIndexOff {
        fn drop(&mut self) {
            crate::collections::table::LARGER_INDEX_OFF.with(|c| c.set(self.0));
        }
    }
    let _larger =
        LargerIndexOff(crate::collections::table::LARGER_INDEX_OFF.with(|c| c.replace(true)));
    let p = idx_positions(idx_bits(64)) as i64;
    assert_eq!(p, 159, "the independent model of the index size");
    for (top, want_direct) in [
        (p - 2, true),  // inside (edge − 1)
        (p - 1, true),  // edge: the last position
        (p, false),     // edge + 1: outside
        (p + 1, false), // outside
        (1_000_000_000, false),
        (-1, false), // negative: outside
    ] {
        let mut h = heap();
        counts();
        let mut keys: Vec<i64> = (0..31).collect();
        keys.push(top);
        let m = build(&mut h, &keys);
        assert_eq!(body(&h, &m).cap(), 32);
        // Below the boundary growth: keys 0..31 made the table direct at the growth to 32 (P = 95); `top` outside 95
        // turned it back into the hash mode in place.
        let before = counts();
        assert_eq!(
            before[0], 1,
            "top {top}: direct from the growth to 8 slots on"
        );
        assert_eq!(
            before[3],
            u64::from(!(0..95).contains(&top)),
            "top {top}: back to the hash mode iff top is outside [0, 95)"
        );
        assert_eq!(body(&h, &m).direct(), (0..95).contains(&top));
        keys.push(40);
        ins(&mut h, &m, 40, 32);
        check(&h, &m);
        let t = body(&h, &m);
        assert_eq!((t.cap(), t.index_bits()), (64, 7), "top {top}");
        assert_eq!(t.direct(), want_direct, "top {top}");
        assert_eq!(counts()[0], u64::from(want_direct), "top {top}");
        assert_eq!(
            t.hashed(),
            33,
            "top {top}: every key in the index, none in the tree"
        );
        for (i, k) in keys.iter().enumerate() {
            assert_eq!(get(&mut h, &m, *k), Some(i as i64), "top {top} key {k}");
        }
        assert_eq!(get(&mut h, &m, 158 - i64::from(top == 158)), None);
        assert_eq!(get(&mut h, &m, -5), None);
        assert_eq!(order(&h, &m), keys);
        h.release(m);
    }
}

/// With the seam set no table ever enters direct mode (the control of every equivalence test).
#[test]
fn seam_keeps_the_hash_mode() {
    let prev = DIRECT_INDEX_OFF.with(|c| c.replace(true));
    let mut h = heap();
    counts();
    let keys: Vec<i64> = (0..200).collect();
    let m = build(&mut h, &keys);
    assert!(!body(&h, &m).direct());
    assert_eq!(counts(), [0, 0, 0, 0]);
    h.release(m);
    DIRECT_INDEX_OFF.with(|c| c.set(prev));
}

/// Fallback: an out-of-range key turns a direct index back into the hash mode in place (same buffer, same bytes),
/// then takes the hash placement; with the restore seam (the hash layout treated as not fitting) the direct layout is
/// restored exactly, the key goes to the overflow tree, and later out-of-range keys go there too without another
/// attempt (bounded work) until the next re-layout. Lookups, order and accounting hold in both.
#[test]
fn fallback_to_the_hash_mode_and_the_restore() {
    for force_nofit in [false, true] {
        let prev = FORCE_DIRECT_NOFIT.with(|c| c.replace(force_nofit));
        let mut h = heap();
        let mut keys: Vec<i64> = (0..100).rev().collect();
        let m = build(&mut h, &keys);
        let t = body(&h, &m);
        assert!(t.direct());
        let (bits, charge) = (t.index_bits(), t.charge());
        let before: Vec<(usize, u64, u32)> = table::index_for_test::<MapEntry>(&h, &m);
        counts();
        // Out of range (cap 128 → exponent 8 → 287 positions): 5_000, then i64::MIN, then a negative key.
        for (j, k) in [5_000i64, i64::MIN, -3].into_iter().enumerate() {
            ins(&mut h, &m, k, 1000 + j as i64);
            keys.push(k);
            check(&h, &m);
        }
        let c = counts();
        let t = body(&h, &m);
        assert_eq!(t.index_bits(), bits, "no re-layout");
        assert_eq!(t.charge(), charge, "the same buffers: the same charge");
        if force_nofit {
            assert_eq!(
                c,
                [0, 0, 1, 0],
                "one conversion tried (not committed), none retried until a re-layout"
            );
            assert!(t.direct(), "the direct layout is restored");
            assert_eq!(t.overflow_len(), 3, "the out-of-range keys are in the tree");
            let after: Vec<(usize, u64, u32)> = table::index_for_test::<MapEntry>(&h, &m);
            assert_eq!(after, before, "restored exactly");
        } else {
            assert_eq!(c, [0, 0, 1, 1], "one conversion, then hash placements");
            assert!(!t.direct());
            assert_eq!((t.hashed(), t.overflow_len()), (103, 0));
        }
        for (i, k) in keys.iter().enumerate() {
            let want = if i < 100 {
                i as i64
            } else {
                1000 + (i - 100) as i64
            };
            assert_eq!(get(&mut h, &m, *k), Some(want), "key {k}");
        }
        assert_eq!(get(&mut h, &m, 100), None);
        assert_eq!(order(&h, &m), keys);
        // Removals of both kinds of key keep the table valid.
        assert!(del(&mut h, &m, 5_000) && del(&mut h, &m, 7) && !del(&mut h, &m, 7));
        check(&h, &m);
        h.release(m);
        FORCE_DIRECT_NOFIT.with(|c| c.set(prev));
    }
}

/// Growth keeps a direct table direct (the range doubles). A shrink to capacity `c` keeps it direct when its range at
/// `idx_bits(c)` still holds the last occupied position; otherwise the index first returns to the hash mode in place
/// (so a direct table never keeps a larger index than the hash mode would), then shrinks as a hash index. Removals in
/// descending key order make that position the largest live key at every shrink, so the model is exact: (A) with the
/// far keys 590..600 kept, the first shrink (to 512 slots: `P(10) = 1055 > 599`) stays direct, the next one cannot
/// (`P(idx_bits(256)) = 543 ≤ 599`) and converts, and the table ends in the hash mode at `idx_bits(cap)`; (B) with every
/// far key removed, direct at `idx_bits(cap)`.
#[test]
fn growth_and_shrink_of_a_direct_table() {
    let model = |cap: u64, last: u64, cur: u8| -> u8 {
        (idx_bits(cap).max(1)..cur)
            .find(|&b| last < idx_positions(b))
            .unwrap_or(cur)
    };
    for keep_far in [true, false] {
        let mut h = heap();
        counts();
        let keys: Vec<i64> = (0..600).collect();
        let m = build(&mut h, &keys);
        let t = body(&h, &m);
        assert!(t.direct());
        assert_eq!((t.cap(), t.index_bits()), (1024, 11));
        let c = counts();
        assert_eq!(
            c[0], 1,
            "entered once (at the growth to 8 slots), then direct → direct at every growth"
        );
        assert_eq!(c[1], 600 - 4, "every key after that growth placed directly");
        let top = if keep_far { 589 } else { 599 };
        for k in (10..=top).rev() {
            assert!(del(&mut h, &m, k));
        }
        check(&h, &m);
        let t = body(&h, &m);
        assert!(t.cap() < 256, "the table shrank at least twice");
        let c = counts();
        assert_eq!(t.direct(), !keep_far, "keep_far {keep_far}");
        assert_eq!(
            c[3],
            u64::from(keep_far),
            "one conversion at the first shrink that cannot stay direct"
        );
        assert_eq!(
            t.index_bits(),
            idx_bits(t.cap()),
            "keep_far {keep_far} cap {}",
            t.cap()
        );
        assert_eq!(
            model(512, 599, 11),
            10,
            "the first shrink's exponent (independent model)"
        );
        assert!(
            idx_positions(idx_bits(256)) <= 599,
            "the second shrink cannot stay direct"
        );
        let mut live: Vec<i64> = (0..10).collect();
        if keep_far {
            live.extend(590..600);
        }
        for k in &live {
            assert_eq!(get(&mut h, &m, *k), Some(*k));
        }
        assert_eq!(get(&mut h, &m, 300), None);
        assert_eq!(order(&h, &m), live);
        // Growth again from the shrunk table: direct throughout, order kept.
        for k in 10..300 {
            ins(&mut h, &m, k, k);
            live.push(k);
        }
        check(&h, &m);
        // (A) re-enters direct mode at the first growth whose range holds 599 (the tree is empty).
        assert!(body(&h, &m).direct());
        assert_eq!(order(&h, &m), live);
        h.release(m);
    }
}

/// Sets share the table: a dense `Set<Int>` is direct too, and a clone copies the mode and the index verbatim.
#[test]
fn set_and_clone() {
    let mut h = heap();
    let (mut st, l) = (0u64, Limits::default());
    let s = table::new::<Value>(&mut h, 0, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    for k in 0..300i64 {
        let mut me = Meter::start(&mut st, &l).unwrap();
        let mut kb = KeyBudget::new(MAX_KEY_WORK);
        assert!(table::insert::<Value>(
            &mut h,
            &s,
            Value::Int(k * 2),
            Value::Unit,
            &mut kb,
            &mut me,
            None
        )
        .is_ok());
    }
    let t = table::body::<Value>(&h, &s).unwrap();
    t.check(&h).unwrap();
    assert!(t.direct());
    let mut me = Meter::start(&mut st, &l).unwrap();
    let c = table::clone::<Value>(&mut h, &s, &mut me).unwrap();
    let tc = table::body::<Value>(&h, &c).unwrap();
    tc.check(&h).unwrap();
    assert!(tc.direct());
    assert_eq!(
        table::index_for_test::<Value>(&h, &c),
        table::index_for_test::<Value>(&h, &s)
    );
    assert!(h.accounting_holds());
    h.release(c);
    h.release(s);
}

/// The entry rule requires an empty overflow tree: a table whose small `Int` keys sit in the tree (forced there with the
/// tree-only seam) stays in the hash mode at every later growth, although every key is in range; its tree keys are
/// still found, and keys placed after the seam is cleared go to the hash index.
#[test]
fn no_direct_mode_with_a_non_empty_tree() {
    let mut h = heap();
    counts();
    let m = new_map(&mut h);
    {
        let _t = super::tests::TreeOnly::new();
        for k in 0..20i64 {
            ins(&mut h, &m, k, k);
        }
    }
    check(&h, &m);
    assert_eq!(body(&h, &m).overflow_len(), 20);
    for k in 20..300i64 {
        ins(&mut h, &m, k, k);
    }
    check(&h, &m);
    let t = body(&h, &m);
    assert!(!t.direct(), "a non-empty tree keeps the hash mode");
    assert_eq!(counts()[0], 0, "never entered");
    assert_eq!((t.overflow_len(), t.hashed()), (20, 280));
    for k in 0..300i64 {
        assert_eq!(get(&mut h, &m, k), Some(k));
    }
    assert_eq!(order(&h, &m), (0..300).collect::<Vec<_>>());
    h.release(m);
}
