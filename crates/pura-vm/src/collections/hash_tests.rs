//! The ordered compact hash index with the AVL overflow — adversarial collisions, determinism, the
//! comparison bound, maintenance (growth never moves a key out of the index; a shrink never does either), the
//! validator's own rejection of corrupted indexes, and exact byte accounting.

use super::keys::{avl_height_bound, KeyBudget, MAX_KEY_WORK};
use super::table::{self, Inserted, MapEntry, WINDOW};
use super::tests::reset;
use super::{CollError, Meter};
use crate::limits::Limits;
use crate::rheap::{Handle, Heap as RHeap, HeapLimits};
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

const HASH_MUL: u64 = 0x9E37_79B9_7F4A_7C15;

fn heap_with(max_bytes: u64) -> Heap {
    RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes,
    })
    .unwrap()
}
fn new_map(h: &mut Heap) -> Handle {
    let (mut st, l) = (0u64, Limits::default());
    table::new::<MapEntry>(h, 0, &mut Meter::start(&mut st, &l).unwrap()).unwrap()
}
fn kb() -> KeyBudget {
    KeyBudget::new(MAX_KEY_WORK)
}
fn ins(h: &mut Heap, m: &Handle, k: Value, v: i64) -> Result<Inserted, CollError> {
    let (mut st, l) = (0u64, Limits::default());
    let mut me = Meter::start(&mut st, &l).unwrap();
    match table::insert::<MapEntry>(h, m, k, Value::Int(v), &mut kb(), &mut me, None) {
        Ok((i, _)) => Ok(i),
        Err((e, k, v)) => {
            k.release(h);
            v.release(h);
            Err(e)
        }
    }
}
fn get(h: &mut Heap, m: &Handle, k: i64) -> Option<i64> {
    let (mut st, l) = (0u64, Limits::default());
    table::get(
        h,
        m,
        &Value::Int(k),
        &mut kb(),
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
    table::remove::<MapEntry>(
        h,
        m,
        &Value::Int(k),
        &mut kb(),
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

/// The multiplicative inverse of `HASH_MUL` modulo 2^64 (Newton iteration).
fn inv_mul() -> u64 {
    let mut x: u64 = HASH_MUL;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(HASH_MUL.wrapping_mul(x)));
    }
    assert_eq!(x.wrapping_mul(HASH_MUL), 1);
    x
}

/// `n` distinct `Int` keys whose hashes share their top 40 bits: the same home at every index size (exponent ≤ 31),
/// i.e. the worst case a fixed, unseeded hash allows (an adversary inverts the multiplier).
fn colliding(n: u64, top: u64) -> Vec<i64> {
    let inv = inv_mul();
    (0..n)
        .map(|j| ((top << 24) | (j * 7919 % (1 << 24))).wrapping_mul(inv) as i64)
        .collect()
}

/// The worst case: every key in one home. At most `WINDOW` keys are in the hash index, the rest in the overflow tree;
/// every lookup (present and absent) makes at most `h(live)` comparisons (the precharged bound) and every key is
/// found; the layout is a deterministic function of the operation sequence.
#[test]
fn colliding_keys_fall_back_to_the_tree_within_the_comparison_bound() {
    let keys = colliding(3_000, 0xAB_CDEF_0123);
    let run = || {
        let mut h = heap_with(u64::MAX);
        let m = new_map(&mut h);
        for (i, k) in keys.iter().enumerate() {
            assert!(matches!(
                ins(&mut h, &m, Value::Int(*k), i as i64),
                Ok(Inserted::New)
            ));
            if i % 211 == 0 {
                check(&h, &m);
            }
        }
        check(&h, &m);
        let t = body(&h, &m);
        assert!(
            t.hashed() <= WINDOW as u64,
            "one home holds at most a window of keys"
        );
        assert_eq!(t.hashed() + t.overflow_len(), keys.len() as u64);
        let bound = avl_height_bound(t.live());
        for (i, k) in keys.iter().enumerate() {
            reset();
            assert_eq!(get(&mut h, &m, *k), Some(i as i64));
            let c = reset();
            assert!(
                c.comparisons >= 1 && c.comparisons <= bound,
                "{} > {bound}",
                c.comparisons
            );
        }
        // Absent keys of the same home: a full window probe and a full tree search, still within the bound.
        for k in colliding(3_100, 0xAB_CDEF_0123).iter().skip(3_000) {
            reset();
            assert_eq!(get(&mut h, &m, *k), None);
            assert!(reset().comparisons <= bound);
        }
        assert_eq!(order(&h, &m), keys, "insertion order");
        let snap = (
            table::index_for_test::<MapEntry>(&h, &m),
            body(&h, &m).overflow_len(),
        );
        h.release(m);
        assert_eq!(h.bytes(), 0);
        snap
    };
    let (a, b) = (run(), run());
    assert_eq!(a, b, "deterministic: no seed, no address dependence");
    assert!(a.1 >= 3_000 - WINDOW as u64);
}

/// The same worst case through removals, reinsertions, compactions, growth and shrinks, against a reference model;
/// the comparison bound holds for every operation's search.
#[test]
fn colliding_churn_matches_the_model_and_the_bound() {
    let pool = colliding(600, 0x12_3456_789A);
    let mut h = heap_with(u64::MAX);
    let m = new_map(&mut h);
    let mut model: Vec<(i64, i64)> = Vec::new();
    let mut x = 12345u64;
    for step in 0..20_000i64 {
        x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let k = pool[((x >> 33) % pool.len() as u64) as usize];
        let live = body(&h, &m).live();
        let bound = avl_height_bound(live);
        reset();
        if (x >> 20).is_multiple_of(3) {
            let got = del(&mut h, &m, k);
            let pos = model.iter().position(|e| e.0 == k);
            assert_eq!(got, pos.is_some());
            if let Some(p) = pos {
                model.remove(p);
            }
        } else {
            let r = ins(&mut h, &m, Value::Int(k), step).unwrap();
            match model.iter_mut().find(|e| e.0 == k) {
                Some(e) => {
                    assert!(matches!(r, Inserted::Present(_)));
                    e.1 = step;
                }
                None => {
                    assert!(matches!(r, Inserted::New));
                    model.push((k, step));
                }
            }
        }
        assert!(reset().comparisons <= bound.max(1), "step {step}");
        if step % 101 == 0 {
            check(&h, &m);
            assert_eq!(order(&h, &m), model.iter().map(|e| e.0).collect::<Vec<_>>());
        }
    }
    check(&h, &m);
    for (k, v) in &model {
        assert_eq!(get(&mut h, &m, *k), Some(*v));
    }
    h.release(m);
    assert_eq!(h.bytes(), 0);
}

/// Benign keys (sequential, strided, pseudo-random) never reach the overflow tree, and a hash hit is one comparison.
/// Growth never moves a key out of the hash index: the indexed count only ever grows with insertions.
#[test]
fn benign_keys_stay_in_the_hash_index_through_growth() {
    for pattern in 0..4 {
        let mut h = heap_with(u64::MAX);
        let m = new_map(&mut h);
        let mut x = 99u64;
        let mut keys = Vec::new();
        for i in 0..50_000i64 {
            let k = match pattern {
                0 => i,
                1 => -i * 1_000_003,
                2 => i << 32,
                _ => {
                    x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
                    (x >> 1) as i64
                }
            };
            let before = body(&h, &m).hashed();
            if matches!(ins(&mut h, &m, Value::Int(k), i), Ok(Inserted::New)) {
                keys.push(k);
                assert!(body(&h, &m).hashed() >= before, "growth never evicts");
            }
        }
        check(&h, &m);
        assert_eq!(body(&h, &m).overflow_len(), 0, "pattern {pattern}");
        for k in keys.iter().step_by(97) {
            reset();
            assert!(get(&mut h, &m, *k).is_some());
            let c = reset();
            assert_eq!((c.comparisons, c.hash_hits), (1, 1));
        }
        h.release(m);
    }
}

/// Shrinks never move a key out of the hash index, even when the remaining keys cluster (the shrink keeps the
/// smallest index size at which they all fit), and the index charge follows the installed index exactly.
#[test]
fn shrink_keeps_clustered_keys_in_the_index() {
    let mut h = heap_with(u64::MAX);
    let m = new_map(&mut h);
    // 64 keys whose hashes share their top 10 bits and differ in the next 6: distinct homes at exponent 16, one home
    // (64 > WINDOW keys: no fit) at every exponent ≤ 10, a fit from exponent 11 on.
    let inv = inv_mul();
    let cluster: Vec<i64> = (0..64u64)
        .map(|j| ((0x2A5u64 << 54) | (j << 48) | 0x1234).wrapping_mul(inv) as i64)
        .collect();
    let bulk: Vec<i64> = (0..40_000i64).map(|i| i * 3 + 1).collect();
    for (i, k) in bulk.iter().chain(cluster.iter()).enumerate() {
        ins(&mut h, &m, Value::Int(*k), i as i64).unwrap();
    }
    check(&h, &m);
    let hashed_cluster = cluster.len() as u64 - body(&h, &m).overflow_len();
    let bits_full = body(&h, &m).index_bits();
    for k in &bulk {
        assert!(del(&mut h, &m, *k));
    }
    check(&h, &m);
    let t = body(&h, &m);
    assert_eq!(t.live(), cluster.len() as u64);
    assert_eq!(
        t.hashed(),
        hashed_cluster,
        "no key left the hash index at a shrink"
    );
    assert!(t.index_bits() < bits_full, "the index shrank");
    // Independent model: the smallest exponent ≥ idx_bits(cap) at which the remaining hashes, laid out in order at
    // `max(previous + 1, home)`, all stay within `WINDOW` of their home.
    let mut hs: Vec<u64> = cluster
        .iter()
        .map(|k| (*k as u64).wrapping_mul(HASH_MUL))
        .collect();
    hs.sort_unstable();
    let fits = |b: u32| {
        let w = WINDOW.min(1 << b) as u64;
        let mut next = 0u64;
        hs.iter().all(|h| {
            let home = h >> (64 - b);
            let q = next.max(home);
            next = q + 1;
            q < home + w
        })
    };
    let want = (u32::from(table::idx_bits(t.cap()))..32)
        .find(|&b| fits(b))
        .unwrap();
    assert_eq!(
        u32::from(t.index_bits()),
        want,
        "the smallest exponent at which the cluster fits"
    );
    assert!(
        want > u32::from(table::idx_bits(t.cap())),
        "the cluster forced a larger index than the capacity"
    );
    assert!(t.cap() < 1_000, "the slots shrank");
    assert!(t.charge() >= table::idx_bytes(t.index_bits()));
    for (i, k) in cluster.iter().enumerate() {
        assert_eq!(get(&mut h, &m, *k), Some((bulk.len() + i) as i64));
    }
    h.release(m);
    assert_eq!(h.bytes(), 0);
}

/// String keys never use the hash index: the table has no index and every key is in the tree (identical to the
/// AVL-only implementation).
#[test]
fn string_keys_use_the_tree_only() {
    let mut h = heap_with(u64::MAX);
    let m = new_map(&mut h);
    for i in 0..500 {
        let r = h.reserve(8).unwrap();
        let k = Value::Obj(h.alloc(r, HObj::Str(format!("k{i}").into())).unwrap());
        ins(&mut h, &m, k, i).unwrap();
    }
    check(&h, &m);
    let t = body(&h, &m);
    assert_eq!((t.index_bits(), t.hashed(), t.overflow_len()), (0, 0, 500));
    h.release(m);
    assert_eq!(h.bytes(), 0);
}

/// The validator rejects each kind of index corruption for its own reason (and accepts the intact table).
#[test]
fn validator_rejects_corrupted_indexes() {
    for (how, want) in [(0u8, "H3"), (1, "H2"), (2, "H4")] {
        let mut h = heap_with(u64::MAX);
        let m = new_map(&mut h);
        // Five keys of one (non-zero) home: adjacent positions, an empty position before the home.
        for k in colliding(5, 0xAB_CDEF_0123) {
            ins(&mut h, &m, Value::Int(k), 0).unwrap();
        }
        assert_eq!(body(&h, &m).hashed(), 5);
        body(&h, &m).check(&h).unwrap();
        table::corrupt_index_for_test::<MapEntry>(&mut h, &m, how);
        let err = body(&h, &m).check(&h).unwrap_err();
        assert!(err.starts_with(want), "corruption {how}: {err}");
        h.release(m);
    }
}

/// A hash index whose bytes cannot be admitted is skipped: the table works as the AVL-only implementation (every key
/// in the tree), with exactly the AVL-only storage, and the operation succeeds.
#[test]
fn index_admission_refusal_falls_back_to_the_tree() {
    // Room for the slots of the first growth (4 slots + header) but not for the index as well.
    let slot = table::slot_bytes::<MapEntry>();
    let probe = {
        let mut h = heap_with(u64::MAX);
        let m = new_map(&mut h);
        let base = h.bytes();
        ins(&mut h, &m, Value::Int(1), 0).unwrap();
        let grown = h.bytes() - base;
        h.release(m);
        (base, grown)
    };
    let mut h = heap_with(probe.0 + 4 * slot + 32);
    let m = new_map(&mut h);
    ins(&mut h, &m, Value::Int(1), 0).unwrap();
    check(&h, &m);
    let t = body(&h, &m);
    assert_eq!((t.index_bits(), t.overflow_len()), (0, 1));
    assert!(
        probe.1 > 4 * slot,
        "the indexed growth needed more than the slots"
    );
    assert_eq!(get(&mut h, &m, 1), Some(0));
    h.release(m);
}

/// The key whose hash is `home` in the top 7 bits and `low` below (an index of exponent 7).
fn key_at(home: u64, low: u64) -> i64 {
    ((home << 57) | low).wrapping_mul(inv_mul()) as i64
}

/// Both shifting placements are reached and keep the invariants: a key smaller than every key of its full prefix
/// shifts the window right; a key whose window is blocked on the right shifts displaced keys left into a hole left by
/// a removal. Asserted through the shift counters and the exact positions, on an index of fixed exponent 7.
#[test]
fn both_shifting_placements_are_reached_and_keep_the_invariants() {
    let mut h = heap_with(u64::MAX);
    let (mut st, l) = (0u64, Limits::default());
    let m = table::new::<MapEntry>(&mut h, 64, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    // Right: decreasing hashes of one home (10): each new key is smaller than all, at the home, the rest shift right.
    reset();
    for j in (1..=4u64).rev() {
        ins(&mut h, &m, Value::Int(key_at(10, j << 40)), 0).unwrap();
    }
    assert_eq!(body(&h, &m).index_bits(), 7);
    let c = reset();
    assert_eq!((c.shift_right, c.shift_left, c.hash_placed), (3, 0, 4));
    check(&h, &m);
    h.release(m);
    // A fresh map (removing the keys would shrink the index): exponent 7 again.
    let m = table::new::<MapEntry>(&mut h, 64, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    // Left: z at 10 (smallest), 31 keys of home 10 at 11..41 (the window's end), z removed (10 empty); a key between
    // the 16th and 17th cannot shift right (41 would leave its window) and shifts 11..26 left into 10.
    let z = key_at(10, 0);
    ins(&mut h, &m, Value::Int(z), 0).unwrap();
    let ks: Vec<i64> = (1..=31u64).map(|j| key_at(10, (2 * j) << 40)).collect();
    for k in &ks {
        ins(&mut h, &m, Value::Int(*k), 1).unwrap();
    }
    assert!(del(&mut h, &m, z));
    let pos = |h: &Heap, k: i64| {
        let hh = (k as u64).wrapping_mul(HASH_MUL);
        table::index_for_test::<MapEntry>(h, &m)
            .into_iter()
            .find(|(_, x, _)| *x == hh)
            .map(|(p, _, _)| p)
    };
    assert_eq!((pos(&h, ks[0]), pos(&h, ks[30])), (Some(11), Some(41)));
    reset();
    let mid = key_at(10, 33 << 40);
    ins(&mut h, &m, Value::Int(mid), 2).unwrap();
    let c = reset();
    assert_eq!((c.shift_right, c.shift_left, c.hash_placed), (0, 1, 1));
    assert_eq!(
        (pos(&h, ks[0]), pos(&h, mid), pos(&h, ks[16])),
        (Some(10), Some(26), Some(27))
    );
    check(&h, &m);
    // Now the window is full and nothing can move: the next key of home 10 goes to the overflow tree.
    ins(&mut h, &m, Value::Int(key_at(10, 35 << 40)), 3).unwrap();
    assert_eq!(body(&h, &m).overflow_len(), 1);
    check(&h, &m);
    assert_eq!(get(&mut h, &m, mid), Some(2));
    assert_eq!(get(&mut h, &m, key_at(10, 35 << 40)), Some(3));
    h.release(m);
    assert_eq!(h.bytes(), 0);
}

/// 8-byte index positions store only the high half of a key's hash: keys whose hashes share the high 32 bits are told
/// apart (and ordered) by the full hash recomputed from the stored key. 40 keys with one common high half and distinct
/// low halves, inserted in a scrambled order: every key is found with its own value, a key with the same high half
/// that was never inserted is absent, removals remove exactly the key named, and the index stays valid throughout.
#[test]
fn keys_sharing_the_high_hash_half_are_distinct() {
    let inv = inv_mul();
    let hi: u64 = 0x1234_5678 << 32;
    let key = |lo: u64| (hi | lo).wrapping_mul(inv) as i64;
    let mut h = heap_with(u64::MAX);
    let m = new_map(&mut h);
    let los: Vec<u64> = (0..40u64)
        .map(|j| (j * 7919 + 13) % 4001 * 1000 + 1)
        .collect();
    for (i, lo) in los.iter().enumerate() {
        assert!(matches!(
            ins(&mut h, &m, Value::Int(key(*lo)), i as i64),
            Ok(Inserted::New)
        ));
    }
    check(&h, &m);
    for (i, lo) in los.iter().enumerate() {
        assert_eq!(get(&mut h, &m, key(*lo)), Some(i as i64), "lo {lo}");
    }
    assert_eq!(
        get(&mut h, &m, key(2)),
        None,
        "same high half, never inserted"
    );
    for lo in los.iter().step_by(3) {
        assert!(del(&mut h, &m, key(*lo)));
        assert_eq!(get(&mut h, &m, key(*lo)), None);
    }
    check(&h, &m);
    for (i, lo) in los.iter().enumerate() {
        if i % 3 != 0 {
            assert_eq!(
                get(&mut h, &m, key(*lo)),
                Some(i as i64),
                "lo {lo} after removals"
            );
        }
    }
    h.release(m);
}

// ---- Adversarial battery (additions) --------------------------------------------------------------------------------

/// Keys that share BOTH the home and the high hash half (the 8-byte positions' worst case): the window fills, the rest
/// overflows into the tree; every key is found with its value, absent keys of the same high half are absent, every
/// lookup stays within the precharged comparison bound, and order and the index stay valid.
#[test]
fn keys_sharing_home_and_high_half_overflow_within_the_bound() {
    let inv = inv_mul();
    let hi: u64 = 0x0BAD_F00D << 32;
    let keys: Vec<i64> = (0..200u64)
        .map(|j| (hi | (j * 104_729 + 7)).wrapping_mul(inv) as i64)
        .collect();
    let mut h = heap_with(u64::MAX);
    let m = new_map(&mut h);
    for (i, k) in keys.iter().enumerate() {
        assert!(matches!(
            ins(&mut h, &m, Value::Int(*k), i as i64),
            Ok(Inserted::New)
        ));
    }
    check(&h, &m);
    let t = body(&h, &m);
    assert!(t.hashed() <= WINDOW as u64);
    assert_eq!(t.hashed() + t.overflow_len(), keys.len() as u64);
    let bound = avl_height_bound(t.live());
    for (i, k) in keys.iter().enumerate() {
        reset();
        assert_eq!(get(&mut h, &m, *k), Some(i as i64));
        assert!(reset().comparisons <= bound);
    }
    for j in 200..260u64 {
        let k = (hi | (j * 104_729 + 7)).wrapping_mul(inv) as i64;
        reset();
        assert_eq!(get(&mut h, &m, k), None);
        assert!(
            reset().comparisons <= bound,
            "a miss with overflow stays within the bound"
        );
    }
    assert_eq!(order(&h, &m), keys, "insertion order");
    h.release(m);
    assert_eq!(h.bytes(), 0);
}

/// A refused insertion has no partial effect: for every byte limit from just below to just above the growth of a
/// 64-key table (which also grows its index), the insertion either succeeds or fails with `ByteLimit`, and on failure
/// the table's keys, order, values, live count, index and the heap's bytes are exactly as before.
#[test]
fn a_refused_growth_leaves_the_table_unchanged() {
    let probe = {
        let mut h = heap_with(u64::MAX);
        let m = new_map(&mut h);
        for i in 0..64i64 {
            ins(&mut h, &m, Value::Int(i * 31), i).unwrap();
        }
        let before = h.bytes();
        ins(&mut h, &m, Value::Int(9_999), 64).unwrap();
        let after = h.bytes();
        h.release(m);
        (before, after)
    };
    assert!(probe.1 > probe.0, "the 65th key grows the table");
    let (mut refused, mut ok) = (0, 0);
    // Limits from the steady size of the 64-key table up to past its next growth. Building the 64 keys may need a
    // transient peak above `probe.0` (old and new buffers); a limit too small to BUILD them is skipped (that is not the
    // refusal under test), every other limit tests the 65th insertion.
    let mut built = 0;
    for limit in (probe.0..=probe.1 + 8).step_by(4) {
        let mut h = heap_with(limit);
        let m = new_map(&mut h);
        if (0..64i64).any(|i| ins(&mut h, &m, Value::Int(i * 31), i).is_err()) {
            h.release(m);
            continue;
        }
        built += 1;
        let snap = (
            order(&h, &m),
            body(&h, &m).live(),
            table::index_for_test::<MapEntry>(&h, &m),
            h.bytes(),
        );
        match ins(&mut h, &m, Value::Int(9_999), 64) {
            Ok(_) => {
                ok += 1;
                assert_eq!(get(&mut h, &m, 9_999), Some(64));
            }
            Err(e) => {
                refused += 1;
                assert_eq!(e, CollError::ByteLimit, "limit {limit}");
                let now = (
                    order(&h, &m),
                    body(&h, &m).live(),
                    table::index_for_test::<MapEntry>(&h, &m),
                    h.bytes(),
                );
                assert_eq!(now, snap, "limit {limit}: no partial effect");
                assert_eq!(get(&mut h, &m, 9_999), None);
            }
        }
        check(&h, &m);
        h.release(m);
    }
    assert!(
        built > 0 && refused > 0 && ok > 0,
        "both outcomes reached ({built} built, {refused} refused, {ok} ok)"
    );
}

/// Grow, shrink and regrow under colliding churn: after removing all but a few keys and inserting a fresh colliding
/// set, every live key is found, removed keys are absent, the index is valid and order is the live insertion order.
#[test]
fn colliding_grow_shrink_regrow_keeps_every_key() {
    let pool = colliding(900, 0x77_0000_1111);
    let mut h = heap_with(u64::MAX);
    let m = new_map(&mut h);
    for (i, k) in pool.iter().take(600).enumerate() {
        ins(&mut h, &m, Value::Int(*k), i as i64).unwrap();
    }
    for k in pool.iter().take(590) {
        assert!(del(&mut h, &m, *k));
    }
    check(&h, &m);
    for (i, k) in pool.iter().enumerate().skip(600) {
        ins(&mut h, &m, Value::Int(*k), i as i64).unwrap();
    }
    check(&h, &m);
    let want: Vec<i64> = pool[590..].to_vec();
    assert_eq!(order(&h, &m), want, "live insertion order");
    for (i, k) in pool.iter().enumerate() {
        let expect = (i >= 590).then_some(i as i64);
        assert_eq!(get(&mut h, &m, *k), expect, "key {i}");
    }
    h.release(m);
    assert_eq!(h.bytes(), 0);
}

// The flattened get on overflow-tree keys (declared here so that the crate root and `collections` are unchanged).
#[path = "flat_get_overflow_tests.rs"]
mod flat_get_overflow_tests;

// The flattened set insertion's search units at every size and step boundary (declared here so that the crate root
// and `collections` are unchanged).
#[path = "set_insert_int_charge_tests.rs"]
mod set_insert_int_charge_tests;
