//! The flattened `Int`-key get (`table::get_int_slot_flat`, the lookup of the compiled and fused map match)
//! records exactly the key work, meter units and meter steps of the generic `table::get`, and refuses identically, when
//! the key is found in (or missed in) the overflow tree. Keys that share one hash home keep at most `WINDOW` entries in
//! the hash index; the others live in the overflow tree, so their lookups take the bounded tree search, whose
//! comparisons are charged to the key budget after the search.
//!
//! In the bounded branch that charge cannot refuse (the branch is taken only when the budget has room for `h(live)`
//! units, and the search makes at most `h(live)` comparisons), so its only effect is the key work recorded; the sweep
//! below still covers every key-work limit from 0 to `h(live) + 2`, where the lookup moves between the per-level search
//! (room below `h(live)`) and the bounded search, and both forms must agree with the generic lookup at each limit. The
//! test seam `table::get_int_in` (the unflattened reference the direct-index differential tests compare against) is held to the
//! same equalities.

use crate::collections::keys::{avl_height_bound, KeyBudget, MAX_KEY_WORK};
use crate::collections::table::{self, Inserted, MapEntry};
use crate::collections::tests::reset;
use crate::collections::{CollError, Meter};
use crate::rheap::{Handle, Heap as RHeap, HeapLimits};
use crate::value::{HObj, Value};
use crate::{Limits, StepBudget, StepPolicy};

type Heap = RHeap<HObj>;

const HASH_MUL: u64 = 0x9E37_79B9_7F4A_7C15;

/// The multiplicative inverse of `HASH_MUL` modulo 2^64 (Newton iteration).
fn inv_mul() -> u64 {
    let mut x: u64 = HASH_MUL;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(HASH_MUL.wrapping_mul(x)));
    }
    assert_eq!(x.wrapping_mul(HASH_MUL), 1);
    x
}

/// `n` distinct keys whose hashes share their high bits (one home).
fn colliding(n: u64, top: u64) -> Vec<i64> {
    let inv = inv_mul();
    (0..n)
        .map(|j| ((top << 24) | (j * 7919 % (1 << 24))).wrapping_mul(inv) as i64)
        .collect()
}

fn map_of(keys: &[i64]) -> (Heap, Handle) {
    let mut h = RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes: u64::MAX,
    })
    .unwrap();
    let (mut st, l) = (0u64, Limits::default());
    let m = table::new::<MapEntry>(&mut h, 0, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    for (i, k) in keys.iter().enumerate() {
        let (mut st, l) = (0u64, Limits::default());
        let mut me = Meter::start(&mut st, &l).unwrap();
        let r = table::insert::<MapEntry>(
            &mut h,
            &m,
            Value::Int(*k),
            Value::Int(i as i64),
            &mut KeyBudget::new(MAX_KEY_WORK),
            &mut me,
            None,
        );
        assert!(matches!(r, Ok((Inserted::New, _))), "insert {k}");
    }
    (h, m)
}

fn metered() -> Limits {
    Limits {
        steps: StepPolicy::Finite(StepBudget::new(1 << 40).unwrap()),
        ..Limits::default()
    }
}

/// One lookup's observables: the result (value found, `None`, or the error), key work used, meter (units, charged),
/// and the step counter after it.
type Obs = (Result<Option<i64>, CollError>, u64, (u64, u64), u64);

fn as_int(v: &Value) -> i64 {
    match v {
        Value::Int(i) => *i,
        o => panic!("{o:?}"),
    }
}

/// The flattened lookup under key-work limit `max`; also the comparisons and hash hits it made (test counters).
fn flat(h: &Heap, m: &Handle, k: i64, max: u64) -> (Obs, u64, u64) {
    let l = metered();
    let mut st = 0u64;
    let mut kb = KeyBudget::new(max);
    let mut me = Meter::start(&mut st, &l).unwrap();
    let t = table::body::<MapEntry>(h, m).unwrap();
    reset();
    let r = table::get_int_slot_flat(t, h, k, &mut kb, &mut me)
        .and_then(|s| s.map(|s| table::entry_value(t, s).map(as_int)).transpose());
    let c = reset();
    let tally = me.tally();
    ((r, kb.used(), tally, st), c.comparisons, c.hash_hits)
}

/// The test seam `table::get_int_in` (the reference form the flattened get replaced; test builds route the fused get to
/// it when the flattened path is switched off) under key-work limit `max`.
fn seam(h: &Heap, m: &Handle, k: i64, max: u64) -> Obs {
    let l = metered();
    let mut st = 0u64;
    let mut kb = KeyBudget::new(max);
    let mut me = Meter::start(&mut st, &l).unwrap();
    let t = table::body::<MapEntry>(h, m).unwrap();
    let r = table::get_int_in(t, h, k, &mut kb, &mut me)
        .map(|o| o.map(|(_, v)| as_int(&v.expect("an inline Int value"))));
    let tally = me.tally();
    (r, kb.used(), tally, st)
}

/// The generic lookup (`table::get`) under key-work limit `max`.
fn generic(h: &mut Heap, m: &Handle, k: i64, max: u64) -> Obs {
    let l = metered();
    let mut st = 0u64;
    let mut kb = KeyBudget::new(max);
    let mut me = Meter::start(&mut st, &l).unwrap();
    let r = table::get(h, m, &Value::Int(k), &mut kb, &mut me).map(|o| o.map(|v| as_int(&v)));
    let tally = me.tally();
    (r, kb.used(), tally, st)
}

/// For keys found in the overflow tree and colliding keys absent from the map, the flattened get records
/// `1 + comparisons` units of key work (the key's pre-walk plus every tree comparison) — exactly the generic get's key
/// work, meter units, charged steps and step counter — and at every key-work limit from 0 to `h(live) + 2` both give the
/// same result or the same refusal (`KeyWork` below the work the lookup needs) with the same work recorded.
#[test]
fn flat_get_charges_the_overflow_tree_comparisons_like_the_generic_get() {
    let keys = colliding(300, 0xAB_CDEF_0123);
    let (mut h, m) = map_of(&keys);
    let t = table::body::<MapEntry>(&h, &m).unwrap();
    assert!(
        t.overflow_len() >= 200,
        "most keys are in the overflow tree ({})",
        t.overflow_len()
    );
    let bound = avl_height_bound(t.live());
    // Absent keys that collide with the stored ones (the index misses them; the tree search runs to a leaf).
    let absent: Vec<i64> = colliding(340, 0xAB_CDEF_0123)[300..].to_vec();
    let (mut tree_present, mut tree_absent, mut deep, mut refusals) = (0u32, 0u32, 0u32, 0u32);
    for (k, present) in keys
        .iter()
        .map(|k| (*k, true))
        .chain(absent.iter().map(|k| (*k, false)))
    {
        // Unlimited key work: the bounded branch.
        let (fo, compared, hits) = flat(&h, &m, k, MAX_KEY_WORK);
        let go = generic(&mut h, &m, k, MAX_KEY_WORK);
        assert_eq!(
            fo, go,
            "V3C-M1 key {k}: flattened vs generic (result, key work, meter, steps)"
        );
        assert_eq!(
            seam(&h, &m, k, MAX_KEY_WORK),
            go,
            "V3C-M1-SEAM key {k}: get_int_in vs generic (result, key work, meter, steps)"
        );
        assert_eq!(fo.0.as_ref().unwrap().is_some(), present, "key {k}");
        if hits == 0 {
            // Reached the overflow tree: the key work is the pre-walk plus every comparison of the tree search.
            assert!(compared >= 1 && compared <= bound, "key {k}: {compared}");
            assert_eq!(
                fo.1,
                1 + compared,
                "V3C-M1 key {k}: key work is 1 + the tree comparisons"
            );
            if present {
                tree_present += 1;
            } else {
                tree_absent += 1;
            }
            if compared >= 2 {
                deep += 1;
            }
            // Every key-work limit across the branch change (room `max - 1` below / at / above `h(live)`).
            for max in 0..=bound + 2 {
                let (fo, _, _) = flat(&h, &m, k, max);
                let go = generic(&mut h, &m, k, max);
                assert_eq!(fo, go, "V3C-M1 key {k}, key-work limit {max}");
                assert_eq!(
                    seam(&h, &m, k, max),
                    go,
                    "V3C-M1-SEAM key {k}, key-work limit {max}"
                );
                if matches!(fo.0, Err(CollError::KeyWork)) {
                    refusals += 1;
                }
                // The exact limit the lookup needs succeeds; one less refuses with `KeyWork`.
                if max == 1 + compared {
                    assert!(fo.0.is_ok(), "key {k}: limit {max} = the work needed");
                }
                if max + 1 == 1 + compared {
                    assert_eq!(
                        fo.0,
                        Err(CollError::KeyWork),
                        "key {k}: limit {max} = needed - 1"
                    );
                }
            }
        }
    }
    println!(
        "V3C-M1 h(live)={bound} tree hits={tree_present} tree misses={tree_absent} deep={deep} refusals={refusals}"
    );
    // Non-vacuity: the bounded tree search ran for present and absent keys, with more than one comparison, and the
    // limit sweep produced refusals.
    assert!(tree_present >= 100 && tree_absent >= 20 && deep >= 100 && refusals > 0);
    h.release(m);
}
