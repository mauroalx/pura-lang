//! Tests of the collection core: reference-model properties, AVL invariants, order, generations, key work,
//! charging, atomicity under every refusal, ownership and release points, destruction, sizes.

use std::cell::RefCell;

use super::table::Plan;

/// Test-only path counters (no production overhead).
#[derive(Default, Debug)]
pub(crate) struct Counters {
    pub(crate) comparisons: u64,
    pub(crate) rotations: u64,
    pub(crate) compactions: u64,
    pub(crate) rebuilds: u64,
    /// GIP: rebuilds that grew the entry buffer in place.
    pub(crate) in_place_rebuilds: u64,
    pub(crate) replays: u64,
    pub(crate) shrink_refused: u64,
    pub(crate) pub_shrink_ok: u64,
    pub(crate) run_jumps: u64,
    /// Key nodes visited by pre-walks.
    pub(crate) prewalk_nodes: u64,
    /// `Set::from` refusals at the publication check.
    pub(crate) publication_check_refused: u64,
    pub(crate) plans: Vec<Plan>,
    /// Lookups answered by the hash index.
    pub(crate) hash_hits: u64,
    /// New keys placed in the hash index / in the overflow tree.
    pub(crate) hash_placed: u64,
    pub(crate) overflow_placed: u64,
    /// Placements in the hash index that shifted positions right / left.
    pub(crate) shift_right: u64,
    pub(crate) shift_left: u64,
    /// Allocation stages to refuse (0/1: growth entries/nodes; 2/3: shrink entries/nodes; 4/5: growth/shrink index).
    pub(crate) refuse: Vec<u8>,
}

thread_local! {
    static C: RefCell<Counters> = RefCell::new(Counters::default());
}

pub(crate) fn count(f: impl FnOnce(&mut Counters)) {
    C.with(|c| f(&mut c.borrow_mut()));
}

thread_local! {
    static NO_HASH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Test seam: while set, no key enters the hash index, so `Int` keys are linked in the overflow tree — the
/// tree search tests below exercise the same overflow code a colliding or unplaceable key reaches.
pub(crate) fn no_hash() -> bool {
    NO_HASH.with(|c| c.get())
}

/// Forces every new key of this thread into the overflow tree until dropped.
pub(crate) struct TreeOnly(bool);

impl TreeOnly {
    pub(crate) fn new() -> TreeOnly {
        TreeOnly(NO_HASH.with(|c| c.replace(true)))
    }
}

impl Drop for TreeOnly {
    fn drop(&mut self) {
        NO_HASH.with(|c| c.set(self.0));
    }
}

pub(crate) fn refuse_stage(stage: u8) -> bool {
    C.with(|c| {
        let mut c = c.borrow_mut();
        if let Some(i) = c.refuse.iter().position(|s| *s == stage) {
            c.refuse.remove(i);
            true
        } else {
            false
        }
    })
}

pub(crate) fn reset() -> Counters {
    C.with(|c| std::mem::take(&mut *c.borrow_mut()))
}

use super::keys::{avl_height_bound, KeyBudget, MAX_KEY_WORK};
use super::table::{self, Inserted, MapEntry};
use super::{list, CollError, Meter};
use crate::limits::Limits;
use crate::rheap::{Handle, Heap as RHeap, HeapLimits, WeakProbe};
use crate::value::{HObj, Value};
use std::collections::BTreeMap;

type Heap = RHeap<HObj>;

fn heap_with(max_bytes: u64) -> Heap {
    RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes,
    })
    .unwrap()
}
fn heap() -> Heap {
    heap_with(u64::MAX)
}
fn ordinary() -> Limits {
    Limits::default()
}
fn metered(n: u64) -> Limits {
    Limits {
        steps: crate::StepPolicy::finite(n).unwrap(),
        ..Limits::default()
    }
}
fn s(h: &mut Heap, x: &str) -> Value {
    let r = h.reserve(x.len() as u64).unwrap();
    Value::Obj(h.alloc(r, HObj::Str(x.into())).unwrap())
}
fn comp(h: &mut Heap, ty: u32, fields: Vec<Value>) -> Value {
    let r = h.reserve(fields.len() as u64 * 16).unwrap();
    Value::Obj(
        h.alloc(
            r,
            HObj::Comp {
                type_idx: ty,
                variant: 0,
                fields,
            },
        )
        .unwrap(),
    )
}
fn new_map(h: &mut Heap, n: u64) -> Handle {
    let (mut st, l) = (0u64, ordinary());
    table::new::<MapEntry>(h, n, &mut Meter::start(&mut st, &l).unwrap()).unwrap()
}
fn new_set(h: &mut Heap, n: u64) -> Handle {
    let (mut st, l) = (0u64, ordinary());
    table::new::<Value>(h, n, &mut Meter::start(&mut st, &l).unwrap()).unwrap()
}
fn new_list(h: &mut Heap, n: u64) -> Handle {
    let (mut st, l) = (0u64, ordinary());
    list::new(h, n, &mut Meter::start(&mut st, &l).unwrap()).unwrap()
}
fn kb() -> KeyBudget {
    KeyBudget::new(MAX_KEY_WORK)
}
fn minsert(h: &mut Heap, m: &Handle, k: Value, v: Value) -> Result<Inserted, CollError> {
    let (mut st, l) = (0u64, ordinary());
    let mut me = Meter::start(&mut st, &l).unwrap();
    match table::insert::<MapEntry>(h, m, k, v, &mut kb(), &mut me, None) {
        Ok((i, _)) => Ok(i),
        Err((e, k, v)) => {
            k.release(h);
            v.release(h);
            Err(e)
        }
    }
}
fn mget(h: &mut Heap, m: &Handle, k: &Value) -> Option<Value> {
    let (mut st, l) = (0u64, ordinary());
    table::get(h, m, k, &mut kb(), &mut Meter::start(&mut st, &l).unwrap()).unwrap()
}
fn mremove(h: &mut Heap, m: &Handle, k: &Value) -> Option<Value> {
    let (mut st, l) = (0u64, ordinary());
    table::remove::<MapEntry>(
        h,
        m,
        k,
        &mut kb(),
        &mut Meter::start(&mut st, &l).unwrap(),
        None,
    )
    .unwrap()
    .0
}
fn int(v: &Value) -> i64 {
    match v {
        Value::Int(i) => *i,
        o => panic!("not an int: {o:?}"),
    }
}
fn keys_in_order(h: &Heap, m: &Handle) -> Vec<(i64, i64)> {
    let t = table::body::<MapEntry>(h, m).unwrap();
    let mut out = Vec::new();
    let mut p = 0;
    while let Some(q) = t.next_live(p) {
        let e = t.entry(q).unwrap();
        let v = match e.value {
            Value::Int(i) => i,
            _ => -1, // a heap value: its position is what matters here
        };
        out.push((int(&e.key), v));
        p = q + 1;
    }
    out
}
fn check(h: &Heap, m: &Handle) {
    let t = table::body::<MapEntry>(h, m).unwrap();
    t.check(h).unwrap();
    assert!(
        t.cap() <= 16u64.max(4 * t.live() + 4) || t.cap() == t.len(),
        "I8: cap {} live {}",
        t.cap(),
        t.live()
    );
    assert!(t.holes() <= t.live() + super::table::K0, "I7");
    assert!(h.accounting_holds(), "exact charges");
}

/// Deterministic pseudo-random generator (test oracle seeds).
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

// ---- reference model -------------------------------------------------------------------------------------------

/// Random insert/replace/remove sequences against an insertion-ordered reference model (a Rust `Vec` of pairs plus a
/// `BTreeMap` index, used only as the oracle).
#[test]
fn map_matches_an_insertion_ordered_reference_model() {
    for (seed, keyspace, ops) in [
        (1u64, 16u64, 2_000usize),
        (2, 300, 6_000),
        (3, 5_000, 20_000),
    ] {
        let mut h = heap();
        let m = new_map(&mut h, 0);
        let mut model: Vec<(i64, i64)> = Vec::new();
        let mut rng = Lcg(seed);
        for step in 0..ops {
            let k = (rng.next() % keyspace) as i64;
            let gen0 = table::body::<MapEntry>(&h, &m).unwrap().generation();
            if rng.next().is_multiple_of(3) {
                let got = mremove(&mut h, &m, &Value::Int(k));
                let pos = model.iter().position(|(mk, _)| *mk == k);
                assert_eq!(
                    got.as_ref().map(int),
                    pos.map(|p| model[p].1),
                    "step {step}"
                );
                let gen1 = table::body::<MapEntry>(&h, &m).unwrap().generation();
                assert_eq!(gen1, gen0 + u64::from(pos.is_some()), "remove generation");
                if let Some(p) = pos {
                    model.remove(p);
                }
            } else {
                let v = step as i64;
                let r = minsert(&mut h, &m, Value::Int(k), Value::Int(v)).unwrap();
                let gen1 = table::body::<MapEntry>(&h, &m).unwrap().generation();
                match model.iter_mut().find(|(mk, _)| *mk == k) {
                    Some(e) => {
                        let Inserted::Present(Some(old)) = r else {
                            panic!("present expected")
                        };
                        assert_eq!(int(&old), e.1);
                        e.1 = v;
                        assert_eq!(gen1, gen0, "replacement is not structural");
                    }
                    None => {
                        assert!(matches!(r, Inserted::New));
                        model.push((k, v));
                        assert_eq!(gen1, gen0 + 1, "new key advances the generation once");
                    }
                }
            }
            if step % 97 == 0 {
                check(&h, &m);
                assert_eq!(keys_in_order(&h, &m), model, "insertion order, step {step}");
            }
        }
        check(&h, &m);
        assert_eq!(keys_in_order(&h, &m), model);
        for (k, v) in &model {
            assert_eq!(mget(&mut h, &m, &Value::Int(*k)).map(|x| int(&x)), Some(*v));
        }
        assert_eq!(mget(&mut h, &m, &Value::Int(-1)), None);
        h.release(m);
        assert_eq!(h.live(), 0);
        assert_eq!(h.bytes(), 0, "every stored charge released");
    }
}

#[test]
fn sorted_reverse_and_random_keys_keep_the_avl_height_and_comparison_bounds() {
    for order in 0..3 {
        let mut h = heap();
        let m = new_map(&mut h, 0);
        let n = 20_000i64;
        let mut rng = Lcg(7);
        let keys: Vec<i64> = (0..n)
            .map(|i| match order {
                0 => i,
                1 => n - i,
                _ => (rng.next() % 1_000_000) as i64,
            })
            .collect();
        for k in &keys {
            let _ = minsert(&mut h, &m, Value::Int(*k), Value::Int(0)).unwrap();
        }
        check(&h, &m);
        let live = table::body::<MapEntry>(&h, &m).unwrap().live();
        let bound = avl_height_bound(live);
        for k in keys.iter().take(500) {
            reset();
            assert!(mget(&mut h, &m, &Value::Int(*k)).is_some());
            let c = reset();
            assert!(
                c.comparisons <= bound,
                "comparisons {} > h(n) {bound}",
                c.comparisons
            );
        }
        reset();
        assert!(mget(&mut h, &m, &Value::Int(-5)).is_none());
        assert!(reset().comparisons <= bound);
        h.release(m);
    }
}

#[test]
fn avl_height_bound_is_exact_at_small_sizes() {
    // Minimum nodes for height h: 0,1,2,4,7,12,20 → h(n) is the largest h with that minimum ≤ n.
    for (n, h) in [
        (0u64, 0u64),
        (1, 1),
        (2, 2),
        (3, 2),
        (4, 3),
        (6, 3),
        (7, 4),
        (11, 4),
        (12, 5),
        (20, 6),
    ] {
        assert_eq!(avl_height_bound(n), h, "n {n}");
    }
    assert_eq!(avl_height_bound(u64::from(u32::MAX) - 1), 45);
}

// ---- tombstones, compaction, iteration -------------------------------------------------------------------------

#[test]
fn removal_runs_are_skipped_in_one_step_and_compaction_keeps_order() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    for k in 0..64 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(k * 10)).unwrap();
    }
    // Remove a middle run 10..40.
    for k in 10..40 {
        mremove(&mut h, &m, &Value::Int(k));
        check(&h, &m);
    }
    let t = table::body::<MapEntry>(&h, &m).unwrap();
    reset();
    assert_eq!(t.next_live(10), Some(40), "one jump over the whole run");
    assert_eq!(reset().run_jumps, 1, "a 30-slot run costs one jump");
    assert!(t.holes() <= t.live() + super::table::K0);
    // Repeated partial iteration over the run costs one jump each time (bounded per step).
    for _ in 0..1000 {
        assert_eq!(t.next_live(10), Some(40));
    }
    let model: Vec<(i64, i64)> = (0..10).chain(40..64).map(|k| (k, k * 10)).collect();
    assert_eq!(keys_in_order(&h, &m), model);
    // Reinsertion appends.
    minsert(&mut h, &m, Value::Int(15), Value::Int(1)).unwrap();
    assert_eq!(keys_in_order(&h, &m).last(), Some(&(15, 1)));
    // Trailing removal truncates (no trailing hole).
    mremove(&mut h, &m, &Value::Int(15));
    check(&h, &m);
    h.release(m);
}

#[test]
fn compaction_runs_when_holes_exceed_live_plus_k0_and_capacity_returns_toward_live() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    for k in 0..1000 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(k)).unwrap();
    }
    reset();
    for k in (0..1000).filter(|k| k % 10 != 0) {
        mremove(&mut h, &m, &Value::Int(k));
    }
    let c = reset();
    assert!(c.compactions > 0 || c.rebuilds > 0);
    check(&h, &m);
    let t = table::body::<MapEntry>(&h, &m).unwrap();
    assert_eq!(t.live(), 100);
    assert!(t.cap() <= 4 * 100 + 4, "I8/T2: cap {}", t.cap());
    let model: Vec<(i64, i64)> = (0..1000).filter(|k| k % 10 == 0).map(|k| (k, k)).collect();
    assert_eq!(keys_in_order(&h, &m), model);
    h.release(m);
}

#[test]
fn a_structural_change_invalidates_an_iteration_and_a_replacement_does_not() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    for k in 0..4 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(0)).unwrap();
    }
    let g = table::body::<MapEntry>(&h, &m).unwrap().generation();
    minsert(&mut h, &m, Value::Int(2), Value::Int(9)).unwrap();
    assert_eq!(
        table::iter_next::<MapEntry>(&h, &m, 1, g),
        Ok(Some(1)),
        "replacement keeps it valid"
    );
    mremove(&mut h, &m, &Value::Int(99));
    assert_eq!(
        table::iter_next::<MapEntry>(&h, &m, 1, g),
        Ok(Some(1)),
        "absent removal keeps it valid"
    );
    mremove(&mut h, &m, &Value::Int(1));
    assert_eq!(
        table::iter_next::<MapEntry>(&h, &m, 1, g),
        Err(CollError::Modified)
    );
    h.release(m);
}

// ---- plan-first insertion: maintenance and path replay ---------------------------------------------------------

#[test]
fn a_full_table_with_enough_holes_compacts_in_place_and_replays_the_path() {
    let mut h = heap();
    let m = new_map(&mut h, 16);
    for k in 0..16 {
        minsert(&mut h, &m, Value::Int(k * 2), Value::Int(k)).unwrap();
    }
    for k in 0..4 {
        mremove(&mut h, &m, &Value::Int(k * 2));
    }
    let t = table::body::<MapEntry>(&h, &m).unwrap();
    assert_eq!((t.len(), t.cap(), t.holes()), (16, 16, 4));
    let bytes = h.bytes();
    reset();
    minsert(&mut h, &m, Value::Int(13), Value::Int(99)).unwrap();
    let c = reset();
    assert_eq!(c.plans, vec![Plan::Compact]);
    assert_eq!((c.compactions, c.replays, c.rebuilds), (1, 1, 0));
    assert!(c.comparisons <= avl_height_bound(12), "one search only");
    assert_eq!(h.bytes(), bytes, "in place: no storage change");
    check(&h, &m);
    let mut want: Vec<(i64, i64)> = (4..16).map(|k| (k * 2, k)).collect();
    want.push((13, 99));
    assert_eq!(keys_in_order(&h, &m), want);
    h.release(m);
}

#[test]
fn growth_and_compaction_replay_the_path_without_comparing_keys() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    let mut grow_replays = 0;
    let mut compact_replays = 0;
    for k in 0..2_000i64 {
        if k % 7 == 3 {
            mremove(&mut h, &m, &Value::Int(k - 1));
        }
        reset();
        minsert(&mut h, &m, Value::Int(k * 31 % 2_003), Value::Int(k)).unwrap();
        let c = reset();
        let bound = avl_height_bound(table::body::<MapEntry>(&h, &m).unwrap().live());
        assert!(
            c.comparisons <= bound,
            "one search only: {} > {bound}",
            c.comparisons
        );
        if c.replays > 0 {
            if c.rebuilds > 0 {
                grow_replays += 1;
            } else {
                compact_replays += 1;
            }
        }
        if k % 50 == 0 {
            check(&h, &m);
        }
    }
    assert!(grow_replays > 0, "the growth path was exercised");
    let _ = compact_replays; // the compaction plan is exercised by a dedicated test
    check(&h, &m);
    h.release(m);
}

// ---- refusals: atomicity ---------------------------------------------------------------------------------------

/// Snapshot of everything a refused operation must leave unchanged.
/// bytes, cap, live objects, generation, holes, contents in order, admissible headroom.
type Snapshot = (u64, u64, u32, u64, u64, Vec<(i64, i64)>, u64);

fn snapshot(h: &Heap, m: &Handle) -> Snapshot {
    let t = table::body::<MapEntry>(h, m).unwrap();
    (
        h.bytes(),
        t.cap(),
        h.live(),
        t.generation(),
        t.holes(),
        keys_in_order(h, m),
        h.headroom(),
    )
}

#[test]
fn a_refused_allocation_at_either_growth_buffer_changes_nothing() {
    for stage in [0u8, 1] {
        let mut h = heap();
        let m = new_map(&mut h, 0);
        for k in 0..16 {
            minsert(&mut h, &m, Value::Int(k), Value::Int(k)).unwrap();
        }
        let before = snapshot(&h, &m);
        let val = s(&mut h, "fresh");
        let (rc_probe, kref) = match &val {
            Value::Obj(x) => (h.downgrade(x).unwrap(), x.clone_for_test()),
            _ => unreachable!(),
        };
        reset();
        count(|c| c.refuse.push(stage));
        let (mut st, l) = (0u64, ordinary());
        let mut me = Meter::start(&mut st, &l).unwrap();
        let r =
            table::insert::<MapEntry>(&mut h, &m, Value::Int(100), val, &mut kb(), &mut me, None);
        let Err((e, k, v)) = r else {
            panic!("stage {stage} must refuse")
        };
        assert_eq!(e, CollError::Storage);
        let after_live = h.live();
        k.release(&mut h);
        v.release(&mut h);
        assert_eq!(
            h.probe(&rc_probe),
            WeakProbe::Dead,
            "the handed-back value was the caller's only reference"
        );
        assert_eq!(
            after_live,
            before.2 + 1,
            "nothing was allocated or retained"
        );
        assert_eq!(
            snapshot(&h, &m),
            before,
            "stage {stage}: everything unchanged"
        );
        assert!(!h.fault());
        std::mem::forget(kref);
        // The next insertion succeeds.
        assert!(matches!(
            minsert(&mut h, &m, Value::Int(99), Value::Int(0)),
            Ok(Inserted::New)
        ));
        check(&h, &m);
        h.release(m);
        assert_eq!(h.bytes(), 0);
    }
}

#[test]
fn byte_limit_refusals_at_growth_and_construction_change_nothing() {
    let _multi_heap = crate::rheap::NoCoverageCheck::new(); // several heaps on this thread
                                                            // Fill a map to its capacity, then cap the heap exactly below the growth's coexisting admission.
    let mut h = heap_with(1 << 20);
    let m = new_map(&mut h, 4);
    for k in 0..4 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(k)).unwrap();
    }
    let slot = table::slot_bytes::<MapEntry>();
    let need = h.bytes() + 8 * slot; // first candidate: 2 × 4 = 8 slots beside the old 4
    let mut h2 = heap_with(need);
    let m2 = new_map(&mut h2, 4);
    for k in 0..4 {
        minsert(&mut h2, &m2, Value::Int(k), Value::Int(k)).unwrap();
    }
    assert_eq!(h2.bytes(), h.bytes());
    assert!(
        matches!(
            minsert(&mut h2, &m2, Value::Int(9), Value::Int(9)),
            Ok(Inserted::New)
        ),
        "exact fit"
    );
    let mut h3 = heap_with(need - 1);
    let m3 = new_map(&mut h3, 4);
    for k in 0..4 {
        minsert(&mut h3, &m3, Value::Int(k), Value::Int(k)).unwrap();
    }
    let before = snapshot(&h3, &m3);
    // ×1.5 = 6 and the minimum step 8 coincide at 4, so one byte short refuses.
    assert_eq!(
        minsert(&mut h3, &m3, Value::Int(9), Value::Int(9)).err(),
        Some(CollError::ByteLimit)
    );
    assert_eq!(snapshot(&h3, &m3), before);
    for (hh, mm) in [(&mut h, m), (&mut h2, m2), (&mut h3, m3)] {
        hh.release(mm);
    }
    // Construction refused by bytes: no object.
    let mut h4 = heap_with(100);
    let (mut st, l) = (0u64, ordinary());
    assert_eq!(
        table::new::<MapEntry>(&mut h4, 100, &mut Meter::start(&mut st, &l).unwrap()).err(),
        Some(CollError::ByteLimit)
    );
    assert_eq!((h4.live(), h4.bytes()), (0, 0));
}

#[test]
fn step_budget_is_charged_before_the_work_and_refusal_changes_nothing() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    for k in 0..100 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(k)).unwrap();
    }
    let before = snapshot(&h, &m);
    // Find the exact budget for one insertion of a new key, then one less.
    let mut need = None;
    for budget in 1..200u64 {
        let l = metered(budget);
        let mut st = 0u64;
        let Ok(mut me) = Meter::start(&mut st, &l) else {
            continue;
        };
        let probe = table::insert::<MapEntry>(
            &mut h,
            &m,
            Value::Int(1000),
            Value::Int(0),
            &mut kb(),
            &mut me,
            None,
        );
        match probe {
            Ok(_) => {
                need = Some(budget);
                mremove(&mut h, &m, &Value::Int(1000));
                break;
            }
            Err((e, k, v)) => {
                assert_eq!(e, CollError::StepBudget);
                k.release(&mut h);
                v.release(&mut h);
            }
        }
    }
    let need = need.expect("some budget suffices");
    assert!(need > 1);
    let l = metered(need - 1);
    let mut st = 0u64;
    let mut me = Meter::start(&mut st, &l).unwrap();
    let Err((e, k, v)) = table::insert::<MapEntry>(
        &mut h,
        &m,
        Value::Int(1000),
        Value::Int(0),
        &mut kb(),
        &mut me,
        None,
    ) else {
        panic!("one step short must refuse")
    };
    assert_eq!(e, CollError::StepBudget);
    k.release(&mut h);
    v.release(&mut h);
    let after = snapshot(&h, &m);
    assert_eq!(
        (after.0, after.1, after.2, after.4, &after.5),
        (before.0, before.1, before.2, before.4, &before.5)
    );
    h.release(m);
}

// ---- key work ------------------------------------------------------------------------------------------------

/// A DAG key: `levels` records each holding the previous one twice — `levels + 1` objects, `2^(levels+1) − 1` nodes.
fn dag_key(h: &mut Heap, levels: u32) -> Value {
    let mut v = Value::Int(1);
    for _ in 0..levels {
        let a = v.dup(h).unwrap();
        v = comp(h, 7, vec![v, a]);
    }
    v
}

#[test]
fn key_work_is_cumulative_bounded_and_refused_before_any_change_in_both_modes() {
    for limits in [ordinary(), metered(u64::MAX >> 2)] {
        let mut h = heap();
        let m = new_map(&mut h, 0);
        let k = dag_key(&mut h, 10); // H(k) = 2047 nodes
        let k2 = k.dup(&mut h).unwrap();
        // Exactly the pre-walk: 2047 units suffice for the pre-walk of an empty map; 2046 do not.
        for (max, ok) in [(2047u64, true), (2046, false)] {
            let kk = k.dup(&mut h).unwrap();
            let mut st = 0u64;
            let mut me = Meter::start(&mut st, &limits).unwrap();
            let r = table::insert::<MapEntry>(
                &mut h,
                &m,
                kk,
                Value::Int(0),
                &mut KeyBudget::new(max),
                &mut me,
                None,
            );
            match (r, ok) {
                (Ok(_), true) => {}
                (Err((e, k, v)), false) => {
                    assert_eq!(e, CollError::KeyWork);
                    assert_eq!(
                        table::body::<MapEntry>(&h, &m).unwrap().live(),
                        1,
                        "nothing more inserted"
                    );
                    k.release(&mut h);
                    v.release(&mut h);
                }
                (r, _) => panic!("max {max}: unexpected {:?}", r.map(|_| ()).map_err(|e| e.0)),
            }
        }
        // Lookup of the same key: pre-walk 2047 + one full comparison (2047 pairs) = 4094 cumulative.
        let mut st = 0u64;
        let r = table::get(
            &mut h,
            &m,
            &k2,
            &mut KeyBudget::new(4094),
            &mut Meter::start(&mut st, &limits).unwrap(),
        );
        assert!(matches!(r, Ok(Some(_))));
        let r = table::get(
            &mut h,
            &m,
            &k2,
            &mut KeyBudget::new(4093),
            &mut Meter::start(&mut st, &limits).unwrap(),
        );
        assert_eq!(r.err(), Some(CollError::KeyWork));
        k.release(&mut h);
        k2.release(&mut h);
        h.release(m);
        assert_eq!(h.live(), 0);
    }
}

#[test]
fn long_string_keys_charge_their_bytes() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    let big = "z".repeat(10_000);
    let k = s(&mut h, &big);
    let k2 = s(&mut h, &big);
    minsert(&mut h, &m, k, Value::Int(1)).unwrap();
    let (mut st, l) = (0u64, ordinary());
    // Pre-walk 1 + 10,000; comparison 1 + 10,000.
    let r = table::get(
        &mut h,
        &m,
        &k2,
        &mut KeyBudget::new(20_002),
        &mut Meter::start(&mut st, &l).unwrap(),
    );
    assert!(matches!(r, Ok(Some(_))));
    let r = table::get(
        &mut h,
        &m,
        &k2,
        &mut KeyBudget::new(20_001),
        &mut Meter::start(&mut st, &l).unwrap(),
    );
    assert_eq!(r.err(), Some(CollError::KeyWork));
    k2.release(&mut h);
    h.release(m);
}

// ---- ownership and release points ------------------------------------------------------------------------------

fn wk(h: &Heap, v: &Value) -> crate::rheap::WeakRef {
    match v {
        Value::Obj(x) => h.downgrade(x).unwrap(),
        _ => panic!("not an object"),
    }
}

#[test]
fn removed_values_are_transferred_not_destroyed() {
    let mut h = heap();
    // Map.remove returns the value.
    let m = new_map(&mut h, 0);
    let val = s(&mut h, "payload");
    let w = wk(&h, &val);
    minsert(&mut h, &m, Value::Int(1), val).unwrap();
    let out = mremove(&mut h, &m, &Value::Int(1)).unwrap();
    assert_eq!(
        h.probe(&w),
        WeakProbe::Live,
        "the returned value retains it"
    );
    out.release(&mut h);
    assert_eq!(
        h.probe(&w),
        WeakProbe::Dead,
        "dead with its last strong reference"
    );
    // List.remove returns the element.
    let l = new_list(&mut h, 0);
    let e = s(&mut h, "elem");
    let we = wk(&h, &e);
    let (mut st, lim) = (0u64, ordinary());
    list::push(&mut h, &l, e, &mut Meter::start(&mut st, &lim).unwrap()).unwrap();
    let got = list::remove(&mut h, &l, 0, &mut Meter::start(&mut st, &lim).unwrap()).unwrap();
    assert_eq!(h.probe(&we), WeakProbe::Live);
    got.release(&mut h);
    assert_eq!(h.probe(&we), WeakProbe::Dead);
    // Map.insert returns the previous value (ownership transferred).
    let a = s(&mut h, "a");
    let wa = wk(&h, &a);
    minsert(&mut h, &m, Value::Int(2), a).unwrap();
    let Ok(Inserted::Present(Some(prev))) = minsert(&mut h, &m, Value::Int(2), Value::Int(0))
    else {
        panic!()
    };
    assert_eq!(
        h.probe(&wa),
        WeakProbe::Live,
        "the previous value is the caller's"
    );
    prev.release(&mut h);
    assert_eq!(h.probe(&wa), WeakProbe::Dead);
    h.release(m);
    h.release(l);
    assert_eq!(h.live(), 0);
}

#[test]
fn index_writes_release_the_previous_value() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    let a = s(&mut h, "a");
    let wa = wk(&h, &a);
    minsert(&mut h, &m, Value::Int(1), a).unwrap();
    let (mut st, l) = (0u64, ordinary());
    table::set(
        &mut h,
        &m,
        Value::Int(1),
        Value::Int(5),
        &mut kb(),
        &mut Meter::start(&mut st, &l).unwrap(),
    )
    .map_err(|e| e.0)
    .unwrap();
    assert_eq!(h.probe(&wa), WeakProbe::Dead, "map index write released it");
    let li = new_list(&mut h, 0);
    let b = s(&mut h, "b");
    let wb = wk(&h, &b);
    list::push(&mut h, &li, b, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    list::set(&mut h, &li, 0, Value::Int(1))
        .map_err(|e| e.0)
        .unwrap();
    assert_eq!(
        h.probe(&wb),
        WeakProbe::Dead,
        "list index write released it"
    );
    h.release(m);
    h.release(li);
}

#[test]
fn clear_releases_entries_only_after_the_collection_is_consistent() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    let mut ws = Vec::new();
    for k in 0..50 {
        let v = s(&mut h, "v");
        ws.push(wk(&h, &v));
        minsert(&mut h, &m, Value::Int(k), v).unwrap();
    }
    let g = table::body::<MapEntry>(&h, &m).unwrap().generation();
    let (mut st, l) = (0u64, ordinary());
    table::clear::<MapEntry>(&mut h, &m, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    assert!(ws.iter().all(|w| h.probe(w) == WeakProbe::Dead));
    let t = table::body::<MapEntry>(&h, &m).unwrap();
    assert_eq!((t.live(), t.len(), t.cap()), (0, 0, 0), "capacity released");
    assert_eq!(t.generation(), g + 1, "one structural change");
    assert!(h.accounting_holds());
    // Clearing an empty map is not structural.
    table::clear::<MapEntry>(&mut h, &m, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    assert_eq!(table::body::<MapEntry>(&h, &m).unwrap().generation(), g + 1);
    // List clear.
    let li = new_list(&mut h, 0);
    let e = s(&mut h, "e");
    let we = wk(&h, &e);
    list::push(&mut h, &li, e, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    let lg = list::generation(&h, &li).unwrap();
    list::clear(&mut h, &li, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    assert_eq!(h.probe(&we), WeakProbe::Dead);
    assert_eq!(list::generation(&h, &li).unwrap(), lg + 1);
    list::clear(&mut h, &li, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    assert_eq!(
        list::generation(&h, &li).unwrap(),
        lg + 1,
        "clearing an empty list is not structural"
    );
    assert!(h.accounting_holds());
    h.release(m);
    h.release(li);
    assert_eq!(h.bytes(), 0);
}

// ---- clone --------------------------------------------------------------------------------------------------

#[test]
fn clone_copies_slots_verbatim_with_fresh_identity_and_shares_values() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    let shared = s(&mut h, "shared");
    let w = wk(&h, &shared);
    minsert(&mut h, &m, Value::Int(1), shared).unwrap();
    for k in 2..20 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(k)).unwrap();
    }
    for k in [3, 4, 5, 10] {
        mremove(&mut h, &m, &Value::Int(k));
    }
    let src = table::body::<MapEntry>(&h, &m).unwrap();
    let (len, holes, order) = (src.len(), src.holes(), keys_in_order(&h, &m));
    reset();
    let (mut st, l) = (0u64, ordinary());
    let c = table::clone::<MapEntry>(&mut h, &m, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    let ctr = reset();
    assert_eq!(
        (ctr.comparisons, ctr.compactions, ctr.rebuilds),
        (0, 0, 0),
        "no search, no compaction"
    );
    let ct = table::body::<MapEntry>(&h, &c).unwrap();
    assert_eq!(
        (ct.len(), ct.holes(), ct.cap(), ct.generation()),
        (len, holes, len, 0)
    );
    assert_eq!(keys_in_order(&h, &c), order);
    ct.check(&h).unwrap();
    h.release(m);
    assert_eq!(h.probe(&w), WeakProbe::Live, "the clone shares the value");
    h.release(c);
    assert_eq!(h.probe(&w), WeakProbe::Dead);
}

#[test]
fn a_clone_refused_by_count_overflow_undoes_every_increment() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    let mut held = Vec::new();
    for k in 0..6 {
        let v = s(&mut h, "x");
        if let Value::Obj(x) = &v {
            held.push(x.clone_for_test());
        }
        minsert(&mut h, &m, Value::Int(k), v).unwrap();
    }
    h.force_rc_for_test(&held[4], u32::MAX);
    let before: Vec<u32> = held.iter().map(|x| h.rc(x).unwrap()).collect();
    let (bytes, live) = (h.bytes(), h.live());
    let (mut st, l) = (0u64, ordinary());
    let r = table::clone::<MapEntry>(&mut h, &m, &mut Meter::start(&mut st, &l).unwrap());
    assert_eq!(r.err(), Some(CollError::CountOverflow));
    assert_eq!(
        held.iter().map(|x| h.rc(x).unwrap()).collect::<Vec<_>>(),
        before,
        "every increment undone"
    );
    assert_eq!((h.bytes(), h.live()), (bytes, live), "no object, no charge");
    h.force_rc_for_test(&held[4], 1);
    for x in held {
        std::mem::forget(x);
    }
    h.release(m);
    assert_eq!(h.live(), 0);
}

#[test]
fn list_clone_is_shallow_and_atomic() {
    let mut h = heap();
    let li = new_list(&mut h, 0);
    let (mut st, l) = (0u64, ordinary());
    let v = s(&mut h, "v");
    let w = wk(&h, &v);
    list::push(&mut h, &li, v, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    list::push(
        &mut h,
        &li,
        Value::Int(2),
        &mut Meter::start(&mut st, &l).unwrap(),
    )
    .unwrap();
    let c = list::clone(&mut h, &li, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    assert_eq!(list::len(&h, &c).unwrap(), 2);
    assert_eq!(list::generation(&h, &c).unwrap(), 0);
    h.release(li);
    assert_eq!(h.probe(&w), WeakProbe::Live);
    h.release(c);
    assert_eq!(h.probe(&w), WeakProbe::Dead);
}

// ---- sets --------------------------------------------------------------------------------------------------

#[test]
fn set_from_deduplicates_in_order_and_admits_its_publication_shrink() {
    let mut h = heap();
    let li = new_list(&mut h, 0);
    let (mut st, l) = (0u64, ordinary());
    for x in [3i64, 1, 3, 2, 1, 3] {
        list::push(
            &mut h,
            &li,
            Value::Int(x),
            &mut Meter::start(&mut st, &l).unwrap(),
        )
        .unwrap();
    }
    let set = table::set_from_list(
        &mut h,
        &li,
        MAX_KEY_WORK,
        &mut Meter::start(&mut st, &l).unwrap(),
    )
    .unwrap();
    let t = table::body::<Value>(&h, &set).unwrap();
    let mut order = Vec::new();
    let mut p = 0;
    while let Some(q) = t.next_live(p) {
        order.push(int(t.entry(q).unwrap()));
        p = q + 1;
    }
    assert_eq!(order, vec![3, 1, 2], "first occurrence kept, list order");
    t.check(&h).unwrap();
    assert!(h.accounting_holds());
    h.release(set);
    // 64 duplicates of one key: the publication shrink must admit its new storage beside the 64-slot storage.
    let li2 = new_list(&mut h, 0);
    for _ in 0..64 {
        list::push(
            &mut h,
            &li2,
            Value::Int(7),
            &mut Meter::start(&mut st, &l).unwrap(),
        )
        .unwrap();
    }
    reset();
    let set2 = table::set_from_list(
        &mut h,
        &li2,
        MAX_KEY_WORK,
        &mut Meter::start(&mut st, &l).unwrap(),
    )
    .unwrap();
    assert_eq!(reset().pub_shrink_ok, 1);
    assert_eq!(table::body::<Value>(&h, &set2).unwrap().cap(), 4);
    assert!(h.accounting_holds());
    h.release(set2);
    h.release(li);
    h.release(li2);
    assert_eq!(h.bytes(), 0);
}

#[test]
fn set_from_publication_shrink_refused_by_bytes_keeps_the_larger_storage() {
    let slot = table::slot_bytes::<Value>();
    let mut probe = heap();
    let pl = new_list(&mut probe, 64);
    let list_bytes = probe.bytes();
    probe.release(pl);
    let header = std::mem::size_of::<table::Table<Value>>() as u64;
    // Room for the set (64 slots + header) but not for the 4-slot shrink buffer beside it.
    let max = list_bytes + header + 64 * slot + 4 * slot - 1;
    let mut h = heap_with(max);
    let li = new_list(&mut h, 64);
    let (mut st, l) = (0u64, ordinary());
    for _ in 0..64 {
        list::push(
            &mut h,
            &li,
            Value::Int(7),
            &mut Meter::start(&mut st, &l).unwrap(),
        )
        .unwrap();
    }
    reset();
    let set = table::set_from_list(
        &mut h,
        &li,
        MAX_KEY_WORK,
        &mut Meter::start(&mut st, &l).unwrap(),
    )
    .unwrap();
    let c = reset();
    assert_eq!(
        (c.pub_shrink_ok, c.shrink_refused),
        (0, 1),
        "refused before allocating"
    );
    assert_eq!(
        table::body::<Value>(&h, &set).unwrap().cap(),
        64,
        "documented exception: refused shrink"
    );
    assert!(h.accounting_holds());
    h.release(set);
    h.release(li);
}

// ---- destruction ------------------------------------------------------------------------------------------

#[test]
fn deep_and_wide_collections_are_destroyed_iteratively_with_exact_charges() {
    let mut h = heap();
    // Deep: a list holding a list holding … 100,000 levels.
    let mut inner = new_list(&mut h, 0);
    let (mut st, l) = (0u64, ordinary());
    for _ in 0..100_000 {
        let outer = new_list(&mut h, 1);
        list::push(
            &mut h,
            &outer,
            Value::Obj(inner),
            &mut Meter::start(&mut st, &l).unwrap(),
        )
        .unwrap();
        inner = outer;
    }
    assert!(h.accounting_holds());
    h.release(inner);
    assert_eq!((h.live(), h.bytes()), (0, 0));
    // Wide: a map of 200,000 string values.
    let m = new_map(&mut h, 0);
    for k in 0..200_000 {
        let v = s(&mut h, "w");
        minsert(&mut h, &m, Value::Int(k), v).unwrap();
    }
    assert!(h.accounting_holds());
    h.release(m);
    assert_eq!((h.live(), h.bytes()), (0, 0));
}

// ---- sizes ----------------------------------------------------------------------------------------------------

#[test]
fn implemented_representation_sizes() {
    use std::mem::size_of;
    assert_eq!(size_of::<Value>(), 16);
    assert_eq!(
        size_of::<HObj>(),
        40,
        "the collection variants keep the object size"
    );
    assert_eq!(size_of::<crate::rheap::WeakRef>(), 12);
    assert_eq!(size_of::<MapEntry>(), 32);
    assert_eq!(size_of::<table::Node>(), 16);
    assert_eq!(table::slot_bytes::<MapEntry>(), 48);
    assert_eq!(table::slot_bytes::<Value>(), 32);
}

#[test]
fn the_heap_slot_keeps_its_size() {
    assert_eq!(crate::rheap::slot_size_for_test(), 56);
}

#[test]
fn unused_reference_model_import_guard() {
    let _ = BTreeMap::<i64, i64>::new();
}

#[test]
fn keyed_operations_charge_exactly_the_formula_before_the_work() {
    // get on a map of n Int keys: base step + ext(h(n) * (H(k) + 1)), H(Int) = 1.
    // insert of a new Int key (no maintenance): + ext(h(n)*2 + 2*h(n+1) + 73).
    let mut h = heap();
    let m = new_map(&mut h, 4096);
    for k in 0..1000 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(0)).unwrap();
    }
    let n = 1000u64;
    let ext = |u: u64| u.saturating_sub(1) / 64;
    let l = metered(1 << 40);
    let mut st = 0u64;
    let _ = table::get(
        &mut h,
        &m,
        &Value::Int(5),
        &mut kb(),
        &mut Meter::start(&mut st, &l).unwrap(),
    )
    .unwrap();
    assert_eq!(st, 1 + ext(avl_height_bound(n) * 2), "get");
    let mut st = 0u64;
    {
        let mut me = Meter::start(&mut st, &l).unwrap();
        let _ = table::insert::<MapEntry>(
            &mut h,
            &m,
            Value::Int(5000),
            Value::Int(0),
            &mut kb(),
            &mut me,
            None,
        )
        .map_err(|e| e.0)
        .unwrap();
    }
    let u = avl_height_bound(n) * 2 + 2 * avl_height_bound(n + 1) + 73;
    assert_eq!(st, 1 + ext(u), "insert");
    // Ordinary execution charges nothing.
    let o = ordinary();
    let mut st = 0u64;
    let _ = table::get(
        &mut h,
        &m,
        &Value::Int(5),
        &mut kb(),
        &mut Meter::start(&mut st, &o).unwrap(),
    )
    .unwrap();
    assert_eq!(st, 0);
    h.release(m);
}

// ---- fail-closed search on injected index corruption (not reachable through the operations) ------------------

#[test]
fn a_corrupted_index_fails_closed_in_lookups_and_mutations() {
    // These assertions are about the tree search; `Int` keys reach it only when they overflow the hash index.
    let _tree = TreeOnly::new();
    use super::table::{corrupt_link_for_test as corrupt, links_for_test as links};
    // Three key paths: Int and String (dedicated loops) and composite (generic comparator).
    for kind in 0..3 {
        let mut h = heap();
        let mk = |h: &mut Heap, i: i64| -> Value {
            match kind {
                0 => Value::Int(i),
                1 => s(h, &format!("{i:05}")),
                _ => comp(h, 7, vec![Value::Int(i), Value::Int(0)]),
            }
        };
        let m = new_map(&mut h, 0);
        for i in 0..64 {
            let k = mk(&mut h, i);
            minsert(&mut h, &m, k, Value::Int(i)).unwrap();
        }
        let probe = mk(&mut h, 1_000);
        let get = |h: &mut Heap| {
            let (mut st, l) = (0u64, ordinary());
            table::get(
                h,
                &m,
                &probe,
                &mut kb(),
                &mut Meter::start(&mut st, &l).unwrap(),
            )
        };
        assert_eq!(get(&mut h).unwrap(), None, "kind {kind}: intact");
        // A tombstone in the middle of the slots: remove key 10 (slot 10).
        let ten = mk(&mut h, 10);
        assert!(mremove(&mut h, &m, &ten).is_some());
        ten.release(&mut h);
        let (root, _) = links::<MapEntry>(&h, &m, None);
        // 1. A link outside the storage.
        corrupt::<MapEntry>(&mut h, &m, Some(root), true, 1 << 30);
        assert_eq!(
            get(&mut h).unwrap_err(),
            CollError::Integrity,
            "kind {kind}: out of range"
        );
        // 2. A cycle back to the root: the bounded depth refuses it, in the lookup and in the mutation search.
        corrupt::<MapEntry>(&mut h, &m, Some(root), true, root);
        assert_eq!(
            get(&mut h).unwrap_err(),
            CollError::Integrity,
            "kind {kind}: cycle"
        );
        let k = mk(&mut h, 2_000);
        assert_eq!(
            minsert(&mut h, &m, k, Value::Int(0)).unwrap_err(),
            CollError::Integrity,
            "kind {kind}: insert"
        );
        // 3. A link to the tombstone: its key is no key, so the comparison refuses it.
        corrupt::<MapEntry>(&mut h, &m, None, false, 10);
        assert_eq!(
            get(&mut h).unwrap_err(),
            CollError::Integrity,
            "kind {kind}: tombstone"
        );
        probe.release(&mut h);
        std::mem::forget(m); // the table is corrupted: not destroyed
    }
}

#[test]
fn a_new_table_body_draws_its_header_and_both_buffers_from_the_reservation() {
    let mut h = heap();
    let header = std::mem::size_of::<table::Table<MapEntry>>() as u64;
    let n = 8u64;
    let slots = n * 48;
    // Exactly header + both buffers: built; one byte less: refused (the header is drawn first).
    for (bytes, ok) in [
        (header + slots, true),
        (header + slots - 1, false),
        (slots, false),
    ] {
        let r = h.reserve(bytes).unwrap();
        let body = table::new_body::<MapEntry>(n, &h.token_for_reservation(&r));
        assert_eq!(body.is_ok(), ok, "reserved {bytes}");
        if let Ok(b) = body {
            assert_eq!(b[0].charge(), header + slots);
        }
        h.unreserve(r);
    }
    assert!(!h.fault());
}

// ---- key-work accounting of the bounded `Int` search ----------------------------------------------------------------

/// One read entry point: (heap, map, key, key budget) → whether the key was found.
type IntRead = fn(&mut Heap, &Handle, i64, &mut KeyBudget) -> Result<bool, CollError>;

/// The three read entry points that can take the bounded `Int` search, on a map: `get` and `contains` (through
/// `lookup`) and `find_in` (a resolved body).
fn int_reads() -> [(&'static str, IntRead); 3] {
    [
        ("get", |h, m, k, kb| {
            let (mut st, l) = (0u64, ordinary());
            table::get(
                h,
                m,
                &Value::Int(k),
                kb,
                &mut Meter::start(&mut st, &l).unwrap(),
            )
            .map(|v| v.is_some())
        }),
        ("contains", |h, m, k, kb| {
            let (mut st, l) = (0u64, ordinary());
            table::contains::<MapEntry>(
                h,
                m,
                &Value::Int(k),
                kb,
                &mut Meter::start(&mut st, &l).unwrap(),
            )
        }),
        ("find_in", |h, m, k, kb| {
            let (mut st, l) = (0u64, ordinary());
            let t = table::body::<MapEntry>(h, m)?;
            table::find_in(
                t,
                h,
                &Value::Int(k),
                kb,
                &mut Meter::start(&mut st, &l).unwrap(),
            )
            .map(|s| s.is_some())
        }),
    ]
}

fn int_map(h: &mut Heap, n: i64) -> Handle {
    let m = new_map(h, 0);
    for i in 0..n {
        minsert(h, &m, Value::Int(2 * i), Value::Int(i)).unwrap();
    }
    m
}

/// An `Int` lookup uses exactly the key work of the comparisons it makes (one unit each) on top of the key's pre-walk,
/// whichever search runs: the budget's `used` after the operation is `pre-walk + comparisons` for present and absent
/// keys, through every read entry point.
#[test]
fn an_int_lookup_uses_exactly_the_key_work_of_its_comparisons() {
    // These assertions are about the tree search; `Int` keys reach it only when they overflow the hash index.
    let _tree = TreeOnly::new();
    let mut h = heap();
    let empty = int_map(&mut h, 0);
    let m = int_map(&mut h, 1000);
    for (name, read) in int_reads() {
        // Pre-walk alone: an empty map makes no comparison.
        reset();
        let mut kb0 = kb();
        assert_eq!(read(&mut h, &empty, 7, &mut kb0), Ok(false), "{name}");
        assert_eq!(reset().comparisons, 0, "{name}: empty map");
        let prewalk = kb0.used();
        assert!(
            prewalk >= 1,
            "{name}: the pre-walk of an Int key is charged"
        );
        let mut deepest = 0;
        for k in (-3..2003).step_by(7) {
            reset();
            let mut b = kb();
            let found = read(&mut h, &m, k, &mut b).unwrap();
            let c = reset().comparisons;
            assert_eq!(
                found,
                (0..2000).contains(&k) && k % 2 == 0,
                "{name} key {k}"
            );
            assert!(c >= 1, "{name} key {k}: a non-empty map is compared");
            assert_eq!(
                b.used(),
                prewalk + c,
                "{name} key {k}: used = pre-walk + comparisons"
            );
            deepest = deepest.max(c);
        }
        assert!(
            deepest >= 9,
            "{name}: deep paths were exercised ({deepest})"
        );
    }
    h.release(m);
    h.release(empty);
}

/// The bounded search runs only when the budget has room for every comparison a valid tree can need. With less room
/// the comparisons are charged one by one **before** each is made: the operation stops at the first comparison its
/// budget cannot pay, at every room from zero to the bound, and it is refused exactly when the path needs more.
#[test]
fn an_int_lookup_never_compares_beyond_the_room_of_its_key_budget() {
    // These assertions are about the tree search; `Int` keys reach it only when they overflow the hash index.
    let _tree = TreeOnly::new();
    let mut h = heap();
    let m = int_map(&mut h, 1000);
    let bound = avl_height_bound(1000);
    for (name, read) in int_reads() {
        let mut b0 = kb();
        read(&mut h, &m, 1, &mut b0).unwrap();
        // The work of the unconstrained operation, for an absent key at the end of the longest probe found.
        let (mut key, mut needed) = (0i64, 0u64);
        for k in (-1..2001).step_by(2) {
            reset();
            read(&mut h, &m, k, &mut kb()).unwrap();
            let c = reset().comparisons;
            if c > needed {
                (key, needed) = (k, c);
            }
        }
        assert!(
            needed >= 9 && needed <= bound,
            "{name}: needed {needed}, bound {bound}"
        );
        reset();
        let mut probe = kb();
        read(&mut h, &m, key, &mut probe).unwrap();
        let prewalk = probe.used() - reset().comparisons;
        let mut refused = 0;
        for room in 0..=bound + 1 {
            reset();
            let mut b = KeyBudget::new(prewalk + room);
            let r = read(&mut h, &m, key, &mut b);
            let c = reset().comparisons;
            assert!(
                b.used() <= prewalk + room,
                "{name} room {room}: used beyond the maximum"
            );
            if room >= needed {
                assert_eq!(r, Ok(false), "{name} room {room}");
                assert_eq!(
                    (c, b.used()),
                    (needed, prewalk + needed),
                    "{name} room {room}"
                );
            } else {
                assert_eq!(r, Err(CollError::KeyWork), "{name} room {room}");
                // The counter records a comparison when it is attempted, before its charge: `room` were paid and
                // made, the next one was refused at its charge, and nothing ran after the refusal.
                assert_eq!(
                    c,
                    room + 1,
                    "{name} room {room}: stopped at the first comparison the budget could not pay"
                );
                refused += 1;
            }
        }
        assert_eq!(
            refused, needed,
            "{name}: refused at every room below the need"
        );
    }
    h.release(m);
}

/// A path deeper than `h(live)` is a corrupted table: the bounded search refuses it at exactly that depth (it does not
/// run one level further and report the key as absent).
#[test]
fn the_bounded_int_search_refuses_a_path_one_level_deeper_than_the_height_bound() {
    // These assertions are about the tree search; `Int` keys reach it only when they overflow the hash index.
    let _tree = TreeOnly::new();
    use super::table::{corrupt_link_for_test as corrupt, links_for_test as links};
    for (name, read) in int_reads() {
        let mut h = heap();
        let m = new_map(&mut h, 0);
        for i in [10i64, 20, 30] {
            minsert(&mut h, &m, Value::Int(i), Value::Int(i)).unwrap();
        }
        assert_eq!(avl_height_bound(3), 2);
        assert_eq!(read(&mut h, &m, 99, &mut kb()), Ok(false), "{name}: intact");
        // root 20, left 10, right 30. Hang 10 under 30's right: the probe for 99 now walks 20 → 30 → 10, three levels.
        let (root, _) = links::<MapEntry>(&h, &m, None);
        let (left, right) = links::<MapEntry>(&h, &m, Some(root));
        corrupt::<MapEntry>(&mut h, &m, Some(right), true, left);
        assert_eq!(
            read(&mut h, &m, 99, &mut kb()),
            Err(CollError::Integrity),
            "{name}: three levels where the bound is two"
        );
        std::mem::forget(m); // the table is corrupted: not destroyed
    }
}

// ---- hole state in the entry (map run tags in the dead entry; hashed map nodes untouched) --------------

/// A map whose keys are all hashed, with removals that make single holes, an adjacent pair (a run of 2 whose two ends
/// carry the tag) and a run of 3: after each removal the invariants hold (run tags I5, holes I2, index H4–H7) and
/// iteration yields exactly the live keys in insertion order. Discriminates: hole detection by the node height (a
/// removed hashed map slot keeps its `HASHED` node), a run tag written at only one end, and an index check that does
/// not skip the dead nodes of holes.
#[test]
fn lay_hashed_map_removals_keep_every_invariant() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    for k in 0..40 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(100 + k)).unwrap();
    }
    assert_eq!(
        table::body::<MapEntry>(&h, &m).unwrap().overflow_len(),
        0,
        "every key hashed"
    );
    let mut model: Vec<(i64, i64)> = (0..40).map(|k| (k, 100 + k)).collect();
    for k in [7, 20, 21, 30, 31, 32, 5] {
        assert_eq!(
            mremove(&mut h, &m, &Value::Int(k)).map(|v| int(&v)),
            Some(100 + k)
        );
        model.retain(|&(x, _)| x != k);
        check(&h, &m);
        assert_eq!(keys_in_order(&h, &m), model);
    }
    let t = table::body::<MapEntry>(&h, &m).unwrap();
    assert!(
        t.holes() >= 7,
        "the holes are still there (no compaction yet): {}",
        t.holes()
    );
    // Removed keys are absent; a re-insert appends at the end.
    assert!(mget(&mut h, &m, &Value::Int(21)).is_none());
    minsert(&mut h, &m, Value::Int(21), Value::Int(1)).unwrap();
    model.push((21, 1));
    check(&h, &m);
    assert_eq!(keys_in_order(&h, &m), model);
    h.release(m);
}

/// The same removals in the overflow tree (every key linked in the AVL, `TreeOnly`): tree slots still get the `HOLE`
/// node; invariants and order hold.
#[test]
fn lay_tree_map_removals_keep_every_invariant() {
    let _t = TreeOnly::new();
    let mut h = heap();
    let m = new_map(&mut h, 0);
    for k in 0..40 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(100 + k)).unwrap();
    }
    assert_eq!(
        table::body::<MapEntry>(&h, &m).unwrap().overflow_len(),
        40,
        "every key in the tree"
    );
    let mut model: Vec<(i64, i64)> = (0..40).map(|k| (k, 100 + k)).collect();
    for k in [7, 20, 21, 30, 31, 32, 5] {
        mremove(&mut h, &m, &Value::Int(k));
        model.retain(|&(x, _)| x != k);
        check(&h, &m);
        assert_eq!(keys_in_order(&h, &m), model);
    }
    h.release(m);
}

/// A clone of a map with a hole run copies each hole's run tag (the clone's run tags I5 hold) and owns nothing for
/// the holes.
#[test]
fn lay_clone_copies_hole_run_tags() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    for k in 0..20 {
        minsert(&mut h, &m, Value::Int(k), Value::Int(k)).unwrap();
    }
    for k in [3, 4, 5, 10] {
        mremove(&mut h, &m, &Value::Int(k));
    }
    let (mut st, l) = (0u64, ordinary());
    let c = table::clone::<MapEntry>(&mut h, &m, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    let ct = table::body::<MapEntry>(&h, &c).unwrap();
    assert_eq!(ct.holes(), 4);
    ct.check(&h).unwrap();
    assert_eq!(keys_in_order(&h, &c), keys_in_order(&h, &m));
    assert!(h.accounting_holds());
    h.release(c);
    h.release(m);
}

/// `Unit` marks a hole, so the table refuses `Unit` as a key at the storage level (fail closed): the authoritative
/// refusal is the key pre-walk (`keys::prewalk_general`), which every insertion runs before searching or appending.
/// Not observable from verified programs: see `lay_unit_keys_never_reach_a_table` (pura-vm source level).
#[test]
fn lay_a_unit_key_is_refused_by_the_table() {
    let mut h = heap();
    // Empty map: nothing to compare against; the refusal comes from the key pre-walk.
    let m = new_map(&mut h, 4);
    let r = minsert(&mut h, &m, Value::Unit, Value::Int(2));
    assert!(matches!(r, Err(CollError::Integrity)), "{r:?}");
    let t = table::body::<MapEntry>(&h, &m).unwrap();
    assert_eq!((t.len(), t.live()), (0, 0), "nothing was appended");
    minsert(&mut h, &m, Value::Int(1), Value::Int(1)).unwrap();
    check(&h, &m);
    h.release(m);
}

/// GIP: every growth of a map grows its entry buffer in place (path probe: `in_place_rebuilds` counts one per
/// capacity increase), with holes present at growth time; after each growth the structural check, exact accounting
/// and the insertion-ordered contents against a reference model hold. Int keys (hash index) and string keys (the
/// overflow tree) are both exercised.
#[test]
fn in_place_growth_keeps_every_invariant() {
    // Int keys: interleaved inserts and removals, so growth meets holes.
    let mut h = heap();
    let m = new_map(&mut h, 0);
    let mut model: Vec<(i64, i64)> = Vec::new();
    let mut rng = Lcg(17);
    reset();
    let (mut grows, mut cap) = (0u64, table::body::<MapEntry>(&h, &m).unwrap().cap());
    for step in 0..30_000i64 {
        let k = (rng.next() % 40_000) as i64;
        if rng.next().is_multiple_of(4) {
            let got = mremove(&mut h, &m, &Value::Int(k)).map(|v| int(&v));
            let want = model
                .iter()
                .position(|e| e.0 == k)
                .map(|i| model.remove(i).1);
            assert_eq!(got, want, "remove {k} at step {step}");
        } else {
            minsert(&mut h, &m, Value::Int(k), Value::Int(step)).unwrap();
            match model.iter_mut().find(|e| e.0 == k) {
                Some(e) => e.1 = step,
                None => model.push((k, step)),
            }
        }
        let c = table::body::<MapEntry>(&h, &m).unwrap().cap();
        if c > cap {
            // Geometric growth is unchanged by growing in place: at least `cap + max(⌈cap/4⌉, 4)` (unlimited heap).
            assert!(
                c >= cap + cap.div_ceil(4).max(4),
                "geometric growth: {cap} -> {c}"
            );
            grows += 1;
            check(&h, &m);
            assert_eq!(keys_in_order(&h, &m), model, "contents after growth to {c}");
        }
        cap = c;
    }
    let n = reset();
    assert!(grows >= 8, "the sequence grows the map: {grows}");
    assert_eq!(n.in_place_rebuilds, grows, "every growth ran in place");
    check(&h, &m);
    assert_eq!(keys_in_order(&h, &m), model);
    h.release(m);
    assert_eq!(h.live(), 0);
    assert_eq!(h.bytes(), 0, "every stored charge released");
}

/// GIP, string keys (the overflow tree): every growth runs in place and keeps every key reachable. (A separate
/// test: the accounting instrumentation assumes one heap per test thread.)
#[test]
fn string_keyed_growth_is_in_place() {
    let mut h = heap();
    let m = new_map(&mut h, 0);
    let mut live: Vec<i64> = Vec::new();
    reset();
    for i in 0..3_000i64 {
        let k = s(&mut h, &format!("key{}", i % 2_000));
        if i % 5 == 4 {
            let r = mremove(&mut h, &m, &k);
            k.release(&mut h);
            if let Some(v) = r {
                live.retain(|x| *x != int(&v));
            }
        } else {
            let _ = minsert(&mut h, &m, k, Value::Int(i % 2_000)).unwrap();
            if !live.contains(&(i % 2_000)) {
                live.push(i % 2_000);
            }
        }
    }
    assert!(
        reset().in_place_rebuilds >= 4,
        "string-keyed growth ran in place"
    );
    check(&h, &m);
    for x in live {
        let k = s(&mut h, &format!("key{x}"));
        assert_eq!(
            mget(&mut h, &m, &k).map(|v| int(&v)),
            Some(x),
            "key{x} reachable"
        );
        k.release(&mut h);
    }
    h.release(m);
    assert_eq!(h.live(), 0);
    assert_eq!(h.bytes(), 0, "every stored charge released");
}
