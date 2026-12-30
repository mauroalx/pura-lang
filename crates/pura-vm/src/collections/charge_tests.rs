//! Exact step and key-work charging of the key pre-walk, the List members and `Set::from`, and complete rollback of
//! `Set::from` at every step-budget refusal (including the final publication check).

use super::keys::{avl_height_bound, KeyBudget, MAX_KEY_WORK};
use super::table::{self, MapEntry};
use super::tests::reset;
use super::{list, CollError, Meter};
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
fn finite(n: u64) -> Limits {
    Limits {
        steps: crate::StepPolicy::finite(n).unwrap(),
        ..Limits::default()
    }
}
fn ordinary() -> Limits {
    Limits::default()
}
/// The steps beyond the base step for `u` work units.
fn ext(u: u64) -> u64 {
    u.saturating_sub(1) / 64
}
fn string(h: &mut Heap, x: &str) -> Value {
    let r = h.reserve(x.len() as u64).unwrap();
    Value::Obj(h.alloc(r, HObj::Str(x.into())).unwrap())
}
fn pair(h: &mut Heap, a: Value, b: Value) -> Value {
    let r = h.reserve(32).unwrap();
    Value::Obj(
        h.alloc(
            r,
            HObj::Comp {
                type_idx: 7,
                variant: 0,
                fields: vec![a, b],
            },
        )
        .unwrap(),
    )
}
/// A key whose unfolded tree has `2^(levels+1) − 1` nodes, stored in `levels + 1` objects.
fn dag(h: &mut Heap, levels: u32) -> Value {
    let mut v = Value::Int(1);
    for _ in 0..levels {
        let a = v.dup(h).unwrap();
        v = pair(h, v, a);
    }
    v
}
fn empty<E: table::Kind>(h: &mut Heap) -> Handle {
    let (mut st, l) = (0u64, ordinary());
    table::new::<E>(h, 0, &mut Meter::start(&mut st, &l).unwrap()).unwrap()
}
/// Runs `get` with a fresh meter under `l` and key-work ceiling `kw`; returns the outcome, the steps charged and the
/// key units used.
fn get(
    h: &mut Heap,
    m: &Handle,
    k: &Value,
    l: &Limits,
    kw: u64,
) -> (Result<Option<Value>, CollError>, u64, u64) {
    let mut st = 0u64;
    let mut kb = KeyBudget::new(kw);
    let r = match Meter::start(&mut st, l) {
        Ok(mut me) => table::get(h, m, k, &mut kb, &mut me),
        Err(e) => Err(e),
    };
    (r, st, kb.used())
}

#[test]
fn the_key_prewalk_charges_steps_before_each_node_and_stops_at_the_first_refused_charge() {
    let mut h = heap();
    for levels in [6u32, 12] {
        let k = dag(&mut h, levels);
        let nodes = (1u64 << (levels + 1)) - 1;
        let m = empty::<MapEntry>(&mut h);
        // Empty map: no comparison, h(0) = 0, so the operation costs its base step plus ext(H(k)).
        let need = 1 + ext(nodes);
        assert!(need >= 2, "the key needs steps beyond the base step");
        reset();
        let (r, st, used) = get(&mut h, &m, &k, &finite(need), MAX_KEY_WORK);
        assert_eq!(
            (r.unwrap(), st, used),
            (None, need, nodes),
            "levels {levels}: exact budget"
        );
        assert_eq!(reset().prewalk_nodes, nodes);
        // One step short: refused by steps, after exactly the nodes the room paid for.
        let (r, _, used) = get(&mut h, &m, &k, &finite(need - 1), MAX_KEY_WORK);
        assert_eq!(r.unwrap_err(), CollError::StepBudget);
        // The base step covers the first 64 units; each further step 64 more.
        let paid = 64 * (need - 1);
        let c = reset();
        assert_eq!(
            (c.prewalk_nodes, c.comparisons),
            (paid, 0),
            "levels {levels}: early termination"
        );
        assert!(
            paid < nodes && used == paid + 1,
            "the refused unit is charged to key work only"
        );
        // Ordinary mode: no step is charged, the walk is complete and bounded by key work alone.
        let (r, st, used) = get(&mut h, &m, &k, &ordinary(), MAX_KEY_WORK);
        assert_eq!((r.unwrap(), st, used), (None, 0, nodes));
        // Key work exactly at the key's size accepts; one less refuses after exactly that many nodes, in both modes.
        for l in [ordinary(), finite(1 << 40)] {
            assert_eq!(get(&mut h, &m, &k, &l, nodes).0.unwrap(), None);
            reset();
            let (r, _, _) = get(&mut h, &m, &k, &l, nodes - 1);
            assert_eq!(r.unwrap_err(), CollError::KeyWork);
            assert_eq!(reset().prewalk_nodes, nodes - 1);
        }
        k.release(&mut h);
        h.release(m);
    }
    // The same on a set (contains).
    let k = dag(&mut h, 10);
    let set = empty::<Value>(&mut h);
    let need = 1 + ext(2047);
    for (budget, ok) in [(need, true), (need - 1, false)] {
        let (mut st, l) = (0u64, finite(budget));
        let r = table::contains::<Value>(
            &h,
            &set,
            &k,
            &mut KeyBudget::new(MAX_KEY_WORK),
            &mut Meter::start(&mut st, &l).unwrap(),
        );
        assert_eq!(r.is_ok(), ok, "set budget {budget}");
    }
    k.release(&mut h);
    h.release(set);
    assert_eq!((h.live(), h.bytes()), (0, 0));
}

#[test]
fn keyed_charges_are_walk_plus_search_precharge_for_scalar_string_and_composite_keys() {
    let mut h = heap();
    let n = 1000u64;
    let hn = avl_height_bound(n);
    // Three maps, one per key path: integer and string (dedicated search loops) and composite (generic comparator).
    type Mk = fn(&mut Heap, i64) -> Value;
    let int: Mk = |_, i| Value::Int(i);
    let st: Mk = |h, i| string(h, &format!("{i:0300}"));
    let cp: Mk = |h, i| pair(h, Value::Int(i), Value::Int(-i));
    // `int` runs twice — through the overflow tree (`TreeOnly`, the original assertions) and through the hash
    // index (`int-hash`: a hit is exactly one comparison, a miss none). The step charges are the same in both.
    for (name, mk, hk, tree) in [
        ("int", int, 1u64, true),
        ("int-hash", int, 1u64, false),
        ("string", st, 301, true),
        ("composite", cp, 3, true),
    ] {
        let _tree = (tree && name == "int").then(super::tests::TreeOnly::new);
        let m = empty::<MapEntry>(&mut h);
        for i in 0..n as i64 {
            let k = mk(&mut h, 2 * i);
            let (mut s, l) = (0u64, ordinary());
            table::insert::<MapEntry>(
                &mut h,
                &m,
                k,
                Value::Int(i),
                &mut KeyBudget::new(MAX_KEY_WORK),
                &mut Meter::start(&mut s, &l).unwrap(),
                None,
            )
            .map_err(|e| e.0)
            .unwrap();
        }
        // Hit and miss: the base step plus ext(H + h(n)·(H + 1)); the comparisons are prepaid (no further step).
        let need = 1 + ext(hk + hn * (hk + 1));
        for probe in [10i64, 11] {
            let k = mk(&mut h, probe);
            reset();
            let (r, s, used) = get(&mut h, &m, &k, &finite(need), MAX_KEY_WORK);
            let c = reset();
            assert_eq!(s, need, "{name} {probe}: exact steps");
            assert_eq!(r.unwrap().is_some(), probe % 2 == 0, "{name} {probe}");
            if tree {
                assert!(
                    c.comparisons >= 1 && c.comparisons <= hn,
                    "{name}: comparisons made"
                );
                assert!(used > hk, "{name}: comparisons are charged to key work");
            } else {
                let hit = u64::from(probe % 2 == 0);
                assert_eq!(
                    c.comparisons, hit,
                    "{name} {probe}: one comparison on a hit, none on a miss"
                );
                assert_eq!(
                    c.hash_hits, hit,
                    "{name} {probe}: answered by the hash index"
                );
                assert_eq!(
                    used,
                    hk + hit,
                    "{name} {probe}: key work = pre-walk + comparisons"
                );
            }
            let (r, _, _) = get(&mut h, &m, &k, &finite(need - 1), MAX_KEY_WORK);
            assert_eq!(
                r.unwrap_err(),
                CollError::StepBudget,
                "{name}: one step short"
            );
            assert_eq!(
                reset().comparisons,
                0,
                "{name}: refused before the first comparison"
            );
            k.release(&mut h);
        }
        h.release(m);
    }
    assert_eq!((h.live(), h.bytes()), (0, 0));
}

#[test]
fn a_charge_exceeding_both_ceilings_reports_key_work() {
    let mut h = heap();
    let m = empty::<MapEntry>(&mut h);
    let k = string(&mut h, &"x".repeat(1000)); // H = 1 + 1000, charged as 1 then 1000
    let need = 1 + ext(1001); // 16 steps
    let cases = [
        (1000, 1, Err(CollError::KeyWork)), // the 1000-unit charge exceeds both ceilings
        (MAX_KEY_WORK, 1, Err(CollError::StepBudget)), // steps only
        (1000, 1 << 40, Err(CollError::KeyWork)), // key work only
        (1001, need, Ok(None)),             // exactly at both
        (1001, need - 1, Err(CollError::StepBudget)),
        (1000, need - 1, Err(CollError::KeyWork)),
    ];
    for (kw, steps, want) in cases {
        let (r, _, _) = get(&mut h, &m, &k, &finite(steps), kw);
        assert_eq!(r, want, "key work {kw}, steps {steps}");
    }
    k.release(&mut h);
    h.release(m);
}

fn list_of(h: &mut Heap, xs: Vec<Value>) -> Handle {
    let (mut st, l) = (0u64, ordinary());
    let li = list::new(h, xs.len() as u64, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    for x in xs {
        list::push(h, &li, x, &mut Meter::start(&mut st, &l).unwrap())
            .map_err(|e| e.0)
            .unwrap();
    }
    li
}

#[test]
fn set_from_charges_every_elements_walk_exactly() {
    let mut h = heap();
    let lens = [200usize, 201, 202, 201];
    let xs: Vec<Value> = lens
        .iter()
        .map(|&n| string(&mut h, &"s".repeat(n)))
        .collect();
    let li = list_of(&mut h, xs);
    // 7 + 6m, then per element 1 + H + h(n)·(H + 1) (+ 2·h(n + 1) + 73 when new), then the publication check 6.
    let mut u = 7 + 6 * lens.len() as u64;
    let mut live = 0u64;
    for (i, &n) in lens.iter().enumerate() {
        let hk = 1 + n as u64;
        u += 1 + hk + avl_height_bound(live) * (hk + 1);
        if !lens[..i].contains(&n) {
            u += 2 * avl_height_bound(live + 1) + 73;
            live += 1;
        }
    }
    u += 6;
    let need = 1 + ext(u);
    let (mut st, l) = (0u64, finite(need));
    let s = table::set_from_list(
        &mut h,
        &li,
        MAX_KEY_WORK,
        &mut Meter::start(&mut st, &l).unwrap(),
    )
    .unwrap();
    assert_eq!(st, need);
    assert_eq!(table::body::<Value>(&h, &s).unwrap().live(), 3);
    h.release(s);
    let (mut st, l) = (0u64, finite(need - 1));
    let r = table::set_from_list(
        &mut h,
        &li,
        MAX_KEY_WORK,
        &mut Meter::start(&mut st, &l).unwrap(),
    );
    assert_eq!(r.unwrap_err(), CollError::StepBudget);
    h.release(li);
    assert_eq!((h.live(), h.bytes()), (0, 0));
}

#[test]
fn set_from_rolls_back_completely_at_every_step_refusal_including_the_publication_check() {
    let mut final_stage = 0;
    for k in 1..=40u64 {
        let mut h = heap();
        // Heap elements with duplicates: a lost or extra count would leave objects alive or fault at release.
        let xs: Vec<Value> = (0..k)
            .map(|i| string(&mut h, &format!("e{}", i % 7)))
            .collect();
        let li = list_of(&mut h, xs);
        let (mut st, big) = (0u64, finite(1 << 40));
        let s = table::set_from_list(
            &mut h,
            &li,
            MAX_KEY_WORK,
            &mut Meter::start(&mut st, &big).unwrap(),
        )
        .unwrap();
        h.release(s);
        let need = st;
        for budget in 1..need {
            let before = (h.bytes(), h.live(), h.headroom());
            let (mut st, l) = (0u64, finite(budget));
            reset();
            let r = Meter::start(&mut st, &l)
                .and_then(|mut me| table::set_from_list(&mut h, &li, MAX_KEY_WORK, &mut me));
            assert_eq!(
                r.unwrap_err(),
                CollError::StepBudget,
                "k {k} budget {budget}"
            );
            final_stage += reset().publication_check_refused;
            assert_eq!(
                (h.bytes(), h.live(), h.headroom()),
                before,
                "k {k} budget {budget}: state restored"
            );
            assert!(h.accounting_holds() && !h.fault());
            // The heap stays usable: a later allocation succeeds.
            string(&mut h, "after").release(&mut h);
        }
        h.release(li);
        assert_eq!((h.live(), h.bytes()), (0, 0), "k {k}: every count returned");
    }
    assert!(
        final_stage > 0,
        "some budget is refused exactly at the publication check"
    );
}

#[test]
fn list_members_charge_exactly_their_contract() {
    let mut h = heap();
    let l = finite(1 << 40);
    // push: exactly one step, also when the storage grows (the copy is prepaid).
    let li = list_of(&mut h, vec![]);
    let mut grown = 0;
    for i in 0..1024 {
        let before = h.bytes();
        let mut st = 0u64;
        list::push(
            &mut h,
            &li,
            Value::Int(i),
            &mut Meter::start(&mut st, &l).unwrap(),
        )
        .map_err(|e| e.0)
        .unwrap();
        grown += u64::from(h.bytes() > before);
        assert_eq!(st, 1, "push {i}");
    }
    assert!(grown >= 5, "growths were exercised");
    let mut model: Vec<i64> = (0..1024).collect();
    // remove(i): exactly 1 + (n − i) steps, refused one step short with nothing changed.
    for (i, n) in [(0u64, 1024u64), (1000, 1023), (1021, 1022)] {
        let want = 1 + (n - i);
        let (mut st, lt) = (0u64, finite(want - 1));
        let gen = list::generation(&h, &li).unwrap();
        let r = list::remove(&mut h, &li, i, &mut Meter::start(&mut st, &lt).unwrap());
        assert_eq!(r.unwrap_err(), CollError::StepBudget, "remove({i}) of {n}");
        assert_eq!(
            (
                list::len(&h, &li).unwrap(),
                list::generation(&h, &li).unwrap()
            ),
            (n, gen)
        );
        let (mut st, lt) = (0u64, finite(want));
        let v = list::remove(&mut h, &li, i, &mut Meter::start(&mut st, &lt).unwrap()).unwrap();
        assert_eq!(
            (st, v),
            (want, Value::Int(model.remove(i as usize))),
            "remove({i}) of {n}"
        );
    }
    // clear and clone: exactly 1 + n.
    let n = list::len(&h, &li).unwrap();
    let mut st = 0u64;
    let c = list::clone(&mut h, &li, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    assert_eq!(st, 1 + n);
    let mut st = 0u64;
    list::clear(&mut h, &c, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    assert_eq!(st, 1 + n);
    h.release(c);
    h.release(li);
    assert_eq!((h.live(), h.bytes()), (0, 0));
}

/// The table form of `h(n)` equals the recurrence at every small `n`, at every threshold and its neighbours up to
/// the largest admissible element count (2^32 − 2) and far beyond.
#[test]
fn the_height_bound_table_equals_the_recurrence() {
    use super::keys::avl_height_bound_recurrence as rec;
    for n in 0..=200_000u64 {
        assert_eq!(avl_height_bound(n), rec(n), "n={n}");
    }
    let (mut a, mut b) = (1u64, 1u64);
    while let Some(next) = a.checked_add(b) {
        let t = next - 1;
        if t > (1u64 << 62) {
            break;
        }
        for n in [t.saturating_sub(1), t, t + 1] {
            assert_eq!(avl_height_bound(n), rec(n), "n={n}");
        }
        a = b;
        b = next;
    }
    for n in [
        (1u64 << 32) - 2,
        (1u64 << 32) - 1,
        1u64 << 32,
        (1u64 << 40) + 7,
    ] {
        assert_eq!(avl_height_bound(n), rec(n), "n={n}");
    }
}

/// The branch-free form of `h(n)` equals the former table walk at every threshold of the whole `u64` range and
/// its neighbours, at every power of two and its neighbours, at the extremes, and at a dense small range; the walk
/// equals the recurrence where the recurrence is defined (above).
#[test]
fn the_branch_free_height_bound_equals_the_walk() {
    use super::keys::avl_height_bound_walk as walk;
    let mut points = vec![0u64, 1, 2, 3, u64::MAX, u64::MAX - 1, u64::MAX / 2];
    for b in 0..64 {
        let p = 1u64 << b;
        points.extend([p - 1, p, p + 1, p.wrapping_mul(3) / 2]);
    }
    let (mut a, mut b) = (1u64, 1u64);
    while let Some(next) = a.checked_add(b) {
        let t = next - 1;
        points.extend([t - 1, t, t.saturating_add(1)]);
        a = b;
        b = next;
    }
    points.extend(0..=70_000u64);
    let mut checked = 0;
    for n in points {
        assert_eq!(avl_height_bound(n), walk(n), "n={n}");
        checked += 1;
    }
    assert!(checked > 70_000 + 3 * 90 + 4 * 64);
    assert_eq!(avl_height_bound(u64::MAX), 91, "the table's end");
}
