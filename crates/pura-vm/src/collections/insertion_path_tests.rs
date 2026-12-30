//! Insertion paths at the table level: the room-dependent growth plan (`Grow` / `GrowClipped` / `FallbackCompact` /
//! `Refuse` / `Compact`), allocation failure injection and the step × key-work grid, each through every specialized
//! insertion path against the generic `insert`, at heap-byte limits around each fixture's boundary.

use std::collections::BTreeMap;

use super::keys::KeyBudget;
use super::table::{self, Inserted, MapEntry, MapSetInt, Plan};
use super::{CollError, Meter};
use crate::limits::Limits;
use crate::rheap::{Handle, Heap as RHeap, HeapLimits};
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Path {
    Generic,
    Flat,
    FlatNoDirect,
    FlatNoInPlace,
    SetInt,
    SetIntFlat,
    SetIntFlatNoDirect,
    SetIntFlatNoInPlace,
}

const MAP_PATHS: [Path; 4] = [
    Path::Generic,
    Path::Flat,
    Path::FlatNoDirect,
    Path::FlatNoInPlace,
];
const SET_PATHS: [Path; 5] = [
    Path::Generic,
    Path::SetInt,
    Path::SetIntFlat,
    Path::SetIntFlatNoDirect,
    Path::SetIntFlatNoInPlace,
];

struct Restore(Vec<(&'static std::thread::LocalKey<std::cell::Cell<bool>>, bool)>);
impl Drop for Restore {
    fn drop(&mut self) {
        for (f, v) in &self.0 {
            f.with(|c| c.set(*v));
        }
    }
}
fn with_flag(f: &'static std::thread::LocalKey<std::cell::Cell<bool>>, v: bool) -> Restore {
    Restore(vec![(f, f.with(|c| c.replace(v)))])
}

/// Runs one insertion of `key` (value `val` for a map) through `path`, with `limits`' steps and key work.
#[allow(clippy::too_many_arguments)]
fn insert_via(
    heap: &mut Heap,
    h: &Handle,
    set: bool,
    path: Path,
    key: i64,
    val: i64,
    steps: &mut u64,
    limits: &Limits,
) -> Result<bool, CollError> {
    let mut kb = KeyBudget::new(limits.max_key_work);
    let mut m = Meter::after_base(steps, limits);
    let _g = match path {
        Path::FlatNoDirect | Path::SetIntFlatNoDirect => {
            Some(with_flag(&table::DIRECT_FAST_PATHS_OFF, true))
        }
        Path::FlatNoInPlace | Path::SetIntFlatNoInPlace => {
            Some(with_flag(&table::IN_PLACE_COMMIT_OFF, true))
        }
        _ => None,
    };
    let _g2 =
        (path == Path::SetIntFlatNoDirect).then(|| with_flag(&table::SET_KEY_INT_DIRECT_OFF, true));
    let fin = |heap: &mut Heap,
               r: Result<
        (Inserted, Option<crate::rheap::Reservation>),
        (CollError, Value, Value),
    >| match r {
        Ok((i, res)) => {
            if let Some(res) = res {
                heap.unreserve(res);
            }
            Ok(match i {
                Inserted::New => true,
                Inserted::Present(old) => {
                    if let Some(o) = old {
                        o.release(heap);
                    }
                    false
                }
            })
        }
        Err((e, k, v)) => {
            k.release(heap);
            v.release(heap);
            Err(e)
        }
    };
    match (set, path) {
        (false, Path::Generic) => {
            let r = table::insert::<MapEntry>(
                heap,
                h,
                Value::Int(key),
                Value::Int(val),
                &mut kb,
                &mut m,
                None,
            );
            fin(heap, r)
        }
        (true, Path::Generic) => {
            let r = table::insert::<Value>(
                heap,
                h,
                Value::Int(key),
                Value::Unit,
                &mut kb,
                &mut m,
                None,
            );
            fin(heap, r)
        }
        (false, _) => match table::map_set_int_flat(heap, h, key, Value::Int(val), &mut kb, &mut m)
        {
            MapSetInt::Done(Ok(old)) => {
                let new = old.is_none();
                if let Some(o) = old {
                    o.release(heap);
                }
                Ok(new)
            }
            MapSetInt::Done(Err((e, k, v))) => {
                k.release(heap);
                v.release(heap);
                Err(e)
            }
            other => panic!("not a map: {}", matches!(other, MapSetInt::List(_))),
        },
        (true, Path::SetInt) => {
            let r = table::set_insert_int(heap, h, key, &mut kb, &mut m);
            fin(heap, r)
        }
        (true, _) => match table::set_insert_int_flat(heap, h, key, &mut kb, &mut m) {
            Ok(i) => Ok(matches!(i, Inserted::New)),
            Err((e, k, v)) => {
                k.release(heap);
                v.release(heap);
                Err(e)
            }
        },
    }
}

/// The observable state of a table.
#[derive(Clone, Debug, PartialEq, Eq)]
struct St {
    entries: Vec<(i64, i64)>,
    gen: u64,
    bytes: u64,
    objects: u32,
    len_cap_holes: (u64, u64, u64),
    check: Result<(), String>,
    accounting: bool,
}

fn state(heap: &Heap, h: &Handle, set: bool) -> St {
    let int = |v: &Value| match v {
        Value::Int(i) => *i,
        _ => 0,
    };
    macro_rules! of {
        ($t:expr, $kv:expr) => {{
            let t = $t;
            let mut entries = Vec::new();
            let mut p = 0;
            while let Some(q) = t.next_live(p) {
                entries.push($kv(t.entry(q).unwrap()));
                p = q + 1;
            }
            St {
                entries,
                gen: t.generation(),
                bytes: heap.bytes(),
                objects: heap.live(),
                len_cap_holes: (t.len(), t.cap(), t.holes()),
                check: t.check(heap),
                accounting: heap.accounting_holds(),
            }
        }};
    }
    if set {
        of!(table::body::<Value>(heap, h).unwrap(), |e: &Value| (
            int(e),
            0
        ))
    } else {
        of!(table::body::<MapEntry>(heap, h).unwrap(), |e: &MapEntry| (
            int(&e.key),
            int(&e.value)
        ))
    }
}

/// A fixture: the keys inserted (generic path) and removed before the measured insertion, and the measured key.
struct Fx {
    name: &'static str,
    pre: Vec<i64>,
    removed: Vec<i64>,
    refill: Vec<i64>,
    last: Vec<i64>,
}

const HASH_MUL: u64 = 0x9E37_79B9_7F4A_7C15;
fn colliders(n: usize) -> Vec<i64> {
    let mut inv = HASH_MUL;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(HASH_MUL.wrapping_mul(inv)));
    }
    (1..=n as u64)
        .map(|i| ((0x5_1234_5678u64 << 33) | i).wrapping_mul(inv) as i64)
        .collect()
}

fn fixtures() -> Vec<Fx> {
    let c = colliders(40);
    vec![
        // Dense keys: 16 fill a capacity of 16 exactly (direct mode); the next key grows it.
        Fx {
            name: "direct full",
            pre: (0..16).collect(),
            removed: vec![],
            refill: vec![],
            last: vec![16, 3, 1000],
        },
        Fx {
            name: "direct full 32",
            pre: (0..32).collect(),
            removed: vec![],
            refill: vec![],
            last: vec![32, 300, -1],
        },
        // Hash mode (a negative key).
        Fx {
            name: "hash full",
            pre: (-1..15).collect(),
            removed: vec![],
            refill: vec![],
            last: vec![15, -2, 4],
        },
        // Overflow tree: colliders beyond the window.
        Fx {
            name: "tree",
            pre: c.clone(),
            removed: vec![],
            refill: vec![],
            last: vec![7, c[1], -3],
        },
        // Holes below cap/4 in a full table: FallbackCompact when the room does not cover the growth.
        Fx {
            name: "holes few",
            pre: (0..16).collect(),
            removed: vec![2, 5],
            refill: vec![],
            last: vec![16, 2, 40],
        },
        // Holes at cap/4 in a full table: Compact.
        Fx {
            name: "holes many",
            pre: (0..16).collect(),
            removed: vec![1, 2, 3, 4],
            refill: vec![],
            last: vec![16, 1],
        },
        // Hash mode with holes.
        Fx {
            name: "hash holes",
            pre: (-1..15).collect(),
            removed: vec![0, 7],
            refill: vec![],
            last: vec![20, -5],
        },
    ]
}

fn plain() -> Limits {
    Limits::default()
}

/// Builds the fixture in a heap of `max_bytes`; `None` if the build itself is refused (generic path, identical for every
/// measured path).
fn build(fx: &Fx, set: bool, max_bytes: u64) -> Option<(Heap, Handle)> {
    let mut heap = RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes,
    })
    .unwrap();
    let l = plain();
    let mut st = 0u64;
    let h = {
        let mut m = Meter::after_base(&mut st, &l);
        if set {
            table::new::<Value>(&mut heap, 0, &mut m).ok()?
        } else {
            table::new::<MapEntry>(&mut heap, 0, &mut m).ok()?
        }
    };
    let mut ok = true;
    for &k in &fx.pre {
        ok &= insert_via(&mut heap, &h, set, Path::Generic, k, k, &mut st, &l).is_ok();
    }
    for &k in &fx.removed {
        let mut kb = KeyBudget::new(l.max_key_work);
        let mut m = Meter::after_base(&mut st, &l);
        ok &= if set {
            table::remove::<Value>(&mut heap, &h, &Value::Int(k), &mut kb, &mut m, None).is_ok()
        } else {
            match table::remove::<MapEntry>(&mut heap, &h, &Value::Int(k), &mut kb, &mut m, None) {
                Ok((v, r)) => {
                    if let Some(v) = v {
                        v.release(&mut heap);
                    }
                    if let Some(r) = r {
                        heap.unreserve(r);
                    }
                    true
                }
                Err(_) => false,
            }
        };
    }
    for &k in &fx.refill {
        ok &= insert_via(&mut heap, &h, set, Path::Generic, k, k, &mut st, &l).is_ok();
    }
    if ok {
        Some((heap, h))
    } else {
        heap.release(h);
        None
    }
}

type Point = (Result<bool, CollError>, Vec<Plan>, St, bool);

fn measure(
    fx: &Fx,
    set: bool,
    path: Path,
    key: i64,
    max_bytes: u64,
    refuse: &[u8],
    larger_index: bool,
) -> Option<Point> {
    let _w = with_flag(&table::LARGER_INDEX_OFF, !larger_index);
    let (mut heap, h) = build(fx, set, max_bytes)?;
    let before = state(&heap, &h, set);
    super::tests::count(|c| {
        c.plans.clear();
        c.refuse = refuse.to_vec();
    });
    let mut st = 0u64;
    let r = insert_via(&mut heap, &h, set, path, key, 7, &mut st, &plain());
    let (plans, left) = {
        let mut v = (Vec::new(), Vec::new());
        super::tests::count(|c| v = (std::mem::take(&mut c.plans), std::mem::take(&mut c.refuse)));
        v
    };
    let after = state(&heap, &h, set);
    if r.is_err() {
        assert_eq!(
            before, after,
            "{} {path:?} key {key} bytes {max_bytes}: a refusal changes nothing",
            fx.name
        );
    }
    assert_eq!(after.check, Ok(()), "{} {path:?}", fx.name);
    assert!(after.accounting, "{} {path:?}", fx.name);
    heap.release(h);
    assert_eq!(
        (heap.live(), heap.bytes()),
        (0, 0),
        "{} {path:?}: released",
        fx.name
    );
    Some((r, plans, after, left.len() < refuse.len()))
}

/// The room-dependent plan and allocation failure injection: for each fixture, measured key, larger-index setting and
/// refusal injection, at heap-byte limits from the fixture's own need to past the growth's need (every `plain_stride`
/// bytes, every `refuse_stride` bytes with an injected refusal), every specialized insertion path ends exactly as the
/// generic `insert`: the same result (or refusal class), the same growth plan, the same table, bytes and objects after;
/// a refusal changes nothing.
fn room_dependent_plan_sweep(plain_stride: u64, refuse_stride: u64) {
    let _multi = crate::rheap::NoCoverageCheck::new();
    let mut plans_seen: BTreeMap<String, u64> = BTreeMap::new();
    let mut results: BTreeMap<String, u64> = BTreeMap::new();
    let mut points = 0u64;
    let mut injected_hits = 0u64;
    for set in [false, true] {
        let paths: &[Path] = if set { &SET_PATHS } else { &MAP_PATHS };
        for fx in fixtures() {
            // The fixture's own need and the measured insertion's need (unlimited).
            let Some((heap, h)) = build(&fx, set, u64::MAX) else {
                panic!("{} builds", fx.name)
            };
            let need = heap.bytes();
            {
                let mut heap = heap;
                heap.release(h);
            }
            // The smallest limit at which the build succeeds (monotone: bisection).
            let (mut lo, mut hi) = (0u64, need * 4 + 4096);
            while lo + 1 < hi {
                let mid = lo + (hi - lo) / 2;
                if let Some((mut heap, h)) = build(&fx, set, mid) {
                    heap.release(h);
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            let floor = hi;
            for &key in &fx.last {
                for larger_index in [false, true] {
                    let top = floor + need * 3 + 1024;
                    for refuse in [&[][..], &[0], &[1], &[4]] {
                        let stride = if refuse.is_empty() {
                            plain_stride
                        } else {
                            refuse_stride
                        };
                        let mut b = floor;
                        while b <= top {
                            let reference =
                                measure(&fx, set, Path::Generic, key, b, refuse, larger_index)
                                    .expect("the build fits above the floor");
                            for &p in &paths[1..] {
                                let got = measure(&fx, set, p, key, b, refuse, larger_index)
                                    .expect("fits");
                                assert_eq!(
                                    got, reference,
                                    "{} set {set} key {key} larger_index {larger_index} refuse {refuse:?} bytes {b}: {p:?} vs Generic",
                                    fx.name
                                );
                                points += 1;
                            }
                            for pl in &reference.1 {
                                *plans_seen
                                    .entry(format!("{pl:?}").split('(').next().unwrap().to_string())
                                    .or_default() += 1;
                            }
                            *results.entry(format!("{:?}", reference.0)).or_default() += 1;
                            injected_hits += u64::from(reference.3);
                            b += stride;
                        }
                    }
                }
            }
        }
    }
    assert!(points > 0);
    for p in ["Grow", "FallbackCompact", "Refuse", "Compact", "None"] {
        assert!(
            plans_seen.contains_key(p),
            "plan {p} reached: {plans_seen:?}"
        );
    }
    assert!(
        results.keys().any(|r| r.contains("ByteLimit"))
            && results.keys().any(|r| r.contains("Storage"))
    );
    assert!(injected_hits > 0);
}

/// The room-dependent plan sweep at a sampled byte stride (the sweep at every byte runs under `--ignored`).
#[test]
fn the_room_dependent_plan_agrees_on_every_insertion_path() {
    room_dependent_plan_sweep(16, 64);
}

/// The room-dependent plan sweep at every byte limit (every 8 bytes with an injected refusal): long; run on demand.
#[test]
#[ignore = "long: every byte limit of every fixture"]
fn the_room_dependent_plan_agrees_on_every_insertion_path_at_every_byte() {
    room_dependent_plan_sweep(1, 8);
}

/// Key work × steps: on a grid of step budgets × key-work limits around each measured insertion's needs, every
/// specialized path refuses with the same class as the generic `insert`, charges the same steps and leaves the same
/// table.
#[test]
fn the_step_by_key_work_grid_agrees_on_every_insertion_path() {
    let _multi = crate::rheap::NoCoverageCheck::new();
    let mut classes: BTreeMap<String, u64> = BTreeMap::new();
    for set in [false, true] {
        let paths: &[Path] = if set { &SET_PATHS } else { &MAP_PATHS };
        for fx in fixtures() {
            for &key in &fx.last {
                for steps_budget in 1..=6u64 {
                    for kw in 0..=8u64 {
                        let mut first: Option<(Result<bool, CollError>, u64, St)> = None;
                        for &p in paths {
                            let (mut heap, h) = build(&fx, set, u64::MAX).unwrap();
                            let l = Limits {
                                steps: crate::StepPolicy::finite(steps_budget).unwrap(),
                                max_key_work: kw,
                                ..Limits::default()
                            };
                            // The dispatch step is the base; the budget left for the operation is `steps_budget - 1`.
                            let mut st = 1u64;
                            let r = insert_via(&mut heap, &h, set, p, key, 7, &mut st, &l);
                            let s = state(&heap, &h, set);
                            heap.release(h);
                            let got = (r, st, s);
                            match &first {
                                None => first = Some(got),
                                Some(f) => assert_eq!(
                                    &got, f,
                                    "{} set {set} key {key} steps {steps_budget} kw {kw}: {p:?} vs Generic",
                                    fx.name
                                ),
                            }
                        }
                        *classes
                            .entry(format!("{:?}", first.unwrap().0))
                            .or_default() += 1;
                    }
                }
            }
        }
    }
    assert!(
        classes.keys().any(|c| c.contains("KeyWork"))
            && classes.keys().any(|c| c.contains("StepBudget"))
    );
}
