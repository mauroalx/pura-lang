//! Measurement workloads for the collection backend (ignored; run explicitly in release builds with
//! `--cfg pura_bench`, which compiles the test path counters out).
//!
//! Every workload follows one protocol:
//! - setup (untimed) builds the collection and an independent model of its contents from plain std types;
//! - the timed region is opened and closed through `perf stat --control` FIFOs named by `PURA_CTL` / `PURA_ACK`
//!   (without them the region is inert), and only the measured operations run inside it;
//! - `PURA_DRY=1` runs the same setup and region toggles with no operation inside (the toggle cost to subtract);
//! - after the region the result is checked against the model and printed as
//!   `RESULT got=<g> expect=<e> ops=<n> regions=<r> maint=<m>`; a mismatch panics (non-zero exit);
//! - `PURA_CORRUPT=1` deliberately changes the result, to prove that the harness rejects a wrong result.
//!
//! State-changing operations are measured at a fixed state: each region starts from the same collection (a fresh
//! verbatim clone, or the state restored outside the region), changes its size by at most `B` entries, and reports
//! how many regions included maintenance (compaction, growth, shrink).

use std::collections::HashMap;
use std::hint::black_box;
use std::io::{BufRead, BufReader, Write};

use super::keys::{KeyBudget, MAX_KEY_WORK};
use super::table::{self, Inserted, MapEntry};
use super::{list, Meter};
use crate::limits::Limits;
use crate::rheap::{Handle, Heap as RHeap, HeapLimits};
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}
fn ops() -> u64 {
    env_u64("PURA_OPS", 200_000)
}
fn size() -> u64 {
    env_u64("PURA_N", 1000)
}
fn dry() -> bool {
    std::env::var("PURA_DRY").is_ok()
}
fn corrupt() -> u64 {
    u64::from(std::env::var("PURA_CORRUPT").is_ok())
}
fn limits() -> Limits {
    if std::env::var("PURA_METERED").is_ok() {
        Limits {
            steps: crate::StepPolicy::finite(1 << 62).unwrap(),
            ..Limits::default()
        }
    } else {
        Limits::default()
    }
}
fn heap() -> Heap {
    RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes: u64::MAX,
    })
    .unwrap()
}
/// Batch size of the fixed-state workloads: the size moves between `n` and `n ± B`.
fn batch(n: u64) -> u64 {
    (n / 16).max(4).min(n.max(1))
}

/// The timed region, driven through perf's control FIFOs.
struct Region {
    io: Option<(std::fs::File, BufReader<std::fs::File>)>,
    regions: u64,
}
impl Region {
    fn new() -> Region {
        let io = match (std::env::var("PURA_CTL"), std::env::var("PURA_ACK")) {
            (Ok(c), Ok(a)) => {
                let ctl = std::fs::OpenOptions::new()
                    .write(true)
                    .open(c)
                    .expect("control FIFO");
                let ack = BufReader::new(std::fs::File::open(a).expect("ack FIFO"));
                Some((ctl, ack))
            }
            _ => None,
        };
        Region { io, regions: 0 }
    }
    fn cmd(&mut self, c: &[u8]) {
        if let Some((ctl, ack)) = &mut self.io {
            ctl.write_all(c).expect("control write");
            let mut s = String::new();
            ack.read_line(&mut s).expect("ack read");
            // perf writes "ack\n\0": the NUL of one acknowledgement precedes the next line.
            assert_eq!(
                s.trim_matches(|c: char| c == '\0' || c.is_whitespace()),
                "ack",
                "perf acknowledgement"
            );
        }
    }
    /// Opens the region; `h` escapes so no heap work is moved across the boundary.
    fn on(&mut self, h: &mut Heap) {
        black_box(h);
        self.regions += 1;
        self.cmd(b"enable\n");
    }
    fn off(&mut self, h: &mut Heap, got: u64) {
        black_box(got);
        black_box(h);
        self.cmd(b"disable\n");
    }
}

fn report(r: &Region, got: u64, expect: u64, ops: u64, maint: u64) {
    let got = got.wrapping_add(corrupt());
    println!(
        "RESULT got={got} expect={expect} ops={ops} regions={} maint={maint}",
        r.regions
    );
    assert_eq!(got, expect, "workload result differs from the model");
}

/// A pseudo-random permutation of `0..n` (2654435761 is prime, larger than every `n` used).
fn mix(i: u64, n: u64) -> u64 {
    i.wrapping_mul(2654435761) % n.max(1)
}
fn str_key(h: &mut Heap, i: u64) -> Value {
    let s = format!("key-{i:011}"); // 15 bytes
    let r = h.reserve(s.len() as u64).unwrap();
    Value::Obj(h.alloc(r, HObj::Str(s.as_str().into())).unwrap())
}
/// Key kinds: `Int`; `String` `key-%011d` (sequential digits after a shared prefix); `String` of 16 hex digits of a
/// bijective hash of `k` (heterogeneous prefixes).
#[derive(Clone, Copy)]
enum Keys {
    Int,
    Seq,
    Hashed,
}
fn key(h: &mut Heap, kind: Keys, k: u64) -> Value {
    match kind {
        Keys::Int => Value::Int(k as i64),
        Keys::Seq => str_key(h, k),
        Keys::Hashed => {
            let s = format!("{:016x}", k.wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let r = h.reserve(s.len() as u64).unwrap();
            Value::Obj(h.alloc(r, HObj::Str(s.as_str().into())).unwrap())
        }
    }
}
fn kb() -> KeyBudget {
    KeyBudget::new(MAX_KEY_WORK)
}

/// A map (or set) of `n` keys `stride·mix(i, n)`, value `i`; returns it and the model `key → value`.
fn build<E: table::Kind>(
    h: &mut Heap,
    n: u64,
    kind: Keys,
    stride: u64,
    l: &Limits,
) -> (Handle, HashMap<u64, i64>) {
    let mut st = 0u64;
    let m = table::new::<E>(h, 0, &mut Meter::start(&mut st, l).unwrap()).unwrap();
    let mut model = HashMap::new();
    for i in 0..n {
        let k = stride * mix(i, n);
        let v = if E::IS_MAP {
            Value::Int(i as i64)
        } else {
            Value::Unit
        };
        let kv = key(h, kind, k);
        table::insert::<E>(
            h,
            &m,
            kv,
            v,
            &mut kb(),
            &mut Meter::start(&mut st, l).unwrap(),
            None,
        )
        .map_err(|e| e.0)
        .unwrap();
        model.insert(k, i as i64);
    }
    (m, model)
}

// ---- keyed lookups (fixed state) --------------------------------------------------------------------------------

fn lookup<E: table::Kind>(kind: Keys, hit: bool) {
    let (mut h, l) = (heap(), limits());
    let n = size();
    let (m, model) = build::<E>(&mut h, n, kind, 2, &l);
    // 4096 probe keys: present keys are even, absent ones odd.
    let probes: Vec<(Value, u64)> = (0..4096u64)
        .map(|j| {
            let k = 2 * mix(j * 7 + 3, n) + u64::from(!hit);
            (key(&mut h, kind, k), k)
        })
        .collect();
    let total = if dry() { 0 } else { ops() };
    let mut st = 0u64;
    let mut r = Region::new();
    let mut got = 0u64;
    r.on(&mut h);
    for i in 0..total {
        let (k, _) = &probes[(i % 4096) as usize];
        let mut me = Meter::start(&mut st, &l).unwrap();
        if E::IS_MAP {
            if let Some(Value::Int(x)) = table::get(&mut h, &m, k, &mut kb(), &mut me).unwrap() {
                got = got.wrapping_add(x as u64 + 1);
            }
        } else if table::contains::<E>(&h, &m, k, &mut kb(), &mut me).unwrap() {
            got += 1;
        }
    }
    r.off(&mut h, got);
    let expect = (0..total).fold(0u64, |a, i| {
        let k = probes[(i % 4096) as usize].1;
        match model.get(&k) {
            Some(&v) if E::IS_MAP => a.wrapping_add(v as u64 + 1),
            Some(_) => a + 1,
            None => a,
        }
    });
    report(&r, got, expect, total, 0);
    for (k, _) in probes {
        k.release(&mut h);
    }
}

#[test]
#[ignore]
fn bench_map_get_int_hit() {
    lookup::<MapEntry>(Keys::Int, true);
}
#[test]
#[ignore]
fn bench_map_get_int_miss() {
    lookup::<MapEntry>(Keys::Int, false);
}
#[test]
#[ignore]
fn bench_map_get_str_hit() {
    lookup::<MapEntry>(Keys::Seq, true);
}
#[test]
#[ignore]
fn bench_map_get_str_miss() {
    lookup::<MapEntry>(Keys::Seq, false);
}
#[test]
#[ignore]
fn bench_map_get_hstr_hit() {
    lookup::<MapEntry>(Keys::Hashed, true);
}
#[test]
#[ignore]
fn bench_map_get_hstr_miss() {
    lookup::<MapEntry>(Keys::Hashed, false);
}
#[test]
#[ignore]
fn bench_set_contains_hstr_hit() {
    lookup::<Value>(Keys::Hashed, true);
}
#[test]
#[ignore]
fn bench_set_contains_hstr_miss() {
    lookup::<Value>(Keys::Hashed, false);
}
#[test]
#[ignore]
fn bench_set_contains_int_hit() {
    lookup::<Value>(Keys::Int, true);
}
#[test]
#[ignore]
fn bench_set_contains_int_miss() {
    lookup::<Value>(Keys::Int, false);
}
#[test]
#[ignore]
fn bench_set_contains_str_hit() {
    lookup::<Value>(Keys::Seq, true);
}
#[test]
#[ignore]
fn bench_set_contains_str_miss() {
    lookup::<Value>(Keys::Seq, false);
}

/// Checks every model key against the collection (outside any region); returns the number of matches.
fn verify<E: table::Kind>(h: &mut Heap, m: &Handle, model: &HashMap<u64, i64>, l: &Limits) -> u64 {
    let mut st = 0u64;
    let mut ok = 0u64;
    for (&k, &v) in model {
        let kv = Value::Int(k as i64);
        let mut me = Meter::start(&mut st, l).unwrap();
        let found = if E::IS_MAP {
            table::get(h, m, &kv, &mut kb(), &mut me).unwrap() == Some(Value::Int(v))
        } else {
            table::contains::<E>(h, m, &kv, &mut kb(), &mut me).unwrap()
        };
        ok += u64::from(found);
    }
    ok
}

// ---- insertion: fixed state (no growth) and amortized fill (growth included) -----------------------------------

/// Each region inserts `B` absent keys into a map of `n`; outside the region they are removed again in reverse order
/// (each is then the last entry, so the table returns to `n` entries with no hole). One untimed warm-up round first,
/// so the capacity is already there.
fn insert_steady<E: table::Kind>() {
    let (mut h, l) = (heap(), limits());
    let n = size();
    let b = batch(n);
    let (m, model) = build::<E>(&mut h, n, Keys::Int, 2, &l);
    let rounds = ops().div_ceil(b);
    let mut st = 0u64;
    let mut r = Region::new();
    let (mut got, mut maint) = (0u64, 0u64);
    for round in 0..=rounds {
        let keys: Vec<u64> = (0..b).map(|j| 2 * mix(round * b + j, n) + 1).collect();
        let cap = table::body::<E>(&h, &m).unwrap().cap();
        let timed = round > 0;
        if timed {
            r.on(&mut h);
        }
        if !(timed && dry()) {
            for &k in &keys {
                let v = if E::IS_MAP {
                    Value::Int(-1)
                } else {
                    Value::Unit
                };
                let mut me = Meter::start(&mut st, &l).unwrap();
                match table::insert::<E>(
                    &mut h,
                    &m,
                    Value::Int(k as i64),
                    v,
                    &mut kb(),
                    &mut me,
                    None,
                ) {
                    Ok((Inserted::New, _)) => got += u64::from(timed),
                    _ => panic!("insert refused"),
                }
            }
        }
        if timed {
            r.off(&mut h, got);
            maint += u64::from(table::body::<E>(&h, &m).unwrap().cap() != cap);
        }
        if !(timed && dry()) {
            for &k in keys.iter().rev() {
                let mut me = Meter::start(&mut st, &l).unwrap();
                let (old, _) =
                    table::remove::<E>(&mut h, &m, &Value::Int(k as i64), &mut kb(), &mut me, None)
                        .unwrap();
                assert!(old.is_some() || !E::IS_MAP);
            }
        }
        let t = table::body::<E>(&h, &m).unwrap();
        assert_eq!((t.len(), t.holes()), (n, 0), "state restored");
    }
    let total = if dry() { 0 } else { rounds * b };
    let ok = verify::<E>(&mut h, &m, &model, &l);
    report(&r, got + ok, total + n, total, maint);
}

#[test]
#[ignore]
fn bench_map_insert_steady() {
    insert_steady::<MapEntry>();
}
#[test]
#[ignore]
fn bench_set_insert_steady() {
    insert_steady::<Value>();
}

/// One region: `n` insertions into an empty map, every growth included (amortized cost).
#[test]
#[ignore]
fn bench_map_insert_fill() {
    let (mut h, l) = (heap(), limits());
    let n = size();
    let mut st = 0u64;
    let reps = ops().div_ceil(n).max(1);
    let mut r = Region::new();
    let (mut got, mut expect) = (0u64, 0u64);
    for _ in 0..reps {
        let m = table::new::<MapEntry>(&mut h, 0, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
        r.on(&mut h);
        if !dry() {
            for i in 0..n {
                let mut me = Meter::start(&mut st, &l).unwrap();
                let k = Value::Int(mix(i, n) as i64);
                table::insert::<MapEntry>(
                    &mut h,
                    &m,
                    k,
                    Value::Int(i as i64),
                    &mut kb(),
                    &mut me,
                    None,
                )
                .map_err(|e| e.0)
                .unwrap();
            }
        }
        r.off(&mut h, 0);
        if !dry() {
            let model: HashMap<u64, i64> = (0..n).map(|i| (mix(i, n), i as i64)).collect();
            got += verify::<MapEntry>(&mut h, &m, &model, &l);
            expect += n;
        }
        h.release(m);
    }
    report(&r, got, expect, if dry() { 0 } else { reps * n }, 0);
}

// ---- removal: fixed state (fresh verbatim clone per region) ------------------------------------------------------

fn remove_steady<E: table::Kind>() {
    let (mut h, l) = (heap(), limits());
    let n = size();
    let b = batch(n);
    let (m, model) = build::<E>(&mut h, n, Keys::Int, 1, &l);
    let rounds = ops().div_ceil(b);
    let mut st = 0u64;
    let mut r = Region::new();
    let (mut got, mut expect, mut maint) = (0u64, 0u64, 0u64);
    for round in 0..rounds {
        let c = table::clone::<E>(&mut h, &m, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
        let keys: Vec<u64> = (0..b).map(|j| mix(round * b + j, n)).collect();
        let cap = table::body::<E>(&h, &c).unwrap().cap();
        r.on(&mut h);
        if !dry() {
            for &k in &keys {
                let mut me = Meter::start(&mut st, &l).unwrap();
                let (old, _) =
                    table::remove::<E>(&mut h, &c, &Value::Int(k as i64), &mut kb(), &mut me, None)
                        .unwrap();
                // A map returns the removed value; a set returns `Some(Unit)` for a present key.
                match old {
                    Some(Value::Int(v)) if E::IS_MAP => got = got.wrapping_add(v as u64 + 1),
                    Some(Value::Unit) if !E::IS_MAP => got += 1,
                    other => panic!("unexpected removal result {other:?}"),
                }
            }
        }
        r.off(&mut h, got);
        if !dry() {
            for &k in &keys {
                let v = model[&k];
                expect = if E::IS_MAP {
                    expect.wrapping_add(v as u64 + 1)
                } else {
                    expect + 1
                };
            }
            let t = table::body::<E>(&h, &c).unwrap();
            // Maintenance = a resize (a trailing removal only truncates; compaction cannot fire below n/16 holes).
            maint += u64::from(t.cap() != cap);
            assert_eq!(t.live(), n - b);
        }
        h.release(c);
    }
    report(&r, got, expect, if dry() { 0 } else { rounds * b }, maint);
}

#[test]
#[ignore]
fn bench_map_remove_steady() {
    remove_steady::<MapEntry>();
}
#[test]
#[ignore]
fn bench_set_remove_steady() {
    remove_steady::<Value>();
}

/// Churn at size `n`: each operation pair removes a present key and inserts a new one; holes accumulate and the
/// compactions they trigger are included (amortized maintenance). One region.
#[test]
#[ignore]
fn bench_map_churn() {
    let (mut h, l) = (heap(), limits());
    let n = size();
    let (m, mut model) = build::<MapEntry>(&mut h, n, Keys::Int, 1, &l);
    let mut order: std::collections::VecDeque<u64> = (0..n).map(|i| mix(i, n)).collect();
    let total = if dry() { 0 } else { ops() };
    // Removal keys and new keys, decided outside the region (FIFO order of insertion).
    let mut plan = Vec::with_capacity(total as usize);
    for j in 0..total {
        let old = order.pop_front().unwrap();
        let new = n + j;
        order.push_back(new);
        plan.push((old, new));
    }
    let holes0 = table::body::<MapEntry>(&h, &m).unwrap().holes();
    let mut st = 0u64;
    let mut r = Region::new();
    let mut got = 0u64;
    let mut maint = 0u64;
    r.on(&mut h);
    let mut last = holes0;
    for &(old, new) in &plan {
        let mut me = Meter::start(&mut st, &l).unwrap();
        if let (Some(Value::Int(v)), _) = table::remove::<MapEntry>(
            &mut h,
            &m,
            &Value::Int(old as i64),
            &mut kb(),
            &mut me,
            None,
        )
        .unwrap()
        {
            got = got.wrapping_add(v as u64 + 1);
        }
        let mut me = Meter::start(&mut st, &l).unwrap();
        table::insert::<MapEntry>(
            &mut h,
            &m,
            Value::Int(new as i64),
            Value::Int(new as i64),
            &mut kb(),
            &mut me,
            None,
        )
        .map_err(|e| e.0)
        .unwrap();
        let holes = table::body::<MapEntry>(&h, &m).unwrap().holes();
        maint += u64::from(holes < last);
        last = holes;
    }
    r.off(&mut h, got);
    let mut expect = 0u64;
    for &(old, new) in &plan {
        expect = expect.wrapping_add(model.remove(&old).unwrap() as u64 + 1);
        model.insert(new, new as i64);
    }
    let ok = verify::<MapEntry>(&mut h, &m, &model, &l);
    report(&r, got + ok, expect + n, total, maint);
}

/// The latency of single maintenance operations at size `n`: the removal that triggers a compaction and the insertion
/// that triggers a growth (one region each; `regions` = 2).
#[test]
#[ignore]
fn bench_map_maintenance_latency() {
    let (mut h, l) = (heap(), limits());
    let n = size();
    let (m, _) = build::<MapEntry>(&mut h, n, Keys::Int, 1, &l);
    let mut st = 0u64;
    let mut r = Region::new();
    // Remove keys until the next removal compacts (holes would exceed live + K0).
    let mut i = 0u64;
    loop {
        let t = table::body::<MapEntry>(&h, &m).unwrap();
        if t.holes() + 1 > (t.live() - 1) + table::K0 {
            break;
        }
        let mut me = Meter::start(&mut st, &l).unwrap();
        let k = Value::Int(mix(i, n) as i64);
        table::remove::<MapEntry>(&mut h, &m, &k, &mut kb(), &mut me, None).unwrap();
        i += 1;
    }
    let holes = table::body::<MapEntry>(&h, &m).unwrap().holes();
    let k = Value::Int(mix(i, n) as i64);
    r.on(&mut h);
    if !dry() {
        let mut me = Meter::start(&mut st, &l).unwrap();
        table::remove::<MapEntry>(&mut h, &m, &k, &mut kb(), &mut me, None).unwrap();
    }
    r.off(&mut h, 0);
    let compacted = u64::from(table::body::<MapEntry>(&h, &m).unwrap().holes() < holes);
    // Insert until full, then measure the insertion that grows.
    let mut next = n;
    loop {
        let t = table::body::<MapEntry>(&h, &m).unwrap();
        if t.len() == t.cap() {
            break;
        }
        let mut me = Meter::start(&mut st, &l).unwrap();
        table::insert::<MapEntry>(
            &mut h,
            &m,
            Value::Int(next as i64),
            Value::Unit,
            &mut kb(),
            &mut me,
            None,
        )
        .map_err(|e| e.0)
        .unwrap();
        next += 1;
    }
    let cap = table::body::<MapEntry>(&h, &m).unwrap().cap();
    r.on(&mut h);
    if !dry() {
        let mut me = Meter::start(&mut st, &l).unwrap();
        table::insert::<MapEntry>(
            &mut h,
            &m,
            Value::Int(next as i64),
            Value::Unit,
            &mut kb(),
            &mut me,
            None,
        )
        .map_err(|e| e.0)
        .unwrap();
    }
    r.off(&mut h, 0);
    let grew = u64::from(table::body::<MapEntry>(&h, &m).unwrap().cap() > cap);
    let want = if dry() { 0 } else { 2 };
    report(
        &r,
        compacted + grew,
        want,
        if dry() { 0 } else { 1 },
        compacted + grew,
    );
}

// ---- iteration ---------------------------------------------------------------------------------------------------

fn iter_step<E: table::Kind>() {
    let (mut h, l) = (heap(), limits());
    let n = size();
    let (m, _) = build::<E>(&mut h, n, Keys::Int, 1, &l);
    let g = table::body::<E>(&h, &m).unwrap().generation();
    let total = if dry() { 0 } else { ops() };
    let mut r = Region::new();
    let (mut pos, mut got) = (0u64, 0u64);
    r.on(&mut h);
    for _ in 0..total {
        match table::iter_next::<E>(&h, &m, pos, g).unwrap() {
            Some(q) => {
                got = got.wrapping_add(q + 1);
                pos = q + 1;
            }
            None => pos = 0,
        }
    }
    r.off(&mut h, got);
    // Model: positions 0..n then one end-of-iteration step, repeated.
    let mut expect = 0u64;
    let mut p = 0u64;
    for _ in 0..total {
        if p < n {
            expect = expect.wrapping_add(p + 1);
            p += 1;
        } else {
            p = 0;
        }
    }
    report(&r, got, expect, total, 0);
}

#[test]
#[ignore]
fn bench_map_iter_step() {
    iter_step::<MapEntry>();
}
#[test]
#[ignore]
fn bench_set_iter_step() {
    iter_step::<Value>();
}

// ---- List --------------------------------------------------------------------------------------------------------

fn int_list(h: &mut Heap, n: u64) -> (Handle, Vec<i64>) {
    let (mut st, l) = (0u64, Limits::default());
    let li = list::new(h, n, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    let model: Vec<i64> = (0..n).map(|i| (i * 3 + 1) as i64).collect();
    for &x in &model {
        list::push(
            h,
            &li,
            Value::Int(x),
            &mut Meter::start(&mut st, &l).unwrap(),
        )
        .map_err(|e| e.0)
        .unwrap();
    }
    (li, model)
}

/// Index reads of `Int` elements at pseudo-random positions.
#[test]
#[ignore]
fn bench_list_get_int() {
    let mut h = heap();
    let n = size();
    let (li, model) = int_list(&mut h, n);
    let total = if dry() { 0 } else { ops() };
    let mut r = Region::new();
    let mut got = 0u64;
    r.on(&mut h);
    for i in 0..total {
        if let Value::Int(x) = list::get(&mut h, &li, mix(i, n)).unwrap() {
            got = got.wrapping_add(x as u64);
        }
    }
    r.off(&mut h, got);
    let expect = (0..total).fold(0u64, |a, i| {
        a.wrapping_add(model[mix(i, n) as usize] as u64)
    });
    report(&r, got, expect, total, 0);
}

/// Sequential index reads (the iteration step of a List).
#[test]
#[ignore]
fn bench_list_iter_step() {
    let mut h = heap();
    let n = size();
    let (li, model) = int_list(&mut h, n);
    let total = if dry() { 0 } else { ops() };
    let mut r = Region::new();
    let mut got = 0u64;
    r.on(&mut h);
    for i in 0..total {
        if let Value::Int(x) = list::get(&mut h, &li, i % n).unwrap() {
            got = got.wrapping_add(x as u64);
        }
    }
    r.off(&mut h, got);
    let expect = (0..total).fold(0u64, |a, i| a.wrapping_add(model[(i % n) as usize] as u64));
    report(&r, got, expect, total, 0);
}

/// Index reads of heap elements: each read duplicates the element and the previous one read is released (as a
/// register holding the result would be overwritten).
#[test]
#[ignore]
fn bench_list_get_heap() {
    let mut h = heap();
    let n = size();
    let (mut st, l) = (0u64, Limits::default());
    let li = list::new(&mut h, n, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
    let mut model = Vec::new();
    for i in 0..n {
        let s = str_key(&mut h, i);
        if let Value::Obj(o) = &s {
            model.push(o.clone_for_test());
        }
        list::push(&mut h, &li, s, &mut Meter::start(&mut st, &l).unwrap())
            .map_err(|e| e.0)
            .unwrap();
    }
    let (live, bytes) = (h.live(), h.bytes());
    let total = if dry() { 0 } else { ops() };
    let mut r = Region::new();
    let mut got = 0u64;
    let mut held = Value::Unit;
    r.on(&mut h);
    for i in 0..total {
        let v = list::get(&mut h, &li, mix(i, n)).unwrap();
        if let Value::Obj(o) = &v {
            got += u64::from(o.same_object(&model[mix(i, n) as usize]));
        }
        std::mem::replace(&mut held, v).release(&mut h);
    }
    r.off(&mut h, got);
    held.release(&mut h);
    assert_eq!(
        (h.live(), h.bytes()),
        (live, bytes),
        "every duplicate released"
    );
    report(&r, got, total, total, 0);
    std::mem::forget(model);
}

/// Index writes of `Int` elements at pseudo-random positions; afterwards the whole list is compared with the model.
#[test]
#[ignore]
fn bench_list_set() {
    let mut h = heap();
    let n = size();
    let (li, mut model) = int_list(&mut h, n);
    let total = if dry() { 0 } else { ops() };
    let mut r = Region::new();
    r.on(&mut h);
    for i in 0..total {
        list::set(&mut h, &li, mix(i, n), Value::Int(i as i64))
            .map_err(|e| e.0)
            .unwrap();
    }
    r.off(&mut h, 0);
    for i in 0..total {
        model[mix(i, n) as usize] = i as i64;
    }
    let digest = |xs: &mut dyn Iterator<Item = i64>| {
        xs.enumerate().fold(0u64, |a, (j, x)| {
            a.wrapping_add((x as u64).wrapping_mul(j as u64 + 1))
        })
    };
    let got = digest(
        &mut (0..n).map(|j| match list::get(&mut h, &li, j).unwrap() {
            Value::Int(x) => x,
            _ => i64::MIN,
        }),
    );
    let expect = digest(&mut model.iter().copied());
    report(&r, got, expect, total, 0);
}

/// `n` pushes into an empty list, growth included (amortized); repeated to reach `PURA_OPS`.
#[test]
#[ignore]
fn bench_list_push_fill() {
    let (mut h, l) = (heap(), limits());
    let n = size();
    let reps = ops().div_ceil(n).max(1);
    let mut r = Region::new();
    let (mut got, mut expect) = (0u64, 0u64);
    let mut st = 0u64;
    for _ in 0..reps {
        let li = list::new(&mut h, 0, &mut Meter::start(&mut st, &l).unwrap()).unwrap();
        r.on(&mut h);
        if !dry() {
            for i in 0..n {
                list::push(
                    &mut h,
                    &li,
                    Value::Int(i as i64),
                    &mut Meter::start(&mut st, &l).unwrap(),
                )
                .map_err(|e| e.0)
                .unwrap();
            }
        }
        r.off(&mut h, 0);
        if !dry() {
            for j in 0..n {
                if list::get(&mut h, &li, j).unwrap() == Value::Int(j as i64) {
                    got += 1;
                }
            }
            expect += n;
        }
        h.release(li);
    }
    report(&r, got, expect, if dry() { 0 } else { reps * n }, 0);
}

/// `len` and `is_empty` through opaque references, so neither the handle nor the heap can be hoisted out of the loop.
fn list_len_like(empty: bool) {
    let mut h = heap();
    let n = size();
    let (li, _) = int_list(&mut h, n);
    let total = if dry() { 0 } else { ops() };
    let mut r = Region::new();
    let mut got = 0u64;
    r.on(&mut h);
    for _ in 0..total {
        if empty {
            got += u64::from(!list::is_empty(black_box(&h), black_box(&li)).unwrap());
        } else {
            got = got.wrapping_add(list::len(black_box(&h), black_box(&li)).unwrap());
        }
    }
    r.off(&mut h, got);
    let expect = if empty { total } else { total * n };
    report(&r, got, expect, total, 0);
}

#[test]
#[ignore]
fn bench_list_len() {
    list_len_like(false);
}
#[test]
#[ignore]
fn bench_list_is_empty() {
    list_len_like(true);
}
