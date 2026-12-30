//! The dense in-place rebuild (a growth of a table without holes keeps every slot at its own position, so the
//! numbering, the node relabeling, the entry moves and the index remap are identities and are skipped) and the
//! one-check buffer fills it uses. Every state is checked with `Table::check` and exact accounting, and the whole raw
//! table state (entries, nodes, index, admitted capacities, owner words, root, holes, generation) after every operation
//! is compared with the same operation sequence run through the general relabeling path (`DENSE_REBUILD_OFF`).

use super::keys::{KeyBudget, MAX_KEY_WORK};
use super::table::{self, MapEntry, DENSE_REBUILDS, DENSE_REBUILD_OFF};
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
fn ins(h: &mut Heap, m: &Handle, k: Value, v: i64) {
    let (mut st, l) = (0u64, Limits::default());
    let mut me = Meter::start(&mut st, &l).unwrap();
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    if let Err((e, k, v)) =
        table::insert::<MapEntry>(h, m, k, Value::Int(v), &mut kb, &mut me, None)
    {
        k.release(h);
        v.release(h);
        panic!("insert: {e:?}");
    }
}
fn del(h: &mut Heap, m: &Handle, k: i64) -> bool {
    let (mut st, l) = (0u64, Limits::default());
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    let (old, _) = table::remove::<MapEntry>(
        h,
        m,
        &Value::Int(k),
        &mut kb,
        &mut Meter::start(&mut st, &l).unwrap(),
        None,
    )
    .unwrap();
    match old {
        Some(v) => {
            v.release(h);
            true
        }
        None => false,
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
fn body<'h>(h: &'h Heap, m: &Handle) -> &'h table::Table<MapEntry> {
    table::body::<MapEntry>(h, m).unwrap()
}

/// One operation of a scripted sequence: insert an `Int` key, remove an `Int` key.
#[derive(Clone, Copy)]
enum Op {
    Int(i64),
    Del(i64),
}

struct Seam(bool);
impl Drop for Seam {
    fn drop(&mut self) {
        DENSE_REBUILD_OFF.with(|c| c.set(self.0));
    }
}

/// Runs `ops` on a new map with the dense path on or off; returns a fingerprint of the raw table state after every
/// operation and the number of dense rebuilds. Every state is checked, every live key is found with its value against
/// an independent model, and the heap returns to zero bytes at the end.
fn run(ops: &[Op], dense_off: bool) -> (Vec<u64>, u64) {
    let _seam = Seam(DENSE_REBUILD_OFF.with(|c| c.replace(dense_off)));
    DENSE_REBUILDS.with(|c| c.set(0));
    let mut h = heap();
    let m = new_map(&mut h);
    let mut model: std::collections::BTreeMap<i64, i64> = std::collections::BTreeMap::new();
    let mut states = Vec::with_capacity(ops.len());
    for (i, op) in ops.iter().enumerate() {
        let v = i as i64;
        match *op {
            Op::Int(k) => {
                ins(&mut h, &m, Value::Int(k), v);
                model.insert(k, v);
            }
            Op::Del(k) => assert_eq!(del(&mut h, &m, k), model.remove(&k).is_some(), "remove {k}"),
        }
        body(&h, &m).check(&h).unwrap();
        assert!(h.accounting_holds(), "exact charges");
        // The raw state's fingerprint (a fixed-key hash of its full `Debug` rendering).
        let mut hs = std::collections::hash_map::DefaultHasher::new();
        std::hash::Hash::hash(&format!("{:?}", body(&h, &m)), &mut hs);
        states.push(std::hash::Hasher::finish(&hs));
    }
    for (k, v) in &model {
        assert_eq!(get(&mut h, &m, *k), Some(*v), "key {k}");
    }
    h.release(m);
    assert_eq!(h.bytes(), 0, "everything released");
    (states, DENSE_REBUILDS.with(std::cell::Cell::get))
}

/// The differential: the dense path leaves exactly the raw state the general relabeling path leaves, after every
/// operation, and the dense path is actually taken (counter) while the seam run never takes it.
fn same_as_general(name: &str, ops: &[Op]) -> u64 {
    let (a, na) = run(ops, false);
    let (b, nb) = run(ops, true);
    assert_eq!(nb, 0, "{name}: the seam run takes the general path only");
    assert!(na > 0, "{name}: the dense path is reached");
    for (i, (x, y)) in a.iter().zip(&b).enumerate() {
        assert_eq!(x, y, "{name}: raw state after operation {i}");
    }
    na
}

fn lcg(x: u64) -> u64 {
    (x.wrapping_mul(1_103_515_245).wrapping_add(12_345)) % 2_147_483_648
}

/// Hash mode: spread keys (the map workload's key distribution) with overwrites, growth through many rebuilds.
#[test]
fn dense_rebuild_matches_general_hash_mode() {
    let mut x = 1u64;
    let ops: Vec<Op> = (0..2_500)
        .map(|_| {
            x = lcg(x);
            Op::Int((x % 2_000_000) as i64)
        })
        .collect();
    let n = same_as_general("hash", &ops);
    assert!(n >= 6, "several dense growths ({n})");
}

/// Direct mode: keys `0..n` (the index enters the direct form and grows direct → direct), then a key outside the range
/// (conversion to the hash form), then more growth.
#[test]
fn dense_rebuild_matches_general_direct_mode() {
    let mut ops: Vec<Op> = (0..1_500).map(Op::Int).collect();
    ops.push(Op::Int(1_000_000_000));
    ops.extend((1_500..2_500).map(Op::Int));
    // The table was direct at some point of the run (independent of the counter under test).
    let _seam = Seam(DENSE_REBUILD_OFF.with(|c| c.replace(false)));
    let mut h = heap();
    let m = new_map(&mut h);
    let mut was_direct = false;
    for (i, k) in (0..1_500).enumerate() {
        ins(&mut h, &m, Value::Int(k), i as i64);
        was_direct |= body(&h, &m).direct();
    }
    assert!(was_direct, "keys 0..n enter the direct form");
    h.release(m);
    drop(_seam);
    same_as_general("direct", &ops);
}

/// `n` distinct `Int` keys whose 64-bit hashes (`k · 0x9E37_79B9_7F4A_7C15`) share their top 40 bits: one home at every
/// index size, so all but a window's worth of them live in the overflow tree.
fn colliding(n: u64) -> Vec<i64> {
    const MUL: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut inv = MUL;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(MUL.wrapping_mul(inv)));
    }
    assert_eq!(inv.wrapping_mul(MUL), 1);
    (0..n)
        .map(|j| ((0xAB_CDEFu64 << 24) | (j * 7919 % (1 << 24))).wrapping_mul(inv) as i64)
        .collect()
}

/// A non-empty overflow tree (colliding `Int` keys mixed with spread ones) while growing without holes: the root and
/// every tree link keep their slots.
#[test]
fn dense_rebuild_matches_general_with_overflow_tree() {
    let col = colliding(400);
    let mut ops = Vec::new();
    let mut x = 7u64;
    for i in 0..2_000usize {
        if i % 5 == 0 {
            ops.push(Op::Int(col[i / 5]));
        } else {
            x = lcg(x);
            ops.push(Op::Int((x % 50_000) as i64));
        }
    }
    // The overflow tree is in use (independent of the counter under test).
    let _seam = Seam(DENSE_REBUILD_OFF.with(|c| c.replace(false)));
    let mut h = heap();
    let m = new_map(&mut h);
    for (i, k) in ops.iter().enumerate() {
        let Op::Int(k) = *k else { unreachable!() };
        ins(&mut h, &m, Value::Int(k), i as i64);
    }
    assert!(
        body(&h, &m).overflow_len() > 300,
        "most colliding keys are in the tree"
    );
    h.release(m);
    drop(_seam);
    same_as_general("tree", &ops);
}

/// Removals between growths: growths with holes take the general path, growths after the holes are compacted away take
/// the dense path; both agree with the general-only run.
#[test]
fn rebuild_with_and_without_holes_matches_general() {
    let mut ops = Vec::new();
    for k in 0..1_500i64 {
        ops.push(Op::Int(k * 3));
        if k % 7 == 3 {
            ops.push(Op::Del((k - 2) * 3));
        }
    }
    same_as_general("holes", &ops);
}
