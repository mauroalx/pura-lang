//! A failed in-place direct → hash conversion is reachable with real keys under a byte limit, and leaves a valid table.
//!
//! A growth admitted for its slots but not for its larger index keeps the current index (the index is best effort), so
//! a direct table can hold more live keys than the capacity its exponent would choose. Then the hash layout of that
//! exponent may not fit the keys whose homes crowd one interval: an out-of-range key tries the conversion, the
//! conversion does not fit, the index stays direct (marked, so later out-of-range keys do not retry it) and the key goes
//! to the overflow tree. The state is reached here at exponent 11 with the keys of `[0, idx_positions(11))` whose homes
//! lie in the interval with the largest `count - span` (bounded to `2^11` keys), checked for membership, absence,
//! accounting, the byte limit and the fallback, and compared with the unlimited run, which never reaches it.
use super::keys::{KeyBudget, MAX_KEY_WORK};
use super::table::{self, hash_int, idx_bits, idx_positions, MapEntry, WINDOW};
use super::{CollError, Meter};
use crate::limits::Limits;
use crate::rheap::{Handle, Heap as RHeap, HeapLimits};
use crate::value::{HObj, Value};

type Heap = RHeap<HObj>;

fn heap_with(max_bytes: u64) -> Heap {
    RHeap::new(HeapLimits {
        max_objects: u32::MAX,
        max_bytes,
    })
    .expect("heap")
}

fn new_map(h: &mut Heap) -> Handle {
    let (mut st, l) = (0u64, Limits::default());
    table::new::<MapEntry>(h, 0, &mut Meter::start(&mut st, &l).expect("meter")).expect("map")
}

fn ins(h: &mut Heap, m: &Handle, k: i64) -> Result<(), CollError> {
    let (mut st, l) = (0u64, Limits::default());
    let mut me = Meter::start(&mut st, &l).expect("meter");
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    match table::insert::<MapEntry>(h, m, Value::Int(k), Value::Int(k), &mut kb, &mut me, None) {
        Ok(_) => Ok(()),
        Err((e, k, v)) => {
            k.release(h);
            v.release(h);
            Err(e)
        }
    }
}

fn rm(h: &mut Heap, m: &Handle, k: i64) -> bool {
    let (mut st, l) = (0u64, Limits::default());
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    let mut me = Meter::start(&mut st, &l).expect("meter");
    let (v, res) =
        table::remove::<MapEntry>(h, m, &Value::Int(k), &mut kb, &mut me, None).expect("removal");
    if let Some(r) = res {
        h.unreserve(r);
    }
    v.map(|v| v.release(h)).is_some()
}

fn get(h: &mut Heap, m: &Handle, k: i64) -> Option<i64> {
    let (mut st, l) = (0u64, Limits::default());
    let mut kb = KeyBudget::new(MAX_KEY_WORK);
    match table::get(
        h,
        m,
        &Value::Int(k),
        &mut kb,
        &mut Meter::start(&mut st, &l).expect("meter"),
    )
    .expect("lookup")
    {
        Some(Value::Int(v)) => Some(v),
        Some(other) => panic!("an Int value, got {other:?}"),
        None => None,
    }
}

fn body<'h>(h: &'h Heap, m: &Handle) -> &'h table::Table<MapEntry> {
    table::body::<MapEntry>(h, m).expect("a map")
}

/// Inserts `keys` in order under a heap of `limit` bytes; `None` if an insertion is refused.
fn build(keys: &[i64], limit: u64) -> Option<(Heap, Handle)> {
    let mut h = heap_with(limit);
    let m = new_map(&mut h);
    for &k in keys {
        if ins(&mut h, &m, k).is_err() {
            h.release(m);
            return None;
        }
    }
    Some((h, m))
}

/// Runs one insertion of `k`; returns (conversions tried, conversions made).
fn insert_counting(h: &mut Heap, m: &Handle, k: i64) -> (u64, u64) {
    table::TO_HASH_INDEX_TRIED.with(|c| c.set(0));
    table::TO_HASH_INDEX.with(|c| c.set(0));
    ins(h, m, k).expect("the insertion fits");
    (
        table::TO_HASH_INDEX_TRIED.with(std::cell::Cell::get),
        table::TO_HASH_INDEX.with(std::cell::Cell::get),
    )
}

#[test]
fn a_failed_direct_to_hash_conversion_is_reachable_and_leaves_a_valid_table() {
    const B: u8 = 11;
    let n = idx_positions(B) as i64;
    let home = |k: i64| (hash_int(k) >> (64 - u32::from(B))) as usize;
    let mut cnt = vec![0i64; 1 << B];
    for k in 0..n {
        cnt[home(k)] += 1;
    }
    // The home interval maximizing `count - span`, holding at most `2^B` keys.
    let (mut best, mut arg) = (i64::MIN, (0usize, 0usize));
    for a in 0..cnt.len() {
        let mut s = 0i64;
        for (c, x) in cnt.iter().enumerate().skip(a) {
            s += x;
            if s > 1 << B {
                break;
            }
            if s - (c - a) as i64 > best {
                best = s - (c - a) as i64;
                arg = (a, c);
            }
        }
    }
    let keys: Vec<i64> = (0..n)
        .filter(|&k| (arg.0..=arg.1).contains(&home(k)))
        .collect();
    assert!(
        best > WINDOW as i64,
        "the interval overfills the probe window: {best}"
    );
    assert!(keys.len() <= 1 << B);
    let out = 1_000_000i64;
    assert!(out >= n, "an out-of-range key");

    // Unlimited (the control): every growth installs its index, the exponent follows the capacity, and the
    // out-of-range key never meets a failed conversion.
    let (mut h, m) = build(&keys, u64::MAX).expect("builds unlimited");
    {
        let t = body(&h, &m);
        assert!(
            t.index_bits() >= idx_bits(t.cap()),
            "unlimited: the exponent follows the capacity"
        );
    }
    let (tried, made) = insert_counting(&mut h, &m, out);
    assert_eq!(tried, made, "unlimited: no failed conversion");
    assert_eq!(body(&h, &m).check(&h), Ok(()));
    h.release(m);

    // The insertion at which the unlimited run raises the exponent past `B`, and its bytes before and after.
    let mut h0 = heap_with(u64::MAX);
    let m0 = new_map(&mut h0);
    let mut cross = None;
    for (i, &k) in keys.iter().enumerate() {
        let (before, bytes_before) = (body(&h0, &m0).index_bits(), h0.bytes());
        ins(&mut h0, &m0, k).expect("unlimited");
        if before == B && body(&h0, &m0).index_bits() > B {
            cross = Some((i, bytes_before, h0.bytes()));
        }
    }
    h0.release(m0);
    let (_, lo, hi) = cross.expect("the unlimited run crosses exponent 11");

    // The smallest byte limit (in steps of 256 from the crossing growth's own need) where the out-of-range key tries
    // the conversion and the conversion does not fit.
    let mut lim = lo;
    let reached = loop {
        assert!(
            lim <= hi + 4 * (hi - lo),
            "no failed conversion up to {lim} bytes"
        );
        if let Some((mut h, m)) = build(&keys, lim) {
            let (b, cap, direct) = {
                let t = body(&h, &m);
                (t.index_bits(), t.cap(), t.direct())
            };
            let (tried, made) = insert_counting(&mut h, &m, out);
            if tried == 1 && made == 0 {
                break (h, m, lim, b, cap, direct);
            }
            h.release(m);
        }
        lim += 256;
    };
    let (mut h, m, lim, b, cap, direct) = reached;
    // Before the out-of-range key: a direct index of exponent `B` kept by a growth whose larger index was refused.
    assert!(direct, "the index was direct");
    assert_eq!(b, B);
    assert!(
        b < idx_bits(cap),
        "the growth kept the smaller index: b {b}, cap {cap}"
    );
    // The fallback: the index stays direct with the same exponent, the key is in the overflow tree.
    {
        let t = body(&h, &m);
        assert!(t.direct(), "the index stays direct");
        assert_eq!(t.index_bits(), B);
        assert_eq!(
            t.overflow_len(),
            1,
            "the out-of-range key went to the overflow tree"
        );
        assert_eq!(t.check(&h), Ok(()), "a valid table");
    }
    // Accounting and the byte limit.
    assert!(h.accounting_holds(), "exact accounting");
    assert!(
        h.bytes() <= lim,
        "within the byte limit: {} > {lim}",
        h.bytes()
    );
    // Membership and absence.
    for &k in keys.iter().chain(std::iter::once(&out)) {
        assert_eq!(get(&mut h, &m, k), Some(k), "key {k} found");
    }
    let absent_in_range = (0..n)
        .find(|k| !keys.contains(k))
        .expect("an in-range key not inserted");
    for k in [out + 1, absent_in_range, -1] {
        assert_eq!(get(&mut h, &m, k), None, "key {k} absent");
    }
    // No repeated attempt: a second out-of-range key does not retry the conversion and also goes to the tree.
    let (tried, made) = insert_counting(&mut h, &m, out + 2);
    assert_eq!(
        (tried, made),
        (0, 0),
        "the failed conversion is not retried"
    );
    {
        let t = body(&h, &m);
        assert!(t.direct());
        assert_eq!(t.overflow_len(), 2);
        assert_eq!(t.check(&h), Ok(()));
    }
    assert_eq!(get(&mut h, &m, out + 2), Some(out + 2));
    // Removals (the tree keys, then most of the direct keys, down to a shrink): still valid, membership exact.
    assert!(
        rm(&mut h, &m, out) && rm(&mut h, &m, out + 2),
        "the tree keys are removed"
    );
    assert_eq!(body(&h, &m).overflow_len(), 0);
    let keep = keys.len() / 8;
    for &k in &keys[keep..] {
        assert!(rm(&mut h, &m, k), "key {k} removed");
    }
    {
        let t = body(&h, &m);
        assert_eq!(t.live(), keep as u64);
        assert!(
            t.cap() < cap,
            "the removals shrank the table: cap {}",
            t.cap()
        );
        assert_eq!(t.check(&h), Ok(()), "valid after the shrink");
    }
    assert!(h.accounting_holds());
    for &k in &keys[..keep] {
        assert_eq!(get(&mut h, &m, k), Some(k));
    }
    for &k in &keys[keep..] {
        assert_eq!(get(&mut h, &m, k), None);
    }
    h.release(m);
    assert_eq!((h.live(), h.bytes()), (0, 0), "everything released");
}
