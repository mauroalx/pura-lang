//! `Heap::admit_transient(b)` against `Heap::reserve(b)` immediately followed by `Heap::unreserve`: twin heaps built by
//! the same operation sequence take one path each, and must agree on the result (including which refusal, in the
//! order object count → bytes → backing growth) and on every count, capacity and statistic afterwards. Covers the
//! limits at zero, one, exact and exact ± 1, a growth across the slot floor, and an injected growth failure at every
//! growth step.

use super::*;

struct T {
    bytes: u64,
}
impl Payload for T {
    fn charged_bytes(&self) -> u64 {
        self.bytes
    }
    fn release_children(self, _sink: &mut dyn FnMut(Handle)) {}
}

#[derive(Debug, PartialEq, Eq)]
struct State {
    live: u32,
    reserved: u32,
    bytes: u64,
    reserved_bytes: u64,
    covered: usize,
    slots_len: usize,
    slots_cap: usize,
    free_count: usize,
    floors_len: usize,
    fault: bool,
    stats: HeapStats,
}
fn state(h: &Heap<T>) -> State {
    State {
        live: h.live,
        reserved: h.reserved,
        bytes: h.bytes,
        reserved_bytes: h.reserved_bytes,
        covered: h.covered,
        slots_len: h.slots.len(),
        slots_cap: h.slots.capacity(),
        free_count: h.free_count,
        floors_len: h.floors.len(),
        fault: h.fault(),
        stats: h.stats(),
    }
}

/// Builds a heap with limits `(objects, bytes)`, then applies `ops`: `(true, b)` allocates an object of `b` bytes (if
/// admitted), `(false, i)` releases the `i`-th live object (if any); `pending` reservations of `pending_bytes` each
/// stay outstanding.
fn build(
    objects: u32,
    max_bytes: u64,
    ops: &[(bool, u64)],
    pending: usize,
    pending_bytes: u64,
) -> (Heap<T>, Vec<Handle>, Vec<Reservation>) {
    let mut h: Heap<T> = Heap::new(HeapLimits {
        max_objects: objects,
        max_bytes,
    })
    .unwrap();
    let mut live = vec![];
    for &(alloc, x) in ops {
        if alloc {
            if let Ok(r) = h.reserve(x) {
                live.push(h.alloc(r, T { bytes: x }).ok().unwrap());
            }
        } else if !live.is_empty() {
            let i = (x as usize) % live.len();
            h.release(live.swap_remove(i));
        }
    }
    let mut res = vec![];
    for _ in 0..pending {
        if let Ok(r) = h.reserve(pending_bytes) {
            res.push(r);
        }
    }
    (h, live, res)
}

fn finish(mut h: Heap<T>, live: Vec<Handle>, res: Vec<Reservation>) {
    for r in res {
        h.unreserve(r);
    }
    for o in live {
        h.release(o);
    }
    assert_eq!(h.live, 0);
    assert!(!h.fault());
}

/// One comparison: the same heap twice, `b` bytes, an optional injected growth failure step.
fn compare(
    objects: u32,
    max_bytes: u64,
    ops: &[(bool, u64)],
    pending: usize,
    pending_bytes: u64,
    b: u64,
    fail: Option<u8>,
) -> Result<(), HeapError> {
    let (mut a, la, ra) = build(objects, max_bytes, ops, pending, pending_bytes);
    let (mut t, lt, rt) = build(objects, max_bytes, ops, pending, pending_bytes);
    assert_eq!(state(&a), state(&t), "twins differ before the comparison");
    a.fail_growth_step = fail;
    t.fail_growth_step = fail;
    let ra_res = a.reserve(b).map(|r| a.unreserve(r));
    let rt_res = t.admit_transient(b);
    let ctx = format!("objects {objects} max_bytes {max_bytes} ops {} pending {pending}x{pending_bytes} b {b} fail {fail:?}", ops.len());
    assert_eq!(ra_res, rt_res, "result: {ctx}");
    assert_eq!(state(&a), state(&t), "state after: {ctx}");
    assert_eq!(
        a.fail_growth_step, t.fail_growth_step,
        "injection consumed alike: {ctx}"
    );
    finish(a, la, ra);
    finish(t, lt, rt);
    rt_res
}

fn lcg(x: &mut u64) -> u64 {
    *x = x
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *x >> 33
}

#[test]
fn admit_transient_equals_reserve_then_unreserve_at_every_limit_boundary() {
    let mut seen = std::collections::BTreeSet::new();
    // Object limit: exactly full, one below, with outstanding reservations; byte limit: exact, exact ± 1, overflow.
    for objects in [1u32, 2, 3, 300] {
        for max_bytes in [0u64, 1, 64, 1000, u64::MAX] {
            for n in [0usize, 1, 2, 255, 256, 257, 299] {
                for pending in [0usize, 1] {
                    let ops: Vec<(bool, u64)> = (0..n).map(|i| (true, (i % 3) as u64)).collect();
                    for b in [0u64, 1, 63, 64, 65, 999, 1000, 1001, u64::MAX] {
                        let r = compare(objects, max_bytes, &ops, pending, 1, b, None);
                        seen.insert(format!("{r:?}"));
                    }
                }
            }
        }
    }
    // Both refusals and the admission are exercised (the comparison is not vacuous).
    for k in ["Ok(())", "Err(ObjectLimit)", "Err(ByteLimit)"] {
        assert!(seen.contains(k), "outcome {k} never reached: {seen:?}");
    }
}

#[test]
fn object_limit_is_checked_before_the_byte_limit_on_both_paths() {
    // One object allowed, already live, and the bytes exceeded too: both report the object limit.
    let ops = [(true, 10u64)];
    assert_eq!(
        compare(1, 10, &ops, 0, 0, 5, None),
        Err(HeapError::ObjectLimit)
    );
}

#[test]
fn backing_growth_and_injected_growth_failure_agree_at_every_step() {
    let mut grew = false;
    for step in 0..4u8 {
        // Fill the backed capacity exactly so that the next admission must grow (the slot floor is crossed at 256).
        for n in [256usize, 512] {
            let (h, l, r) = build(1 << 20, u64::MAX, &vec![(true, 0); n], 0, 0);
            let must_grow = h.free_count + (h.covered - h.slots.len()) < 1;
            finish(h, l, r);
            let ops = vec![(true, 0u64); n];
            let r = compare(1 << 20, u64::MAX, &ops, 0, 0, 0, Some(step));
            if must_grow {
                grew = true;
                assert_eq!(r, Err(HeapError::Storage), "n {n} step {step}");
            }
            // Without injection, the growth succeeds alike.
            assert_eq!(compare(1 << 20, u64::MAX, &ops, 0, 0, 0, None), Ok(()));
        }
    }
    assert!(
        grew,
        "no scenario needed backing growth (the growth path was not reached)"
    );
}

#[test]
fn admit_transient_equals_reserve_then_unreserve_on_random_histories() {
    let mut x = 0x5eed_u64;
    for _ in 0..400 {
        let objects = 1 + (lcg(&mut x) % 400) as u32;
        let max_bytes = lcg(&mut x) % 3000;
        let n = (lcg(&mut x) % 600) as usize;
        let ops: Vec<(bool, u64)> = (0..n)
            .map(|_| (!lcg(&mut x).is_multiple_of(4), lcg(&mut x) % 40))
            .collect();
        let pending = (lcg(&mut x) % 3) as usize;
        let b = lcg(&mut x) % 200;
        let fail = if lcg(&mut x).is_multiple_of(5) {
            Some((lcg(&mut x) % 4) as u8)
        } else {
            None
        };
        let _ = compare(objects, max_bytes, &ops, pending, lcg(&mut x) % 20, b, fail);
    }
}
