//! Unit tests of the per-run heap. Fault cases inject defects through private state (a forged handle,
//! a forced count or generation): such states are unreachable through the module's API.

use super::*;

/// Test payload: owned child handles plus a declared byte charge.
#[derive(Debug)]
struct T {
    kids: Vec<Handle>,
    bytes: u64,
}

impl Payload for T {
    fn charged_bytes(&self) -> u64 {
        self.bytes
    }
    fn release_children(self, sink: &mut dyn FnMut(Handle)) {
        for k in self.kids.into_iter().rev() {
            sink(k);
        }
    }
}

fn lim(objects: u32, bytes: u64) -> HeapLimits {
    HeapLimits {
        max_objects: objects,
        max_bytes: bytes,
    }
}
fn heap(objects: u32) -> Heap<T> {
    Heap::new(lim(objects, u64::MAX)).unwrap()
}
fn obj(h: &mut Heap<T>, kids: Vec<Handle>) -> Handle {
    let r = h.reserve(0).unwrap();
    h.alloc(r, T { kids, bytes: 0 }).unwrap()
}
fn parts(h: &Handle) -> (u32, u32, u32) {
    h.parts()
}
fn forge(p: (u32, u32, u32)) -> Handle {
    Handle::new(p.0, p.1, p.2)
}
/// Every internal vector capacity (to show an operation allocates nothing).
fn capacities(h: &Heap<T>) -> Vec<usize> {
    let mut v = vec![h.slots.capacity(), h.floors.capacity()];
    v.extend(h.free.levels.iter().map(Vec::capacity));
    v.extend(h.used.levels.iter().map(Vec::capacity));
    v.push(h.free.levels.capacity());
    v.push(h.used.levels.capacity());
    v
}

#[test]
fn handle_layout_is_twelve_bytes_and_release_builds_have_no_drop_glue() {
    assert_eq!(std::mem::size_of::<Handle>(), 12);
    #[cfg(not(debug_assertions))]
    assert!(!std::mem::needs_drop::<Handle>() && !std::mem::needs_drop::<Reservation>());
}

#[test]
fn alloc_dup_release_counts_and_destroys() {
    let mut h = heap(8);
    let a = obj(&mut h, vec![]);
    assert_eq!(h.rc(&a), Ok(1));
    let b = h.dup(&a).unwrap();
    assert_eq!(h.rc(&a), Ok(2));
    h.release(b);
    assert_eq!(h.rc(&a), Ok(1));
    h.release(a);
    assert_eq!(h.live(), 0);
    assert_eq!(h.stats().frees, 1);
    assert!(!h.fault());
}

#[test]
fn object_limit_boundaries_zero_one_exact_and_plus_one() {
    let mut z = heap(0);
    assert_eq!(z.reserve(0).err(), Some(HeapError::ObjectLimit));
    let mut h = heap(2);
    let a = obj(&mut h, vec![]);
    let r = h.reserve(0).unwrap(); // exactly the limit (one live + one reserved)
    assert_eq!(h.reserve(0).err(), Some(HeapError::ObjectLimit)); // limit + 1
    let b = h
        .alloc(
            r,
            T {
                kids: vec![],
                bytes: 0,
            },
        )
        .unwrap();
    assert_eq!(h.reserve(0).err(), Some(HeapError::ObjectLimit));
    h.release(a);
    let r = h.reserve(0).unwrap(); // freed unit is available again
    h.unreserve(r);
    h.release(b);
    assert_eq!(h.live(), 0);
}

#[test]
fn byte_limit_counts_reserved_and_live_bytes() {
    let mut h: Heap<T> = Heap::new(lim(100, 100)).unwrap();
    let r1 = h.reserve(60).unwrap();
    assert_eq!(h.reserve(41).err(), Some(HeapError::ByteLimit));
    let r2 = h.reserve(40).unwrap(); // exactly 100
    let a = h
        .alloc(
            r1,
            T {
                kids: vec![],
                bytes: 60,
            },
        )
        .unwrap();
    h.unreserve(r2);
    assert_eq!(h.bytes(), 60);
    assert_eq!(h.reserve(41).err(), Some(HeapError::ByteLimit));
    h.release(a);
    assert_eq!(h.bytes(), 0);
    let r = h.reserve(100).unwrap();
    h.unreserve(r);
}

#[test]
fn payload_larger_than_reservation_is_refused_and_returned() {
    let mut h: Heap<T> = Heap::new(lim(4, 1000)).unwrap();
    let r = h.reserve(10).unwrap();
    let (e, p) = h
        .alloc(
            r,
            T {
                kids: vec![],
                bytes: 11,
            },
        )
        .unwrap_err();
    assert_eq!(e, HeapError::Integrity);
    assert_eq!(p.bytes, 11);
    assert_eq!((h.live(), h.reserved, h.reserved_bytes), (0, 0, 0));
    assert!(h.fault());
}

#[test]
fn foreign_handle_and_foreign_reservation_are_integrity_faults_without_count_changes() {
    let mut a = heap(4);
    let mut b = heap(4);
    let x = obj(&mut a, vec![]);
    assert_eq!(b.get(&x).err(), Some(HeapError::Integrity));
    assert_eq!(b.dup(&x).err(), Some(HeapError::Integrity));
    assert!(b.fault());
    assert_eq!(a.rc(&x), Ok(1));
    let r = a.reserve(0).unwrap();
    let mut c = heap(1);
    let (e, p) = c
        .alloc(
            r,
            T {
                kids: vec![],
                bytes: 0,
            },
        )
        .unwrap_err();
    assert_eq!(e, HeapError::Integrity);
    drop(p);
    assert!(c.fault());
    assert_eq!((c.live(), c.reserved), (0, 0));
    let own = c.reserve(0).unwrap();
    let r2 = a.reserve(0).unwrap();
    c.unreserve(r2);
    assert_eq!(
        c.reserved, 1,
        "a foreign unreserve changed this heap's count"
    );
    c.unreserve(own);
    assert_eq!(c.reserved, 0);
    a.release(x);
}

#[test]
fn foreign_handle_at_a_live_index_and_generation_is_rejected() {
    let mut a = heap(4);
    let mut b = heap(4);
    let x = obj(&mut a, vec![]);
    let y = obj(&mut b, vec![]);
    assert_eq!(
        (parts(&x).0, parts(&x).1),
        (parts(&y).0, parts(&y).1),
        "same index and generation, different brand"
    );
    assert_eq!(b.get(&x).err(), Some(HeapError::Integrity));
    assert_eq!(b.rc(&y), Ok(1));
    a.release(x);
    b.release(y);
}

#[test]
fn child_count_underflow_inside_a_cascade_latches() {
    let mut h = heap(8);
    let k = obj(&mut h, vec![]);
    let fk = h.dup(&k).unwrap();
    let p = obj(&mut h, vec![fk]);
    let ki = parts(&k).0 as usize;
    k.consume(); // drop the local owner without releasing (defect injection), then force the count to 0
    h.slots[ki].rc = 0;
    h.release(p);
    assert!(h.fault());
    assert_eq!(h.slots[ki].rc, 0, "underflowed count wrapped");
}

#[test]
fn stale_edge_to_a_live_object_of_another_generation_is_not_released() {
    let mut h = heap(8);
    let x = obj(&mut h, vec![]);
    let px = parts(&x);
    h.release(x);
    let y = obj(&mut h, vec![]); // reuses x's index with a new generation
    assert_eq!(parts(&y).0, px.0);
    let p = obj(&mut h, vec![forge(px)]); // p holds a stale edge to y's slot
    h.release(p);
    assert!(h.fault());
    assert_eq!(h.rc(&y), Ok(1), "a stale edge decremented a live object");
    h.release(y);
}

#[test]
fn stale_handle_after_reuse_is_rejected_deterministically() {
    let mut h = heap(4);
    let a = obj(&mut h, vec![]);
    let pa = parts(&a);
    h.release(a);
    let b = obj(&mut h, vec![]); // lowest free index: the same slot, next generation
    assert_eq!(parts(&b).0, pa.0);
    assert_ne!(parts(&b).1, pa.1);
    let stale = forge(pa);
    assert_eq!(h.get(&stale).err(), Some(HeapError::Integrity));
    stale.consume();
    h.release(b);
}

#[test]
fn lowest_free_index_is_reused_first() {
    let mut h = heap(16);
    let hs: Vec<Handle> = (0..8).map(|_| obj(&mut h, vec![])).collect();
    let idx: Vec<u32> = hs.iter().map(|x| parts(x).0).collect();
    assert_eq!(idx, (0..8).collect::<Vec<_>>());
    let mut hs: Vec<Option<Handle>> = hs.into_iter().map(Some).collect();
    h.release(hs[5].take().unwrap());
    h.release(hs[2].take().unwrap());
    let n = obj(&mut h, vec![]);
    assert_eq!(parts(&n).0, 2);
    let m = obj(&mut h, vec![]);
    assert_eq!(parts(&m).0, 5);
    h.release(n);
    h.release(m);
    for x in hs.into_iter().flatten() {
        h.release(x);
    }
    assert_eq!(h.live(), 0);
}

#[test]
fn deep_chain_cascade_is_iterative_and_allocation_free() {
    let mut h = heap(1 << 21);
    // Pre-grow, then build a chain of 1e6 objects where each holds the previous one.
    let n = 1_000_000;
    let mut prev = obj(&mut h, vec![]);
    for _ in 1..n {
        prev = obj(&mut h, vec![prev]);
    }
    assert_eq!(h.live(), n);
    let before = capacities(&h);
    h.release(prev);
    assert_eq!(h.live(), 0);
    assert_eq!(
        capacities(&h),
        before,
        "destruction changed an internal capacity"
    );
    assert!(!h.fault());
}

#[test]
fn wide_and_shared_graph_destroys_each_object_once() {
    let mut h = heap(1 << 16);
    let shared = obj(&mut h, vec![]);
    let mut kids = Vec::new();
    for _ in 0..1000 {
        let s = h.dup(&shared).unwrap();
        kids.push(obj(&mut h, vec![s]));
    }
    let root = obj(&mut h, kids);
    assert_eq!(h.rc(&shared), Ok(1001));
    h.release(root);
    assert_eq!(
        h.rc(&shared),
        Ok(1),
        "shared child kept alive by its remaining owner"
    );
    h.release(shared);
    assert_eq!((h.live(), h.stats().frees), (0, 1002));
}

#[test]
fn invalid_edge_mid_cascade_latches_and_finishes_remaining_edges() {
    let mut h = heap(8);
    let x = obj(&mut h, vec![]);
    let k = obj(&mut h, vec![]);
    let px = parts(&x);
    let stale = forge(px);
    h.release(x); // x destroyed; `stale` now names a dead slot
    let p = obj(&mut h, vec![k, stale]); // release order: stale first (reversed), then k
    h.release(p);
    assert!(h.fault());
    assert_eq!(
        h.live(),
        0,
        "the valid edge after the invalid one was not released"
    );
}

#[test]
fn count_underflow_latches() {
    let mut h = heap(4);
    let a = obj(&mut h, vec![]);
    let i = parts(&a).0 as usize;
    h.slots[i].rc = 0;
    h.release(a);
    assert!(h.fault());
}

#[test]
fn dup_overflow_refuses_without_changing_the_count() {
    let mut h = heap(4);
    let a = obj(&mut h, vec![]);
    let i = parts(&a).0 as usize;
    h.slots[i].rc = u32::MAX;
    assert_eq!(h.dup(&a).err(), Some(HeapError::CountOverflow));
    assert_eq!(h.slots[i].rc, u32::MAX);
    assert!(!h.fault());
    h.slots[i].rc = 1;
    h.release(a);
}

#[test]
fn unique_mut_only_with_a_single_reference() {
    let mut h = heap(4);
    let a = obj(&mut h, vec![]);
    assert!(h.get_unique_mut(&a).unwrap().is_some());
    let b = h.dup(&a).unwrap();
    assert!(h.get_unique_mut(&a).unwrap().is_none());
    h.release(b);
    h.release(a);
}

#[test]
fn growth_failure_at_every_step_leaves_backing_unchanged_and_later_allocs_work() {
    for step in 0..4u8 {
        let mut h = heap(1 << 20);
        let a = obj(&mut h, vec![]);
        // Fill the backed capacity so the next reservation must grow.
        let mut keep = vec![];
        while h.free_count + (h.covered - h.slots.len()) > 0 {
            keep.push(obj(&mut h, vec![]));
        }
        let snapshot = (h.live(), h.reserved, h.covered, h.slots.len());
        h.fail_growth_step = Some(step);
        assert_eq!(h.reserve(0).err(), Some(HeapError::Storage), "step {step}");
        assert_eq!(
            (h.live(), h.reserved, h.covered, h.slots.len()),
            snapshot,
            "step {step}"
        );
        // A later attempt grows completely and the allocation succeeds (no out-of-bounds metadata access).
        let r = h.reserve(0).unwrap();
        let x = h
            .alloc(
                r,
                T {
                    kids: vec![],
                    bytes: 0,
                },
            )
            .ok()
            .unwrap();
        assert!(h.covered > snapshot.2, "step {step}");
        assert!(
            h.floors.len() * 64 >= h.covered && h.slots.capacity() >= h.covered,
            "step {step}"
        );
        assert!(
            h.free.levels[0].len() * 64 >= h.covered && h.used.levels[0].len() * 64 >= h.covered,
            "step {step}"
        );
        h.release(x);
        h.release(a);
        for k in keep {
            h.release(k);
        }
        assert_eq!(h.live(), 0);
        assert!(!h.fault());
    }
}

#[test]
fn reservations_are_backed_two_reserves_then_two_allocs() {
    let mut h = heap(1 << 20);
    let mut keep = vec![obj(&mut h, vec![])]; // first growth, so the fill loop below runs
    while h.free_count + (h.covered - h.slots.len()) > 1 {
        keep.push(obj(&mut h, vec![]));
    }
    assert_eq!(
        h.free_count + (h.covered - h.slots.len()),
        1,
        "exactly one backed slot before the reservations"
    );
    let covered = h.covered;
    let r1 = h.reserve(0).unwrap();
    assert_eq!(
        h.covered, covered,
        "one backed slot suffices for one reservation"
    );
    let r2 = h.reserve(0).unwrap(); // must grow: only one slot was backed
    assert!(h.covered > covered, "the second reservation was not backed");
    let cap = h.slots.capacity();
    let a = h
        .alloc(
            r1,
            T {
                kids: vec![],
                bytes: 0,
            },
        )
        .unwrap();
    let b = h
        .alloc(
            r2,
            T {
                kids: vec![],
                bytes: 0,
            },
        )
        .unwrap();
    assert_eq!(h.slots.capacity(), cap, "alloc reallocated");
    h.release(a);
    h.release(b);
    for k in keep {
        h.release(k);
    }
}

#[test]
fn reclaim_truncates_tail_and_floors_reject_pre_truncation_handles() {
    let mut h = heap(1 << 20);
    let hs: Vec<Handle> = (0..10_000).map(|_| obj(&mut h, vec![])).collect();
    let old: Vec<(u32, u32, u32)> = hs.iter().map(parts).collect();
    let keep = obj(&mut h, vec![]); // index 10_000 survives
    for x in hs {
        h.release(x);
    }
    h.release(keep);
    let cap_before = h.slots.capacity();
    h.reclaim_idle();
    assert_eq!(h.slots.len(), 0);
    assert!(h.slots.capacity() < cap_before);
    assert_eq!(h.stats().shrinks, 1);
    // Regrow over the same indices: every pre-truncation handle must be rejected.
    let fresh: Vec<Handle> = (0..10_000).map(|_| obj(&mut h, vec![])).collect();
    for p in &old {
        let s = forge(*p);
        assert_eq!(
            h.get(&s).err(),
            Some(HeapError::Integrity),
            "stale {p:?} validated after truncation"
        );
        s.consume();
    }
    for (f, p) in fresh.iter().zip(&old) {
        assert!(parts(f).1 > p.1);
    }
    for f in fresh {
        h.release(f);
    }
}

#[test]
fn floors_never_decrease_on_a_later_deeper_truncation() {
    let mut h = heap(1 << 20);
    // Churn slot 0 to a high generation, keep slot 1 live, truncate down to 2 (slot 0 is below `keep`).
    let a = obj(&mut h, vec![]);
    let b = obj(&mut h, vec![]);
    h.release(a);
    h.slots[0].gen = 1_000;
    h.reclaim_idle(); // nothing truncated below the live slot 1
    h.release(b);
    h.reclaim_idle(); // now truncates 0 and 1: floor of block 0 = max(1000, …)
    assert!(h.floors[0] >= 1_000);
    let c = obj(&mut h, vec![]);
    h.release(c);
    h.slots[0].gen = 3; // a lower generation in the same block
    h.reclaim_idle();
    assert!(h.floors[0] >= 1_000, "floor lowered");
}

#[test]
fn exhausted_generation_retires_the_slot_and_blocks_truncation_below_it() {
    let mut h = heap(16);
    let a = obj(&mut h, vec![]);
    let i = parts(&a).0 as usize;
    // Bring slot `i` to the last generation: a fresh handle at u32::MAX.
    h.release(a);
    h.slots[i].gen = u32::MAX;
    let a = obj(&mut h, vec![]);
    assert_eq!(parts(&a), (i as u32, u32::MAX, h.brand));
    h.release(a);
    assert_eq!(h.stats().retired, 1);
    let b = obj(&mut h, vec![]);
    assert_ne!(parts(&b).0 as usize, i, "retired slot reissued");
    h.release(b);
    h.reclaim_idle();
    assert!(h.slots.len() > i, "retired slot truncated");
}

#[test]
fn reclaim_never_runs_with_outstanding_reservations() {
    let mut h = heap(1 << 20);
    let hs: Vec<Handle> = (0..2000).map(|_| obj(&mut h, vec![])).collect();
    for x in hs {
        h.release(x);
    }
    let r = h.reserve(0).unwrap();
    let len = h.slots.len();
    h.reclaim_idle();
    assert_eq!(h.slots.len(), len);
    let a = h
        .alloc(
            r,
            T {
                kids: vec![],
                bytes: 0,
            },
        )
        .unwrap();
    h.release(a);
}

#[test]
fn brand_counter_refuses_at_exhaustion_and_never_wraps() {
    let c = AtomicU32::new(u32::MAX - 2);
    assert_eq!(next_brand(&c), Ok(u32::MAX - 2));
    assert_eq!(next_brand(&c), Ok(u32::MAX - 1));
    assert_eq!(next_brand(&c), Err(HeapError::BrandsExhausted));
    assert_eq!(next_brand(&c), Err(HeapError::BrandsExhausted));
}

#[test]
fn hbits_first_and_last_across_levels() {
    let mut b = HBits::new();
    let n = 64 * 64 * 64 + 10;
    b.ensure(n).unwrap();
    assert_eq!(b.levels.len(), 4);
    assert_eq!(b.first_set(), None);
    for i in [0usize, 63, 64, 4095, 4096, 262_143, 262_144, n - 1] {
        b.set(i);
        assert!(b.get(i));
    }
    assert_eq!(b.first_set(), Some(0));
    assert_eq!(b.last_set(), Some(n - 1));
    b.clear(0);
    assert_eq!(b.first_set(), Some(63));
    b.clear(n - 1);
    assert_eq!(b.last_set(), Some(262_144));
    for i in [63usize, 64, 4095, 4096, 262_143, 262_144] {
        b.clear(i);
    }
    assert_eq!((b.first_set(), b.last_set()), (None, None));
}

#[test]
fn hbits_growth_preserves_bits_and_summaries() {
    let mut b = HBits::new();
    b.ensure(100).unwrap();
    b.set(70);
    b.ensure(300_000).unwrap(); // adds levels on top
    assert_eq!((b.first_set(), b.last_set()), (Some(70), Some(70)));
    b.set(299_999);
    assert_eq!(b.last_set(), Some(299_999));
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "dropped without release")]
fn debug_detects_a_dropped_handle() {
    let mut h = heap(4);
    let a = obj(&mut h, vec![]);
    drop(a);
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "dropped without alloc/unreserve")]
fn debug_detects_a_dropped_reservation() {
    let mut h = heap(4);
    let r = h.reserve(0).unwrap();
    drop(r);
}

#[test]
fn over_allocated_slot_capacity_is_not_reservation_backing() {
    // An allocator may return more slot-table capacity than requested; only `covered` capacity (with sized bitmaps and
    // floors) may back reservations.
    let mut h = heap(1 << 20);
    let mut keep = vec![obj(&mut h, vec![])];
    while h.free_count + (h.covered - h.slots.len()) > 0 {
        keep.push(obj(&mut h, vec![]));
    }
    let extra = h.covered * 4;
    h.slots.reserve_exact(extra); // simulate over-allocation beyond `covered`
    assert!(h.slots.capacity() > h.covered);
    let r1 = h.reserve(0).unwrap();
    let r2 = h.reserve(0).unwrap();
    assert!(
        h.free.levels[0].len() * 64 >= h.slots.len() + 2,
        "reservations not backed by sized bitmaps"
    );
    let a = h
        .alloc(
            r1,
            T {
                kids: vec![],
                bytes: 0,
            },
        )
        .unwrap();
    let b = h
        .alloc(
            r2,
            T {
                kids: vec![],
                bytes: 0,
            },
        )
        .unwrap();
    h.release(a);
    h.release(b);
    for k in keep {
        h.release(k);
    }
    assert_eq!(h.live(), 0);
}

/// The actual destruction order of a cascade (observed through the test-only log, not inferred from the live
/// count). Rule of the iterative cascade: the object whose count reached zero is destroyed first (its slot freed,
/// generation advanced), then its children are released in the order its payload yields them; each child whose count
/// reaches zero is pushed on the pending list, which is LIFO — so with this payload (kids yielded in reverse) the order is
/// depth-first, parent before children, children in declaration order. A shared child is not destroyed while another
/// owner holds it, and every object is destroyed exactly once.
#[test]
fn cascade_destruction_order_is_parent_first_depth_first_and_each_object_once() {
    let mut h = heap(64);
    let a1 = obj(&mut h, vec![]);
    let ia1 = parts(&a1).0;
    let shared = obj(&mut h, vec![]);
    let ish = parts(&shared).0;
    let a = obj(&mut h, vec![a1]);
    let ia = parts(&a).0;
    let s2 = h.dup(&shared).unwrap();
    let b = obj(&mut h, vec![s2]);
    let ib = parts(&b).0;
    let c = obj(&mut h, vec![]);
    let ic = parts(&c).0;
    let root = obj(&mut h, vec![a, b, c]);
    let iroot = parts(&root).0;
    DESTROYED.with(|d| d.borrow_mut().clear());
    h.release(root);
    let order = DESTROYED.with(|d| d.borrow().clone());
    assert_eq!(
        order,
        vec![iroot, ia, ia1, ib, ic],
        "parent first, depth-first, children in order; shared kept"
    );
    assert_eq!(
        h.rc(&shared),
        Ok(1),
        "the shared child keeps its other owner"
    );
    assert!(!order.contains(&ish));
    DESTROYED.with(|d| d.borrow_mut().clear());
    h.release(shared);
    assert_eq!(
        DESTROYED.with(|d| d.borrow().clone()),
        vec![ish],
        "destroyed exactly once, when its last owner releases it"
    );
    assert_eq!((h.live(), h.stats().frees), (0, 6));
    assert!(!h.fault());
}

/// A reference-count transition never destroys early: with k owners, releases 1..k-1 destroy nothing and the k-th
/// destroys the object (boundaries 1, k-1, k).
#[test]
fn an_object_is_destroyed_exactly_at_its_last_release() {
    for k in [1u32, 2, 5] {
        let mut h = heap(16);
        let x = obj(&mut h, vec![]);
        let mut owners = vec![x];
        for _ in 1..k {
            let d = h.dup(&owners[0]).unwrap();
            owners.push(d);
        }
        DESTROYED.with(|d| d.borrow_mut().clear());
        for (n, o) in owners.into_iter().enumerate() {
            let last = n as u32 + 1 == k;
            h.release(o);
            assert_eq!(
                DESTROYED.with(|d| d.borrow().len()),
                usize::from(last),
                "k {k}: release {} of {k}",
                n + 1
            );
        }
        assert_eq!(h.live(), 0);
    }
}
