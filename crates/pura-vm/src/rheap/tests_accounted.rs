//! Accounted resizable storage (geometric growth, coexisting-storage admission, fallible allocation, atomic
//! commit and rollback, advisory shrink, exact release of stored charges) and generation-based weak references.

use super::*;

/// Test payload with one accounted buffer of 16-byte elements, owned child handles and a fixed header charge.
#[derive(Debug)]
struct B {
    buf: AccountedBuf<[u64; 2]>,
    kids: Vec<Handle>,
    header: u64,
}

impl Payload for B {
    fn charged_bytes(&self) -> u64 {
        self.header + self.buf.charge()
    }
    fn release_children(self, sink: &mut dyn FnMut(Handle)) {
        for k in self.kids.into_iter().rev() {
            sink(k);
        }
    }
}

const HEADER: u64 = 40;

fn heap(max_bytes: u64) -> Heap<B> {
    Heap::new(HeapLimits {
        max_objects: 1 << 20,
        max_bytes,
    })
    .unwrap()
}

fn new_obj(h: &mut Heap<B>, kids: Vec<Handle>) -> Handle {
    let r = h.reserve(HEADER).unwrap();
    h.alloc(
        r,
        B {
            buf: AccountedBuf::new(),
            kids,
            header: HEADER,
        },
    )
    .unwrap()
}

fn buf(p: &mut B) -> Option<&mut dyn Body> {
    Some(&mut p.buf)
}

fn admitted(h: &Heap<B>, o: &Handle) -> u64 {
    u64::from(h.get(o).unwrap().buf.admitted())
}

fn push(h: &mut Heap<B>, o: &Handle, x: u64) -> Result<(), HeapError> {
    let n = h.get(o).unwrap().buf.len() as u64;
    h.grow(o, n + 1, buf)?;
    let p = h.get_mut_shared(o).unwrap();
    p.buf.push_within([x, x]).map_err(|_| HeapError::Integrity)
}

// ---- growth target (pure) ---------------------------------------------------------------------------------------

#[test]
fn growth_candidates_are_geometric_with_a_minimum_step() {
    let any = u64::MAX;
    // L = 0 → 4; L = 4 → 8; L = 16 → 32 / 24 / 20 depending on room (16-byte elements).
    assert_eq!(growth_target(0, 1, 16, any), Some(4));
    assert_eq!(growth_target(4, 5, 16, any), Some(8));
    assert_eq!(growth_target(16, 17, 16, any), Some(32));
    assert_eq!(
        growth_target(16, 17, 16, 32 * 16),
        Some(32),
        "c1 exactly fits"
    );
    assert_eq!(
        growth_target(16, 17, 16, 32 * 16 - 1),
        Some(24),
        "c2 when c1 is one byte too large"
    );
    assert_eq!(
        growth_target(16, 17, 16, 24 * 16 - 1),
        Some(20),
        "c3 when c2 is one byte too large"
    );
    assert_eq!(
        growth_target(16, 17, 16, 20 * 16 - 1),
        None,
        "nothing fits: never linear growth"
    );
    // A bulk need above every candidate is the floor of all of them.
    assert_eq!(growth_target(8, 100, 16, any), Some(100));
    // Odd capacity: ⌈3l/2⌉ and ⌈l/4⌉.
    assert_eq!(growth_target(17, 18, 16, 26 * 16), Some(26));
    assert_eq!(growth_target(17, 18, 16, 26 * 16 - 1), Some(22));
}

#[test]
fn growth_target_is_clamped_to_the_structural_bound_and_checks_overflow() {
    let any = u64::MAX;
    // Near the bound every candidate is clamped to MAX_ELEMENTS, never below `need`.
    let l = MAX_ELEMENTS - 3;
    assert_eq!(growth_target(l, l + 1, 16, any), Some(MAX_ELEMENTS));
    assert_eq!(growth_target(l, MAX_ELEMENTS, 16, any), Some(MAX_ELEMENTS));
    // An element size whose product overflows u64 never fits (checked arithmetic, fail closed).
    assert_eq!(growth_target(4, 5, u64::MAX / 2, any), None);
    assert_eq!(growth_target(u64::MAX / 2, u64::MAX / 2 + 1, 16, any), None);
    // Zero-sized elements always fit.
    assert_eq!(growth_target(0, 1, 0, 0), Some(4));
}

// ---- grow: admission, coexisting storage, commit ----------------------------------------------------------------

#[test]
fn growth_admits_the_new_buffer_while_the_old_one_is_still_charged() {
    // Header 40 + admitted 16 × 16 = 296 charged; growing to 32 needs 32 × 16 = 512 more bytes of room while the old
    // 256 are still charged: exact limit 40 + 256 + 512 = 808 grows to 32; 807 falls back to 24 (needs 384).
    for (max, want) in [
        (808u64, 32u64),
        (807, 24),
        (40 + 256 + 384, 24),
        (40 + 256 + 383, 20),
    ] {
        let mut h = heap(max);
        let o = new_obj(&mut h, vec![]);
        assert_eq!(h.grow(&o, 16, buf), Ok(Grow::Grown { from: 0, to: 16 }));
        assert_eq!(h.bytes(), 40 + 256);
        assert_eq!(
            h.grow(&o, 17, buf),
            Ok(Grow::Grown { from: 16, to: want }),
            "max {max}"
        );
        assert_eq!(
            h.bytes(),
            40 + want * 16,
            "old charge replaced by the new one"
        );
        assert_eq!(admitted(&h, &o), want);
        assert!(h.accounting_holds());
        h.release(o);
        assert_eq!(h.bytes(), 0, "release subtracts the exact stored charge");
    }
}

#[test]
fn growth_refused_by_the_byte_limit_changes_nothing_and_later_growth_works() {
    let _multi_heap = super::accounted::NoCoverageCheck::new(); // several heaps on this thread
                                                                // 40 + 256 + 320 = 616 admits c3 = 20; one byte less admits nothing.
    let mut h = heap(40 + 256 + 319);
    let o = new_obj(&mut h, vec![]);
    h.grow(&o, 16, buf).unwrap();
    for i in 0..16 {
        push(&mut h, &o, i).unwrap();
    }
    let before = (h.bytes(), admitted(&h, &o), h.get(&o).unwrap().buf.len());
    assert_eq!(h.grow(&o, 17, buf), Err(HeapError::ByteLimit));
    assert_eq!(
        (h.bytes(), admitted(&h, &o), h.get(&o).unwrap().buf.len()),
        before
    );
    assert!(!h.fault(), "a limit refusal is not a fault");
    assert_eq!(h.stats().buf_grow_byte_refusals, 1);
    // The elements are intact and still owned.
    assert_eq!(h.get(&o).unwrap().buf.as_slice()[15], [15, 15]);
    // Raising the room by releasing another object lets the same growth succeed.
    let mut h2 = heap(40 + 256 + 320);
    let o2 = new_obj(&mut h2, vec![]);
    h2.grow(&o2, 16, buf).unwrap();
    assert_eq!(h2.grow(&o2, 17, buf), Ok(Grow::Grown { from: 16, to: 20 }));
    h2.release(o2);
    h.release(o);
}

#[test]
fn growth_counts_reserved_bytes_as_used() {
    let mut h = heap(40 + 64 + 128);
    let o = new_obj(&mut h, vec![]);
    let r = h.reserve(128).unwrap();
    // Room is 64: exactly four 16-byte elements. Growing 4 → 8 then needs 128 more bytes while the old 64 stay
    // charged, which only the unreserved 128 provide.
    assert_eq!(h.grow(&o, 1, buf), Ok(Grow::Grown { from: 0, to: 4 }));
    assert_eq!(h.grow(&o, 5, buf), Err(HeapError::ByteLimit));
    h.unreserve(r);
    assert_eq!(h.grow(&o, 5, buf), Ok(Grow::Grown { from: 4, to: 8 }));
    h.release(o);
}

#[test]
fn growth_admits_no_object_and_works_at_the_exact_object_limit() {
    let mut h: Heap<B> = Heap::new(HeapLimits {
        max_objects: 1,
        max_bytes: u64::MAX,
    })
    .unwrap();
    let o = new_obj(&mut h, vec![]);
    assert_eq!(
        h.reserve(0).err(),
        Some(HeapError::ObjectLimit),
        "the object limit is reached"
    );
    assert_eq!(h.grow(&o, 100, buf), Ok(Grow::Grown { from: 0, to: 100 }));
    assert_eq!(h.live(), 1);
    h.release(o);
}

#[test]
fn growth_within_the_admitted_capacity_is_a_no_op() {
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    h.grow(&o, 4, buf).unwrap();
    let b = h.bytes();
    assert_eq!(h.grow(&o, 4, buf), Ok(Grow::Kept));
    assert_eq!(h.grow(&o, 0, buf), Ok(Grow::Kept));
    assert_eq!(h.bytes(), b);
    h.release(o);
}

#[test]
fn allocator_refusal_rolls_back_everything_and_the_next_growth_succeeds() {
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    for i in 0..4 {
        push(&mut h, &o, i).unwrap();
    }
    let before = (h.bytes(), admitted(&h, &o));
    h.refuse_next_buf_resize_for_test();
    assert_eq!(h.grow(&o, 5, buf), Err(HeapError::Storage));
    assert_eq!(
        (h.bytes(), admitted(&h, &o)),
        before,
        "no charge, no admitted change"
    );
    assert_eq!(
        h.get(&o).unwrap().buf.as_slice(),
        &[[0, 0], [1, 1], [2, 2], [3, 3]]
    );
    assert!(!h.fault());
    assert_eq!(h.stats().buf_grow_storage_refusals, 1);
    // No retry with a smaller candidate happened, and the next attempt succeeds normally.
    assert_eq!(h.grow(&o, 5, buf), Ok(Grow::Grown { from: 4, to: 8 }));
    assert!(h.accounting_holds());
    h.release(o);
}

#[test]
fn a_real_allocator_refusal_is_a_controlled_storage_error() {
    // A capacity whose byte size exceeds `isize::MAX` is refused by `try_reserve_exact` without allocating.
    let mut huge: AccountedBuf<[u8; 1 << 32]> = AccountedBuf::new();
    assert_eq!(
        huge.try_reserve_physical(1 << 32, &CapacityToken::with_budget(u64::MAX)),
        Err(())
    );
    assert_eq!(huge.len(), 0);
    assert_eq!(Body::admitted(&huge), 0);
}

#[test]
fn growth_beyond_the_structural_bound_or_without_a_buffer_is_an_integrity_fault() {
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    let b = h.bytes();
    assert_eq!(h.grow(&o, MAX_ELEMENTS + 1, buf), Err(HeapError::Integrity));
    assert!(h.fault());
    assert_eq!(h.bytes(), b);
    let mut h = heap(u64::MAX);
    let o2 = new_obj(&mut h, vec![]);
    assert_eq!(h.grow(&o2, 1, |_| None), Err(HeapError::Integrity));
    assert!(h.fault());
    h.release(o2);
    std::mem::forget(o);
}

#[test]
fn growth_through_a_stale_or_foreign_handle_is_refused_without_effects() {
    let mut h = heap(u64::MAX);
    let mut other = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    let f = new_obj(&mut other, vec![]);
    assert_eq!(h.grow(&f, 1, buf), Err(HeapError::Integrity), "foreign");
    assert!(h.fault());
    let mut h2 = heap(u64::MAX);
    let a = new_obj(&mut h2, vec![]);
    let stale = Handle::new(a.parts().0, a.parts().1, a.parts().2);
    h2.release(a);
    let b0 = h2.bytes();
    assert_eq!(h2.grow(&stale, 1, buf), Err(HeapError::Integrity), "stale");
    assert_eq!(h2.bytes(), b0);
    stale.consume();
    other.release(f);
    h.release(o);
}

#[test]
fn appends_never_exceed_the_admitted_capacity() {
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    h.grow(&o, 1, buf).unwrap();
    let p = h.get_mut_shared(&o).unwrap();
    for i in 0..4 {
        p.buf.push_within([i, i]).unwrap();
    }
    assert_eq!(
        p.buf.push_within([9, 9]),
        Err([9, 9]),
        "the fifth append needs growth first"
    );
    assert_eq!(p.buf.len(), 4);
    h.release(o);
}

#[test]
fn total_copying_of_a_growing_buffer_is_linear() {
    // Growing one element at a time to n: the admitted capacities form a geometric sequence, so the elements moved by
    // all growths together are at most 4 × the final capacity (G1/G2).
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    let mut moved = 0u64;
    for i in 0..100_000u64 {
        let n = h.get(&o).unwrap().buf.len() as u64;
        if let Ok(Grow::Grown { .. }) = h.grow(&o, n + 1, buf) {
            moved += n;
        }
        h.get_mut_shared(&o)
            .unwrap()
            .buf
            .push_within([i, i])
            .unwrap();
    }
    let l = admitted(&h, &o);
    assert!(moved <= 4 * l, "moved {moved}, final capacity {l}");
    assert!(h.stats().buf_grows < 40, "{} growths", h.stats().buf_grows);
    assert!(h.accounting_holds());
    h.release(o);
}

// ---- shrink and capacity release ---------------------------------------------------------------------------------

#[test]
fn shrink_applies_only_below_a_quarter_of_at_least_sixteen() {
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    h.grow(&o, 16, buf).unwrap();
    for i in 0..5 {
        push(&mut h, &o, i).unwrap();
    }
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::NotNeeded), "5 > 16 / 4");
    h.get_mut_shared(&o).unwrap().buf.pop();
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::Shrunk { from: 16, to: 8 }));
    assert_eq!(h.bytes(), 40 + 8 * 16);
    assert_eq!(
        h.get(&o).unwrap().buf.as_slice().len(),
        4,
        "elements preserved in order"
    );
    assert_eq!(h.get(&o).unwrap().buf.as_slice()[3], [3, 3]);
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::NotNeeded), "8 < 16");
    assert!(h.accounting_holds());
    h.release(o);
}

#[test]
fn a_refused_shrink_keeps_the_storage_and_is_not_an_error() {
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    h.grow(&o, 64, buf).unwrap();
    push(&mut h, &o, 7).unwrap();
    let before = (h.bytes(), admitted(&h, &o));
    h.refuse_next_buf_resize_for_test();
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::Refused));
    assert_eq!((h.bytes(), admitted(&h, &o)), before);
    assert_eq!(h.get(&o).unwrap().buf.as_slice(), &[[7, 7]]);
    assert!(!h.fault());
    assert_eq!(h.stats().buf_shrink_refusals, 1);
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::Shrunk { from: 64, to: 4 }));
    h.release(o);
}

#[test]
fn releasing_capacity_requires_an_empty_buffer_and_returns_the_exact_charge() {
    let _multi_heap = super::accounted::NoCoverageCheck::new(); // several heaps on this thread
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    h.grow(&o, 32, buf).unwrap();
    push(&mut h, &o, 1).unwrap();
    let b = h.bytes();
    assert_eq!(
        h.release_capacity(&o, buf),
        Err(HeapError::Integrity),
        "not empty"
    );
    assert_eq!(h.bytes(), b);
    let mut h = heap(u64::MAX);
    let o2 = new_obj(&mut h, vec![]);
    h.grow(&o2, 32, buf).unwrap();
    assert_eq!(h.release_capacity(&o2, buf), Ok(32 * 16));
    assert_eq!(h.bytes(), HEADER);
    assert_eq!(admitted(&h, &o2), 0);
    assert_eq!(h.get(&o2).unwrap().buf.as_slice().len(), 0);
    h.release(o2);
    std::mem::forget(o);
}

// ---- destruction ----------------------------------------------------------------------------------------------

#[test]
fn a_deep_chain_of_grown_objects_is_destroyed_iteratively_with_exact_charges() {
    let mut h = heap(u64::MAX);
    let mut last = new_obj(&mut h, vec![]);
    h.grow(&last, 3, buf).unwrap();
    for i in 0..100_000u64 {
        let o = new_obj(&mut h, vec![last]);
        h.grow(&o, 1 + i % 9, buf).unwrap();
        last = o;
    }
    assert!(h.accounting_holds());
    h.release(last);
    assert_eq!(h.live(), 0);
    assert_eq!(h.bytes(), 0, "every stored charge released exactly");
}

// ---- weak references --------------------------------------------------------------------------------------------

#[test]
fn weak_reference_layout_is_twelve_bytes_and_owns_nothing() {
    assert_eq!(std::mem::size_of::<WeakRef>(), 12);
    assert!(!std::mem::needs_drop::<WeakRef>());
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    let (live, bytes, rc) = (h.live(), h.bytes(), h.rc(&o).unwrap());
    let w = h.downgrade(&o).unwrap();
    let _copies = [w; 8];
    assert_eq!(
        (h.live(), h.bytes(), h.rc(&o).unwrap()),
        (live, bytes, rc),
        "no count, no charge"
    );
    h.release(o);
}

#[test]
fn a_weak_reference_dies_exactly_with_the_last_strong_reference() {
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    let w = h.downgrade(&o).unwrap();
    let o2 = h.dup(&o).unwrap();
    h.release(o);
    assert_eq!(h.probe(&w), WeakProbe::Live, "one strong reference left");
    let up = h.upgrade(&w).unwrap().expect("alive");
    assert_eq!(h.rc(&up).unwrap(), 2, "upgrade retains (+1)");
    h.release(up);
    h.release(o2);
    assert_eq!(h.probe(&w), WeakProbe::Dead);
    assert!(matches!(h.upgrade(&w), Ok(None)));
    assert!(!h.fault(), "probing a destroyed target never latches");
}

#[test]
fn a_reused_slot_is_never_reached_through_an_older_weak_reference() {
    let mut h = heap(u64::MAX);
    let a = new_obj(&mut h, vec![]);
    let w = h.downgrade(&a).unwrap();
    let ia = a.parts().0;
    h.release(a);
    let b = new_obj(&mut h, vec![]);
    assert_eq!(b.parts().0, ia, "the lowest free index is reused");
    assert_eq!(h.probe(&w), WeakProbe::Dead);
    assert!(matches!(h.upgrade(&w), Ok(None)));
    assert_eq!(h.rc(&b).unwrap(), 1, "the new object's count is untouched");
    let wb = h.downgrade(&b).unwrap();
    assert_ne!(w, wb, "weak identities of different objects differ");
    assert_eq!(h.probe(&wb), WeakProbe::Live);
    h.release(b);
    assert!(!h.fault());
}

#[test]
fn truncation_and_regrowth_never_revive_a_weak_reference() {
    let mut h = heap(u64::MAX);
    let mut objs: Vec<Handle> = (0..300).map(|_| new_obj(&mut h, vec![])).collect();
    let last = objs.pop().unwrap();
    let w = h.downgrade(&last).unwrap();
    let idx = last.parts().0;
    h.release(last);
    for o in objs.drain(..) {
        h.release(o);
    }
    h.reclaim_idle();
    assert!(
        (h.slots.len() as u32) <= idx,
        "the tail including the target's slot was truncated"
    );
    assert_eq!(h.probe(&w), WeakProbe::Dead, "index beyond the table");
    let again: Vec<Handle> = (0..300).map(|_| new_obj(&mut h, vec![])).collect();
    let same = again
        .iter()
        .find(|o| o.parts().0 == idx)
        .expect("index regrown");
    assert!(
        same.parts().1 > w.parts().1,
        "regrown at a higher generation (floor)"
    );
    assert_eq!(h.probe(&w), WeakProbe::Dead);
    assert!(matches!(h.upgrade(&w), Ok(None)));
    for o in again {
        h.release(o);
    }
    assert!(!h.fault());
}

#[test]
fn a_retired_slot_keeps_its_weak_references_dead_forever() {
    let mut h = heap(u64::MAX);
    let a = new_obj(&mut h, vec![]);
    let i = a.parts().0 as usize;
    h.release(a);
    h.slots[i].gen = u32::MAX;
    let a = new_obj(&mut h, vec![]);
    assert_eq!(a.parts().1, u32::MAX);
    let w = h.downgrade(&a).unwrap();
    h.release(a);
    assert_eq!(h.stats().retired, 1);
    assert_eq!(h.probe(&w), WeakProbe::Dead);
    let b = new_obj(&mut h, vec![]);
    assert_ne!(b.parts().0 as usize, i, "retired slot not reissued");
    assert_eq!(h.probe(&w), WeakProbe::Dead);
    h.release(b);
}

#[test]
fn a_foreign_weak_reference_is_reported_by_probe_and_latched_by_upgrade() {
    let mut h = heap(u64::MAX);
    let mut other = heap(u64::MAX);
    let mine = new_obj(&mut h, vec![]);
    let theirs = new_obj(&mut other, vec![]);
    // Same index and generation in both heaps: only the brand differs.
    assert_eq!(mine.parts().0, theirs.parts().0);
    let w = other.downgrade(&theirs).unwrap();
    assert_eq!(h.probe(&w), WeakProbe::Foreign);
    assert!(!h.fault(), "probe never latches");
    assert!(matches!(h.upgrade(&w), Err(HeapError::Integrity)));
    assert!(
        h.fault(),
        "upgrade of a foreign reference is an integrity fault"
    );
    assert_eq!(
        h.rc(&mine).unwrap(),
        1,
        "the same-index object was not retained"
    );
    h.release(mine);
    other.release(theirs);
}

#[test]
fn downgrading_a_stale_handle_is_refused() {
    let mut h = heap(u64::MAX);
    let a = new_obj(&mut h, vec![]);
    let stale = Handle::new(a.parts().0, a.parts().1, a.parts().2);
    h.release(a);
    assert_eq!(h.downgrade(&stale), Err(HeapError::Integrity));
    assert!(h.fault());
    stale.consume();
}

#[test]
fn upgrade_at_the_maximum_count_refuses_without_changes() {
    let mut h = heap(u64::MAX);
    let a = new_obj(&mut h, vec![]);
    let w = h.downgrade(&a).unwrap();
    h.force_rc_for_test(&a, u32::MAX);
    assert!(matches!(h.upgrade(&w), Err(HeapError::CountOverflow)));
    assert_eq!(h.rc(&a).unwrap(), u32::MAX);
    assert!(!h.fault());
    h.force_rc_for_test(&a, u32::MAX - 1);
    let up = h.upgrade(&w).unwrap().expect("alive");
    assert_eq!(h.rc(&a).unwrap(), u32::MAX, "exactly at the maximum");
    h.force_rc_for_test(&a, 2);
    h.release(up);
    h.release(a);
    assert_eq!(h.probe(&w), WeakProbe::Dead);
}

#[test]
fn a_weak_reference_to_a_cascade_victim_dies_with_it() {
    let mut h = heap(u64::MAX);
    let child = new_obj(&mut h, vec![]);
    let w = h.downgrade(&child).unwrap();
    let parent = new_obj(&mut h, vec![child]);
    assert_eq!(h.probe(&w), WeakProbe::Live);
    h.release(parent);
    assert_eq!(
        h.probe(&w),
        WeakProbe::Dead,
        "destroyed by the parent's cascade"
    );
    assert_eq!(h.live(), 0);
}

// ---- representation sizes (actual types; the list variant is a layout model: no such object kind exists yet) ------

#[allow(dead_code)]
enum HObjMirror {
    Str(std::rc::Rc<str>),
    Comp {
        type_idx: u32,
        variant: u32,
        fields: Vec<crate::value::Value>,
    },
    Cell(crate::value::Value),
    Closure {
        func: u32,
        sig: u32,
        tenv: u32,
        caps: Vec<crate::value::Value>,
    },
    Error(std::rc::Rc<crate::resources::ErrorObj>),
}

/// A list body inline in the object: the accounted buffer (elements, admitted capacity, owner word) and one more
/// `u32`, so a 64-bit modification counter fits as the owner word plus this word without growing the object.
#[allow(dead_code)]
enum HObjWithList {
    Str(std::rc::Rc<str>),
    Comp {
        type_idx: u32,
        variant: u32,
        fields: Vec<crate::value::Value>,
    },
    Cell(crate::value::Value),
    Closure {
        func: u32,
        sig: u32,
        tenv: u32,
        caps: Vec<crate::value::Value>,
    },
    Error(std::rc::Rc<crate::resources::ErrorObj>),
    List {
        items: AccountedBuf<crate::value::Value>,
        gen_hi: u32,
    },
    Map(Vec<u8>),
}

#[test]
fn representation_sizes_are_preserved() {
    use std::mem::size_of;
    // Actual types.
    assert_eq!(size_of::<crate::value::Value>(), 16);
    assert_eq!(size_of::<crate::value::HObj>(), 40);
    assert_eq!(size_of::<Slot<crate::value::HObj>>(), 56);
    assert_eq!(size_of::<Handle>(), 12);
    assert_eq!(
        size_of::<WeakRef>(),
        12,
        "a weak reference has the size of a handle"
    );
    assert_eq!(size_of::<AccountedBuf<crate::value::Value>>(), 32);
    // Mirror fidelity, then the list variant: the object (and so every slot) keeps its size.
    assert_eq!(size_of::<HObjMirror>(), size_of::<crate::value::HObj>());
    assert_eq!(size_of::<HObjWithList>(), 40);
    assert_eq!(size_of::<Slot<HObjWithList>>(), 56);
}

// ---- shrink admission: the new buffer coexists with the old one -------------------------------------------------

/// Header 40, admitted 16 x 16 B, length 4: charge 296. The shrink target is 8 elements, a new 128-byte buffer that
/// coexists with the old 256-byte one until the move completes, so the transient admission needed is 424 bytes.
fn shrinkable(max_bytes: u64) -> (Heap<B>, Handle) {
    let mut h = heap(max_bytes);
    let o = new_obj(&mut h, vec![]);
    h.grow(&o, 16, buf).unwrap();
    for i in 0..4 {
        push(&mut h, &o, i).unwrap();
    }
    assert_eq!(h.bytes(), 296);
    (h, o)
}

fn requested<T>(f: impl FnOnce() -> T) -> (T, Vec<u64>) {
    super::accounted::PHYSICAL_REQUEST_BYTES.with(|r| r.borrow_mut().clear());
    let out = f();
    (
        out,
        super::accounted::PHYSICAL_REQUEST_BYTES.with(|r| r.borrow().clone()),
    )
}

fn unchanged(h: &Heap<B>, o: &Handle) {
    assert_eq!(h.bytes(), 296);
    assert_eq!(admitted(h, o), 16);
    assert_eq!(
        h.get(o).unwrap().buf.as_slice(),
        &[[0, 0], [1, 1], [2, 2], [3, 3]]
    );
    assert!(!h.fault(), "a refused shrink is advisory, never a fault");
}

#[test]
fn shrink_admits_the_new_buffer_beside_the_old_one_at_the_exact_limit() {
    let (mut h, o) = shrinkable(424);
    let (r, req) = requested(|| h.shrink(&o, buf));
    assert_eq!(r, Ok(Shrink::Shrunk { from: 16, to: 8 }));
    assert_eq!(req, vec![128], "exactly one 128-byte buffer requested");
    assert_eq!(h.bytes(), 40 + 128);
    assert!(h.accounting_holds());
    h.release(o);
}

#[test]
fn shrink_one_byte_short_of_the_transient_is_refused_before_any_allocation() {
    for max in [423u64, 296] {
        let (mut h, o) = shrinkable(max);
        let (r, req) = requested(|| h.shrink(&o, buf));
        assert_eq!(r, Ok(Shrink::Refused), "max {max}");
        assert!(
            req.is_empty(),
            "max {max}: no buffer requested, got {req:?}"
        );
        unchanged(&h, &o);
        assert_eq!(h.stats().buf_shrink_byte_refusals, 1);
        assert_eq!(
            h.stats().buf_shrink_refusals,
            0,
            "not counted as an allocator refusal"
        );
        h.release(o);
    }
}

#[test]
fn shrink_counts_outstanding_reservations_and_other_live_objects() {
    // A one-byte reservation leaves 127 bytes of headroom at max 424: refused; returning it admits the shrink.
    let (mut h, o) = shrinkable(424);
    let r = h.reserve(1).unwrap();
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::Refused));
    unchanged(&h, &o);
    h.unreserve(r);
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::Shrunk { from: 16, to: 8 }));
    h.release(o);
    // Another live object charging 40 bytes: 464 admits, 463 does not.
    for (max, ok) in [(464u64, true), (463, false)] {
        let (mut h, o) = shrinkable(max);
        let other = new_obj(&mut h, vec![]);
        let r = h.shrink(&o, buf);
        if ok {
            assert_eq!(r, Ok(Shrink::Shrunk { from: 16, to: 8 }), "max {max}");
        } else {
            assert_eq!(r, Ok(Shrink::Refused), "max {max}");
        }
        h.release(other);
        h.release(o);
    }
}

#[test]
fn an_allocator_refused_shrink_keeps_everything_and_a_later_shrink_succeeds() {
    let (mut h, o) = shrinkable(424);
    h.refuse_next_buf_resize_for_test();
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::Refused));
    unchanged(&h, &o);
    assert_eq!(h.stats().buf_shrink_refusals, 1);
    assert_eq!(h.stats().buf_shrink_byte_refusals, 0);
    assert_eq!(h.shrink(&o, buf), Ok(Shrink::Shrunk { from: 16, to: 8 }));
    assert_eq!(h.bytes(), 168);
    h.release(o);
}

// ---- admission tokens: bound to their admission's heap, lifetime and byte budget ------------------------------

#[test]
fn a_token_allocates_at_most_its_admissions_bytes() {
    let mut h = heap(u64::MAX);
    let a = h.admit_bytes(48).unwrap();
    {
        let t = h.token_for(&a);
        // 48 bytes: one 32-byte buffer, then 16 more bytes, then nothing.
        let b1 = AccountedBuf::<[u64; 2]>::try_with_capacity(2, &t).unwrap();
        assert!(
            AccountedBuf::<[u64; 2]>::try_with_capacity(2, &t).is_err(),
            "32 > the 16 left"
        );
        let b2 = AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t).unwrap();
        assert!(
            AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t).is_err(),
            "budget spent"
        );
        assert!(
            AccountedBuf::<[u64; 2]>::try_with_capacity(0, &t).is_ok(),
            "an empty buffer costs nothing"
        );
        drop((b1, b2));
    }
    h.cancel(a);
    // A fresh token for a larger request than admitted is refused outright, and so is an overflowing size.
    let a = h.admit_bytes(16).unwrap();
    {
        let t = h.token_for(&a);
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(2, &t).is_err());
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(u64::MAX, &t).is_err());
    }
    h.cancel(a);
    // A reservation's token: the same rule with the reserved bytes.
    let r = h.reserve(32).unwrap();
    {
        let t = h.token_for_reservation(&r);
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(3, &t).is_err());
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(2, &t).is_ok());
    }
    h.unreserve(r);
    assert!(!h.fault() && h.accounting_holds());
}

#[test]
fn a_foreign_admission_or_reservation_gets_an_empty_token_and_latches() {
    let h = heap(u64::MAX);
    let mut other = heap(u64::MAX);
    let fa = other.admit_bytes(1 << 20).unwrap();
    {
        let t = h.token_for(&fa);
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t).is_err());
    }
    assert!(h.fault(), "foreign admission latches");
    other.cancel(fa);
    let h = heap(u64::MAX);
    let fr = other.reserve(1 << 10).unwrap();
    {
        let t = h.token_for_reservation(&fr);
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t).is_err());
    }
    assert!(h.fault(), "foreign reservation latches");
    other.unreserve(fr);
    assert!(!other.fault() && other.accounting_holds());
}

#[test]
fn an_install_whose_charge_outgrows_its_admission_keeps_exact_accounting_and_hands_back_its_result()
{
    // Deliberate misuse (storage kept past its admission's cancel) to reach the postcondition fault.
    let _misuse = super::accounted::NoCoverageCheck::new();
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    // Storage admitted (and allocated) under one admission, installed under a smaller one: a postcondition fault.
    let big = h.admit_bytes(1600).unwrap();
    let storage = AccountedBuf::try_with_capacity(100, &h.token_for(&big)).unwrap();
    h.cancel(big);
    let a = h.admit_bytes(0).unwrap();
    let r = h.install(&o, a, |p, tok| p.buf.replace(storage, tok));
    let (e, back) = r.unwrap_err();
    assert_eq!(e, HeapError::Integrity);
    assert!(
        back.is_some(),
        "the replaced storage is handed back to the caller"
    );
    assert!(h.fault(), "latched");
    assert!(
        h.accounting_holds(),
        "the byte count follows the stored charges"
    );
    std::mem::forget(o); // the run is over (latched); the handle is not released
}

// ---- cumulative physical-allocation budget of an admission or reservation ---------------------------------------

/// Bytes physically allocated by the buffers `bs` (`admitted × 16`).
fn phys(bs: &[AccountedBuf<[u64; 2]>]) -> u64 {
    bs.iter().map(|b| u64::from(b.admitted()) * 16).sum()
}

#[test]
fn tokens_of_one_admission_share_one_cumulative_budget() {
    let mut h = heap(u64::MAX);
    let a = h.admit_bytes(48).unwrap();
    let mut kept = Vec::new();
    {
        // Simultaneous tokens: 32 + 16 fit, then nothing on either token.
        let (t1, t2) = (h.token_for(&a), h.token_for(&a));
        kept.push(AccountedBuf::<[u64; 2]>::try_with_capacity(2, &t1).unwrap());
        assert!(
            AccountedBuf::<[u64; 2]>::try_with_capacity(2, &t2).is_err(),
            "32 > the 16 left"
        );
        kept.push(AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t2).unwrap());
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t1).is_err());
    }
    // Sequential reissue while the earlier allocations live: nothing left.
    for _ in 0..3 {
        let t = h.token_for(&a);
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t).is_err());
    }
    assert_eq!(phys(&kept), 48, "exactly the admitted amount");
    // Dropping the storage does not refund the budget (it was never committed): reissue still refuses.
    drop(kept);
    {
        let t = h.token_for(&a);
        assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t).is_err());
        assert!(
            AccountedBuf::<[u64; 2]>::try_with_capacity(0, &t).is_ok(),
            "an empty buffer draws nothing"
        );
    }
    h.cancel(a);
    assert!(!h.fault() && h.accounting_holds());
}

#[test]
fn partial_consumption_then_reissue_leaves_only_the_remainder() {
    let mut h = heap(u64::MAX);
    let a = h.admit_bytes(64).unwrap();
    let b1 = AccountedBuf::<[u64; 2]>::try_with_capacity(1, &h.token_for(&a)).unwrap(); // 16 drawn
    drop(b1); // a rolled-back partial step
    let t = h.token_for(&a);
    assert!(
        AccountedBuf::<[u64; 2]>::try_with_capacity(4, &t).is_err(),
        "64 > 48 left"
    );
    let b2 = AccountedBuf::<[u64; 2]>::try_with_capacity(3, &t).unwrap();
    assert_eq!(phys(std::slice::from_ref(&b2)), 48);
    drop((t, b2));
    h.cancel(a);
    // An exhausted admission (zero bytes) allocates nothing but empty buffers.
    let z = h.admit_bytes(0).unwrap();
    assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(1, &h.token_for(&z)).is_err());
    assert!(AccountedBuf::<[u64; 2]>::try_with_capacity(0, &h.token_for(&z)).is_ok());
    h.cancel(z);
}

#[test]
fn reservation_tokens_share_the_reserved_amount() {
    let mut h = heap(u64::MAX);
    let r = h.reserve(32).unwrap();
    let mut kept = Vec::new();
    for _ in 0..3 {
        let t = h.token_for_reservation(&r);
        kept.extend(AccountedBuf::<[u64; 2]>::try_with_capacity(1, &t).ok());
    }
    assert_eq!(phys(&kept), 32, "two 16-byte buffers, the third refused");
    // Storage built under a reservation is committed by `alloc` or dropped before `unreserve` (the reservation's
    // bytes cover it until then).
    drop(kept);
    h.unreserve(r);
    assert!(!h.fault());
}

#[test]
#[should_panic(expected = "exceeds charged + reserved")]
fn releasing_a_reservation_while_its_storage_lives_is_detected() {
    // The sequence the previous test used before it was corrected: the reservation is returned while storage built
    // under it is still alive. The API cannot prevent it (built buffers do not borrow the reservation); the
    // coverage check at `unreserve` detects it.
    let mut h = heap(u64::MAX);
    let r = h.reserve(32).unwrap();
    let b = AccountedBuf::<[u64; 2]>::try_with_capacity(2, &h.token_for_reservation(&r)).unwrap();
    h.unreserve(r);
    drop(b);
}

#[test]
#[should_panic(expected = "exceeds charged + reserved")]
fn cancelling_an_admission_while_its_storage_lives_is_detected() {
    let mut h = heap(u64::MAX);
    let a = h.admit_bytes(32).unwrap();
    let b = AccountedBuf::<[u64; 2]>::try_with_capacity(2, &h.token_for(&a)).unwrap();
    h.cancel(a);
    drop(b);
}

#[test]
fn growth_shrink_and_install_tokens_allocate_only_what_the_heap_admitted() {
    // Growth and shrink allocate under one heap-internal amount per step (checked by the existing growth and
    // shrink tests); an install token allocates nothing, so a swap can only install storage built beforehand.
    let mut h = heap(u64::MAX);
    let o = new_obj(&mut h, vec![]);
    let a = h.admit_bytes(1 << 20).unwrap();
    let r = h.install(&o, a, |_, tok| {
        AccountedBuf::<[u64; 2]>::try_with_capacity(1, tok).is_err()
    });
    assert_eq!(
        r.ok(),
        Some(true),
        "no allocation inside install, whatever was admitted"
    );
    let a = h.admit_bytes(0).unwrap();
    let r = h.install(&o, a, |p, tok| p.buf.detach(tok).admitted());
    assert!(
        r.is_ok() && h.accounting_holds(),
        "detaching draws nothing and reconciles the charge"
    );
    h.release(o);
    assert!(!h.fault());
}

/// `fill_within` / `extend_within_map` are all-or-nothing against the admitted capacity at its boundary
/// (zero, exact limit, limit + 1) and never allocate; a refusal leaves the buffer unchanged.
#[test]
fn fill_and_extend_within_boundaries() {
    let mut h = heap(1 << 20);
    let o = new_obj(&mut h, vec![]);
    h.grow(&o, 8, buf).unwrap();
    assert_eq!(admitted(&h, &o), 8);
    let p = h.get_mut_shared(&o).unwrap();
    let cap = p.buf.physical();
    assert_eq!(p.buf.fill_within(0, [1, 1]), Ok(()), "zero");
    assert_eq!(p.buf.len(), 0);
    assert_eq!(p.buf.fill_within(9, [1, 1]), Err(()), "limit + 1 refused");
    assert_eq!(p.buf.len(), 0, "a refusal changes nothing");
    assert_eq!(p.buf.fill_within(5, [7, 7]), Ok(()));
    assert_eq!(
        p.buf.fill_within(4, [7, 7]),
        Err(()),
        "past the limit refused"
    );
    assert_eq!(p.buf.len(), 5);
    assert_eq!(p.buf.fill_within(3, [7, 7]), Ok(()), "exact limit");
    assert_eq!(p.buf.as_slice(), &[[7, 7]; 8]);
    assert_eq!(p.buf.physical(), cap, "no allocation");
    let o2 = new_obj(&mut h, vec![]);
    h.grow(&o2, 4, buf).unwrap();
    let p = h.get_mut_shared(&o2).unwrap();
    let src = [1u64, 2, 3, 4, 5];
    assert_eq!(
        p.buf.extend_within_map(&src, |x| [*x, 0]),
        Err(()),
        "limit + 1 refused"
    );
    assert_eq!(p.buf.len(), 0, "a refusal changes nothing");
    assert_eq!(
        p.buf.extend_within_map(&src[..0], |x| [*x, 0]),
        Ok(()),
        "zero"
    );
    assert_eq!(
        p.buf.extend_within_map(&src[..4], |x| [*x, *x * 10]),
        Ok(()),
        "exact limit"
    );
    assert_eq!(p.buf.as_slice(), &[[1, 10], [2, 20], [3, 30], [4, 40]]);
    assert_eq!(
        p.buf.extend_within_map(&src[4..], |x| [*x, 0]),
        Err(()),
        "past the limit refused"
    );
    assert_eq!(p.buf.len(), 4);
    h.release(o);
    h.release(o2);
    assert_eq!(h.bytes(), 0);
}
