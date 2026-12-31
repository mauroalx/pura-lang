//! Per-run object heap with explicit reference counts and private branded handles.
//!
//! **Contract.** Objects live in a slot table and
//! are addressed by generational, branded [`Handle`]s that are neither `Copy` nor `Clone`; every duplication (`dup`,
//! +1) and release (`release`, −1) goes through this module and is validated in release builds (brand, generation,
//! liveness), so a stale or foreign handle is rejected **deterministically** (an integrity fault), never resolved to a
//! wrong object. Brands come from a process-wide monotonic counter and are never reused (exhaustion is a controlled
//! refusal to create a heap).
//!
//! **Resources.** Objects and payload bytes are admitted by [`Reservation`]s before construction: `live + reserved ≤
//! max_objects` and `bytes + reserved_bytes ≤ max_bytes`, and every outstanding reservation is backed by a free slot or
//! by already-reserved table capacity, so [`Heap::alloc`] neither fails for lack of storage nor reallocates.
//!
//! **Destruction.** When a count reaches zero the object is destroyed at once by an iterative cascade whose pending
//! list is threaded through the dying slots (`next_dying`); freeing a slot sets a bit in pre-sized bitmaps. The cascade
//! therefore performs **no allocation** (no free-list push, no worklist, no temporary) and cannot fail except by
//! latching an integrity fault on an invalid edge, after which it still finishes the remaining valid edges.
//!
//! **Allocation policy.** Lowest free index first (hierarchical 64-ary bitmaps: O(log₆₄ n) per allocation and free),
//! so the table's tail empties and can be truncated by [`Heap::reclaim_idle`]. Truncation never resets generations: a
//! per-block (64 slots) generation floor only ever rises, and a regrown slot starts at its block's floor. A slot whose
//! generation is exhausted is retired (never reused, never truncated).
//!
//! The interpreter's heap values (`value`), the native context and result export use this heap; the module itself is
//! self-contained and generic over the object payload.

// Some items are exercised only by the unit tests.
#![allow(dead_code)]

mod accounted;
mod handle;

pub(crate) use accounted::{growth_target, Body, MAX_ELEMENTS};
// The accounted buffer is the storage of resizable object bodies; no object kind uses it yet, only the tests.
#[allow(unused_imports)]
pub(crate) use accounted::AccountedBuf;
#[cfg(test)]
pub(crate) use accounted::NoCoverageCheck;
#[cfg(test)]
pub(crate) use handle::{lenient_scope, LenientScope};
pub(crate) use handle::{ByteAdmission, Handle, Reservation, WeakRef};

/// Proof that a capacity change was admitted and committed by the heap: only this module can construct it, and an
/// accounted buffer changes its admitted capacity only when given one, so the stored charge of an object can change
/// only together with the heap's byte count.
///
/// A token is bound to the admission or reservation it was issued for (it borrows it, so the admission can be neither
/// cancelled nor installed while the token lives), and draws from that admission's single cumulative byte counter:
/// every physical buffer allocation made with any token of the admission first draws its bytes and is refused if the
/// total would exceed the admitted amount. Reissuing a token does not restore drawn bytes, and dropping storage before
/// commit does not refund them. Only this module issues tokens, after checking the admission's heap identity.
pub(crate) struct CapacityToken<'a> {
    budget: Budget<'a>,
}

/// Where a token's bytes are drawn from.
enum Budget<'a> {
    /// The cumulative counter of an admission or reservation, shared by every token issued for it, so reissuing a
    /// token never restores bytes already drawn.
    Shared { drawn: &'a Cell<u64>, limit: u64 },
    /// A heap-internal one-shot amount (a growth or shrink step the heap admitted itself; zero for installs).
    Local(Cell<u64>),
}

impl CapacityToken<'_> {
    /// A heap-internal token for one physical step of `budget` bytes.
    fn with_budget(budget: u64) -> CapacityToken<'static> {
        CapacityToken {
            budget: Budget::Local(Cell::new(budget)),
        }
    }

    /// Draws `bytes` from the token's budget, or refuses (drawing nothing). For an admission or reservation the
    /// draw is cumulative over every token ever issued for it.
    pub(crate) fn draw(&self, bytes: u64) -> Result<(), ()> {
        match &self.budget {
            Budget::Shared { drawn, limit } => {
                let total = drawn
                    .get()
                    .checked_add(bytes)
                    .filter(|t| t <= limit)
                    .ok_or(())?;
                drawn.set(total);
            }
            Budget::Local(left) => left.set(left.get().checked_sub(bytes).ok_or(())?),
        }
        Ok(())
    }
}

/// The outcome of [`Heap::grow`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Grow {
    /// The admitted capacity already holds the requested length; nothing changed.
    Kept,
    /// The admitted capacity grew from `from` to `to` elements; the heap's byte count grew by `(to − from) × e`.
    Grown { from: u64, to: u64 },
}

/// The outcome of [`Heap::shrink`] (advisory: never an error).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shrink {
    /// The shrink policy does not apply (capacity below 16, or more than a quarter in use); nothing changed.
    NotNeeded,
    /// The allocator refused the smaller storage; the old storage and every count are kept.
    Refused,
    /// The admitted capacity shrank from `from` to `to` elements, and the byte count by `(from − to) × e`.
    Shrunk { from: u64, to: u64 },
}

/// The state of a weak reference's target, as seen by [`Heap::probe`] (which never latches).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WeakProbe {
    /// The object the reference names is alive.
    Live,
    /// The object was destroyed (its slot is free, reused at a later generation, truncated or retired).
    Dead,
    /// The reference was made by another heap.
    Foreign,
}

/// Storage-only teardown of one handle (its heap is being discarded): consumes it without touching any count. A
/// misuse can only leak (never underflow, forge or duplicate), and it is used only by run teardown.
#[inline]
pub(crate) fn discard_handle(h: Handle) {
    h.consume();
}

use std::cell::Cell;
use std::sync::atomic::{AtomicU32, Ordering};

#[cfg(test)]
thread_local! {
    /// Test-only: the slot indices destroyed by cascades on this thread, in destruction order.
    pub(crate) static DESTROYED: std::cell::RefCell<Vec<u32>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// An object payload: what one heap slot holds.
pub(crate) trait Payload: Sized {
    /// Payload bytes charged to the heap's byte budget (allocated capacity, not logical length).
    fn charged_bytes(&self) -> u64;
    /// Consumes the payload, giving each owned child handle to `sink` exactly once (destruction and teardown).
    fn release_children(self, sink: &mut dyn FnMut(Handle));
}

/// A refused or failed heap operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HeapError {
    /// The live + reserved object count would exceed `max_objects`, or the slot index space is exhausted.
    ObjectLimit,
    /// The payload bytes would exceed `max_bytes`.
    ByteLimit,
    /// The allocator refused table or bitmap growth.
    Storage,
    /// A stale, foreign or otherwise invalid handle or reservation; also latched in [`Heap::fault`].
    Integrity,
    /// A reference count would overflow `u32`.
    CountOverflow,
    /// The process-wide heap identity space is exhausted (controlled refusal; identities are never reused).
    BrandsExhausted,
}

/// Admission limits of one heap.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HeapLimits {
    pub max_objects: u32,
    pub max_bytes: u64,
}

/// Counters for evidence and tests.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct HeapStats {
    pub allocs: u64,
    pub frees: u64,
    pub retired: u64,
    pub shrinks: u64,
    pub shrink_refusals: u64,
    /// Accounted-buffer resizes, by outcome (path discrimination for tests and evidence).
    pub buf_grows: u64,
    pub buf_grow_byte_refusals: u64,
    pub buf_grow_storage_refusals: u64,
    pub buf_shrinks: u64,
    /// Shrinks refused by the allocator.
    pub buf_shrink_refusals: u64,
    /// Shrinks refused because the new buffer did not fit beside the old one.
    pub buf_shrink_byte_refusals: u64,
    pub buf_releases: u64,
}

const NONE: u32 = u32::MAX;
/// Slot capacity below which the table is never shrunk.
const SLOT_FLOOR: usize = 256;

static NEXT_BRAND: AtomicU32 = AtomicU32::new(1);

/// Takes the next identity from `counter`, refusing (never wrapping) at exhaustion.
fn next_brand(counter: &AtomicU32) -> Result<u32, HeapError> {
    counter
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |b| {
            if b == NONE {
                None
            } else {
                Some(b + 1)
            }
        })
        .map_err(|_| HeapError::BrandsExhausted)
}

/// Hierarchical 64-ary bitset: level 0 has one bit per index; bit `b` of word `j` at level `k` is set iff word
/// `64·j + b` of level `k − 1` is non-zero. The top level has exactly one word.
struct HBits {
    levels: Vec<Vec<u64>>,
}

impl HBits {
    fn new() -> HBits {
        HBits { levels: Vec::new() }
    }

    /// Words per level for `n` indices (at least one level of one word).
    fn shape(n: usize) -> Vec<usize> {
        let mut sizes = Vec::new();
        let mut s = n.div_ceil(64).max(1);
        loop {
            sizes.push(s);
            if s == 1 {
                break;
            }
            s = s.div_ceil(64);
        }
        sizes
    }

    /// Ensures room for indices `0..n`. Fallible; on failure nothing changes.
    fn ensure(&mut self, n: usize) -> Result<(), HeapError> {
        let sizes = Self::shape(n);
        if sizes.len() <= self.levels.len()
            && sizes.iter().zip(&self.levels).all(|(s, l)| l.len() >= *s)
        {
            return Ok(());
        }
        // Reserve every allocation first, then commit (failure leaves the bitset unchanged).
        let mut fresh: Vec<Vec<u64>> = Vec::new();
        fresh
            .try_reserve_exact(sizes.len().saturating_sub(self.levels.len()))
            .map_err(|_| HeapError::Storage)?;
        for (k, &s) in sizes.iter().enumerate() {
            if let Some(l) = self.levels.get_mut(k) {
                l.try_reserve_exact(s.saturating_sub(l.len()))
                    .map_err(|_| HeapError::Storage)?;
            } else {
                let mut l: Vec<u64> = Vec::new();
                l.try_reserve_exact(s).map_err(|_| HeapError::Storage)?;
                fresh.push(l);
            }
        }
        self.levels
            .try_reserve_exact(fresh.len())
            .map_err(|_| HeapError::Storage)?;
        let old_levels = self.levels.len();
        self.levels.extend(fresh);
        for (k, &s) in sizes.iter().enumerate() {
            let l = &mut self.levels[k];
            if l.len() < s {
                l.resize(s, 0); // capacity reserved above: no allocation
            }
        }
        // Levels added on top summarize the level below from scratch.
        for k in old_levels.max(1)..sizes.len() {
            let (below, rest) = self.levels.split_at_mut(k);
            let below = &below[k - 1];
            for (j, w) in rest[0].iter_mut().enumerate() {
                let mut v = 0u64;
                for b in 0..64 {
                    if below.get(j * 64 + b).is_some_and(|x| *x != 0) {
                        v |= 1 << b;
                    }
                }
                *w = v;
            }
        }
        Ok(())
    }

    #[inline]
    fn set(&mut self, i: usize) {
        let mut w = i >> 6;
        let mut bit = i & 63;
        for k in 0..self.levels.len() {
            let word = &mut self.levels[k][w];
            let was_zero = *word == 0;
            *word |= 1 << bit;
            if !was_zero {
                return;
            }
            bit = w & 63;
            w >>= 6;
        }
    }

    #[inline]
    fn clear(&mut self, i: usize) {
        let mut w = i >> 6;
        let mut bit = i & 63;
        for k in 0..self.levels.len() {
            let word = &mut self.levels[k][w];
            *word &= !(1 << bit);
            if *word != 0 {
                return;
            }
            bit = w & 63;
            w >>= 6;
        }
    }

    fn get(&self, i: usize) -> bool {
        self.levels
            .first()
            .and_then(|l| l.get(i >> 6))
            .is_some_and(|w| w & (1 << (i & 63)) != 0)
    }

    fn first_set(&self) -> Option<usize> {
        let top = self.levels.len().checked_sub(1)?;
        let mut j = 0usize;
        for k in (0..=top).rev() {
            let w = self.levels[k][j];
            if w == 0 {
                return None;
            }
            j = j * 64 + w.trailing_zeros() as usize;
        }
        Some(j)
    }

    fn last_set(&self) -> Option<usize> {
        let top = self.levels.len().checked_sub(1)?;
        let mut j = 0usize;
        for k in (0..=top).rev() {
            let w = self.levels[k][j];
            if w == 0 {
                return None;
            }
            j = j * 64 + (63 - w.leading_zeros() as usize);
        }
        Some(j)
    }

    /// Total words held (retained metadata).
    fn words(&self) -> usize {
        self.levels.iter().map(Vec::capacity).sum()
    }
}

struct Slot<P> {
    /// The generation the slot's current object carries, or (when free) the next generation it will issue.
    gen: u32,
    rc: u32,
    next_dying: u32,
    payload: Option<P>,
}

/// One run's object heap.
pub(crate) struct Heap<P: Payload> {
    slots: Vec<Slot<P>>,
    /// Bit set ⇔ slot free and allocatable.
    free: HBits,
    /// Bit set ⇔ slot live or retired (the table can be truncated only above the last set bit).
    used: HBits,
    free_count: usize,
    /// Generation floor per block of 64 slot indices; only ever rises.
    floors: Vec<u32>,
    brand: u32,
    live: u32,
    reserved: u32,
    bytes: u64,
    reserved_bytes: u64,
    limits: HeapLimits,
    fault: Cell<bool>,
    stats: HeapStats,
    /// Slot indices `[0, covered)` are backed by slot-table capacity **and** by sized bitmaps and floors. Only covered
    /// capacity counts as reservation backing, so a partially failed growth can never be mistaken for backing.
    covered: usize,
    #[cfg(test)]
    fail_growth_step: Option<u8>,
    /// Test seam: the next physical resize of an accounted buffer is refused (allocator-failure path).
    #[cfg(test)]
    fail_buf_physical: bool,
}

impl<P: Payload> Heap<P> {
    /// A new heap with a fresh process-unique identity.
    pub(crate) fn new(limits: HeapLimits) -> Result<Heap<P>, HeapError> {
        let brand = next_brand(&NEXT_BRAND)?;
        Ok(Heap {
            slots: Vec::new(),
            free: HBits::new(),
            used: HBits::new(),
            free_count: 0,
            floors: Vec::new(),
            brand,
            live: 0,
            reserved: 0,
            bytes: 0,
            reserved_bytes: 0,
            limits,
            fault: Cell::new(false),
            stats: HeapStats::default(),
            covered: 0,
            #[cfg(test)]
            fail_growth_step: None,
            #[cfg(test)]
            fail_buf_physical: false,
        })
    }

    /// Whether an integrity fault has been latched.
    #[inline(always)]
    pub(crate) fn fault(&self) -> bool {
        self.fault.get()
    }

    #[inline(always)]
    /// Test seam: one unaccounted decrement of `h`'s count (defect injection: a lost reference), `h` itself kept.
    #[cfg(test)]
    pub(crate) fn defect_decrement_for_test(&mut self, h: &Handle) {
        let (i, g, b) = h.parts();
        self.release(Handle::new(i, g, b));
    }

    /// Test seam: latches an integrity fault (defect injection).
    #[cfg(test)]
    pub(crate) fn latch_for_test(&self) {
        self.latch();
    }

    /// Latches an integrity fault (the run reports `HeapIntegrity` at its end): for a broken internal invariant detected
    /// outside the heap (format v9: an open upvalue whose register is not a value when it is closed).
    pub(crate) fn latch_fault(&self) {
        self.latch();
    }

    fn latch(&self) {
        self.fault.set(true);
    }

    pub(crate) fn live(&self) -> u32 {
        self.live
    }
    pub(crate) fn bytes(&self) -> u64 {
        self.bytes
    }
    pub(crate) fn stats(&self) -> HeapStats {
        self.stats
    }

    /// Retained metadata in bytes: slot table capacity, both bitmaps and the generation floors.
    pub(crate) fn metadata_bytes(&self) -> u64 {
        (self.slots.capacity() * std::mem::size_of::<Slot<P>>()
            + (self.free.words() + self.used.words()) * 8
            + self.floors.capacity() * 4) as u64
    }

    /// Reserves one object slot and `bytes` payload bytes. Admission and all table growth happen here; a refusal
    /// changes nothing.
    pub(crate) fn reserve(&mut self, bytes: u64) -> Result<Reservation, HeapError> {
        #[cfg(test)]
        self.check_coverage("reserve");
        self.admit_one(bytes)?;
        self.reserved += 1;
        self.reserved_bytes += bytes;
        Ok(Reservation::new(self.brand, bytes))
    }

    /// The admission of one more object reservation of `bytes` payload bytes, shared by [`Heap::reserve`] and
    /// [`Heap::admit_transient`] so that the two cannot diverge: object count, then bytes, then the backing growth when
    /// the free slots and fresh capacity do not cover one more allocation. Records nothing; a refusal changes nothing
    /// (the growth itself is all-or-nothing).
    #[inline(always)]
    fn admit_one(&mut self, bytes: u64) -> Result<(), HeapError> {
        let objects = self
            .live
            .checked_add(self.reserved)
            .and_then(|n| n.checked_add(1))
            .ok_or(HeapError::ObjectLimit)?;
        if objects > self.limits.max_objects {
            return Err(HeapError::ObjectLimit);
        }
        let total_bytes = self
            .bytes
            .checked_add(self.reserved_bytes)
            .and_then(|n| n.checked_add(bytes))
            .ok_or(HeapError::ByteLimit)?;
        if total_bytes > self.limits.max_bytes {
            return Err(HeapError::ByteLimit);
        }
        let backed = self.free_count + (self.covered - self.slots.len());
        if backed < self.reserved as usize + 1 {
            self.grow_for(self.reserved as usize + 1)?;
        }
        Ok(())
    }

    /// L2: the admission of [`Heap::reserve`]`(bytes)` immediately followed by [`Heap::unreserve`] of that
    /// reservation, without recording it: the same refusals in the same order (object count, bytes, then the backing
    /// growth when the free slots and fresh capacity do not cover one more allocation, with the same growth), and the
    /// counts end as after the pair (unchanged). Only for a reservation that would be returned at once, with nothing in
    /// between.
    #[inline(always)]
    pub(crate) fn admit_transient(&mut self, bytes: u64) -> Result<(), HeapError> {
        #[cfg(test)]
        self.check_coverage("reserve");
        self.admit_one(bytes)?;
        #[cfg(test)]
        {
            TRANSIENT_ADMISSIONS.with(|c| c.set(c.get() + 1));
            self.check_coverage("unreserve");
        }
        Ok(())
    }

    /// The byte admission of storage that exists only for a moment beside what is charged and reserved (the copy of a
    /// built text into the shared string the heap will hold, while the reservation still covers the buffer it is copied
    /// from): `bytes` more must fit under `max_bytes`. Records nothing and changes nothing; it admits no object.
    pub(crate) fn admit_transient_bytes(&self, bytes: u64) -> Result<(), HeapError> {
        let total = self
            .bytes
            .checked_add(self.reserved_bytes)
            .and_then(|n| n.checked_add(bytes))
            .ok_or(HeapError::ByteLimit)?;
        if total > self.limits.max_bytes {
            return Err(HeapError::ByteLimit);
        }
        Ok(())
    }

    /// Run teardown: every reservation is resolved inside the operation that made it (committed by `alloc` or
    /// returned by `unreserve`), so a reservation still outstanding when the run ends means trusted code broke that
    /// contract (for example by leaking an admission's builder, which safe Rust permits). The heap latches its
    /// integrity fault, so the run ends as an integrity error; until then the leaked reservation stayed charged
    /// against the run's limits (an over-charge, never an unaccounted allocation).
    pub(crate) fn latch_if_reservations_outstanding(&mut self) {
        if self.reserved != 0 || self.reserved_bytes != 0 {
            self.latch();
        }
    }

    /// Test-only: the reserved object count and reserved payload bytes.
    #[cfg(test)]
    pub(crate) fn reserved_for_test(&self) -> (u32, u64) {
        (self.reserved, self.reserved_bytes)
    }

    /// Makes `wanted` allocations possible without further growth (free slots plus fresh capacity, with bitmaps and
    /// floors sized for every index that can be issued).
    #[cold]
    fn grow_for(&mut self, wanted: usize) -> Result<(), HeapError> {
        let fresh = wanted.saturating_sub(self.free_count);
        let len = self.slots.len();
        let target = len.checked_add(fresh).ok_or(HeapError::ObjectLimit)?;
        if target > NONE as usize {
            return Err(HeapError::ObjectLimit); // index space (u32::MAX is the list sentinel)
        }
        if target <= self.covered {
            return Ok(());
        }
        let cap = self
            .covered
            .saturating_mul(2)
            .max(SLOT_FLOOR)
            .max(target)
            .min(NONE as usize);
        // Every metadata structure is sized for `cap` before the slot table, and `covered` advances only after all of
        // them succeed: a failure at any step leaves `covered` unchanged (extra reserved capacity is harmless).
        self.inject_growth_failure(0)?;
        self.free.ensure(cap)?;
        self.inject_growth_failure(1)?;
        self.used.ensure(cap)?;
        self.inject_growth_failure(2)?;
        let blocks = cap.div_ceil(64);
        if self.floors.len() < blocks {
            self.floors
                .try_reserve_exact(blocks - self.floors.len())
                .map_err(|_| HeapError::Storage)?;
            self.floors.resize(blocks, 0);
        }
        self.inject_growth_failure(3)?;
        if cap > self.slots.capacity() {
            self.slots
                .try_reserve_exact(cap - len)
                .map_err(|_| HeapError::Storage)?;
        }
        self.covered = cap;
        Ok(())
    }

    #[inline]
    fn inject_growth_failure(&mut self, step: u8) -> Result<(), HeapError> {
        #[cfg(test)]
        if self.fail_growth_step == Some(step) {
            self.fail_growth_step = None;
            return Err(HeapError::Storage);
        }
        let _ = step;
        Ok(())
    }

    /// Returns an unused reservation. A foreign reservation is an integrity fault and changes no count.
    /// Test instrumentation: every live accounted buffer is covered by charged or reserved bytes. Checked at each
    /// admission decision and after each cancel or unreserve (single-heap tests; see `accounted::COVERAGE_CHECK`).
    #[cfg(test)]
    fn check_coverage(&self, at: &str) {
        if accounted::COVERAGE_CHECK.with(|c| c.get()) {
            let live = accounted::LIVE_BUF_BYTES.with(|l| l.get());
            let covered = self.bytes.saturating_add(self.reserved_bytes);
            assert!(
                live <= covered,
                "{at}: live accounted storage {live} B exceeds charged + reserved {covered} B"
            );
        }
    }

    /// Returns an unused reservation. Contract: storage built with a token of `r` is committed (by `alloc`, which
    /// consumes `r`) or dropped before `r` is returned (checked in test builds, as for `cancel`).
    pub(crate) fn unreserve(&mut self, r: Reservation) {
        let (brand, bytes) = r.parts();
        r.consume();
        if brand != self.brand {
            self.latch();
            return;
        }
        self.reserved -= 1;
        self.reserved_bytes -= bytes;
        #[cfg(test)]
        self.check_coverage("unreserve");
    }

    /// Allocates `payload` into the slot guaranteed by `r`. Cannot fail for lack of storage. A foreign reservation, or
    /// a payload larger than the reserved bytes, is an integrity fault: the payload is handed back to the caller (whose
    /// child handles it must release) and no count changes, except that an own reservation is returned.
    pub(crate) fn alloc(&mut self, r: Reservation, payload: P) -> Result<Handle, (HeapError, P)> {
        let (brand, bytes) = r.parts();
        if brand != self.brand {
            r.consume();
            self.latch();
            return Err((HeapError::Integrity, payload));
        }
        let charged = payload.charged_bytes();
        if charged > bytes {
            self.unreserve(r);
            self.latch();
            return Err((HeapError::Integrity, payload));
        }
        r.consume();
        let idx = if let Some(i) = self.free.first_set() {
            self.free.clear(i);
            self.free_count -= 1;
            i
        } else {
            let i = self.slots.len();
            let gen = self.floors[i / 64];
            // Capacity, bitmaps and floors were reserved by `reserve`: no reallocation here.
            self.slots.push(Slot {
                gen,
                rc: 0,
                next_dying: NONE,
                payload: None,
            });
            i
        };
        self.used.set(idx);
        let s = &mut self.slots[idx];
        s.rc = 1;
        s.payload = Some(payload);
        let gen = s.gen;
        self.reserved -= 1;
        self.reserved_bytes -= bytes;
        self.bytes += charged;
        self.live += 1;
        self.stats.allocs += 1;
        Ok(Handle::new(idx as u32, gen, self.brand))
    }

    /// Validates a handle against this heap: brand, index, generation, liveness. Invalid ⇒ latched integrity fault.
    #[inline]
    /// The slot index of `h` (validated like every access; an invalid handle latches the fault). For a read-only
    /// traversal that must recognize shared objects (result export).
    pub(crate) fn index_of(&self, h: &Handle) -> Result<u32, HeapError> {
        self.slot_of(h).map(|i| i as u32)
    }

    /// The live payload at slot `i`, for an index returned by [`Heap::index_of`] on this heap with no mutation since
    /// (`None` if the slot is not live: never for such an index).
    pub(crate) fn get_at(&self, i: u32) -> Option<&P> {
        self.slots.get(i as usize)?.payload.as_ref()
    }

    fn slot_of(&self, h: &Handle) -> Result<usize, HeapError> {
        let (idx, gen, brand) = h.parts();
        match self.slots.get(idx as usize) {
            Some(s) if brand == self.brand && s.gen == gen && s.payload.is_some() => {
                Ok(idx as usize)
            }
            _ => {
                self.latch();
                Err(HeapError::Integrity)
            }
        }
    }

    /// Reads the object behind `h`.
    #[inline]
    pub(crate) fn get(&self, h: &Handle) -> Result<&P, HeapError> {
        let i = self.slot_of(h)?;
        Ok(self.slots[i].payload.as_ref().expect("validated live slot"))
    }

    /// The object behind `h` for in-place mutation if `h` is its only reference (copy-on-write), else `None`.
    pub(crate) fn get_unique_mut(&mut self, h: &Handle) -> Result<Option<&mut P>, HeapError> {
        let i = self.slot_of(h)?;
        let s = &mut self.slots[i];
        Ok(if s.rc == 1 { s.payload.as_mut() } else { None })
    }

    /// Mutable access to a live object's payload regardless of sharing (identity-bearing mutable objects: cells). The
    /// caller must not move handles out of the payload except by replacing them with values it owns.
    pub(crate) fn get_mut_shared(&mut self, h: &Handle) -> Result<&mut P, HeapError> {
        let i = self.slot_of(h)?;
        Ok(self.slots[i]
            .payload
            .as_mut()
            .expect("live slot has a payload"))
    }

    /// The reference count of the object behind `h`.
    pub(crate) fn rc(&self, h: &Handle) -> Result<u32, HeapError> {
        let i = self.slot_of(h)?;
        Ok(self.slots[i].rc)
    }

    /// A second reference to the object behind `h` (+1, validated). Overflow refuses without changing the count.
    #[inline]
    /// A new reference to a child held inside the payload of the live object `h`; `pick` selects the child handle.
    /// Duplication of a handle stays inside the heap module (no copy of a handle ever exists outside it).
    pub(crate) fn dup_child(
        &mut self,
        h: &Handle,
        pick: impl FnOnce(&P) -> Option<&Handle>,
    ) -> Result<Handle, HeapError> {
        let i = self.slot_of(h)?;
        let (idx, gen, brand) = {
            let p = self.slots[i]
                .payload
                .as_ref()
                .expect("live slot has a payload");
            pick(p).ok_or(HeapError::Integrity)?.parts()
        };
        let child = Handle::new(idx, gen, brand);
        match self.dup(&child) {
            Ok(d) => {
                child.consume();
                Ok(d)
            }
            Err(e) => {
                child.consume();
                Err(e)
            }
        }
    }

    /// The slot index of the object a counted child reference of `h` names (`pick` selects it), both handles validated
    /// (format v9: a closure's captured cell). Valid for [`Heap::get_at`], [`Heap::get_at_mut`] and
    /// [`Heap::dup_child_at`] until the next release.
    pub(crate) fn child_index(
        &self,
        h: &Handle,
        pick: impl FnOnce(&P) -> Option<&Handle>,
    ) -> Result<u32, HeapError> {
        let i = self.slot_of(h)?;
        let p = self.slots[i]
            .payload
            .as_ref()
            .expect("live slot has a payload");
        let c = pick(p).ok_or(HeapError::Integrity)?;
        self.slot_of(c).map(|j| j as u32)
    }

    /// Mutable access to the live payload at slot `i` (an index from [`Heap::index_of`] or [`Heap::child_index`] with
    /// no release since), regardless of sharing: identity-bearing mutable objects only (cells).
    pub(crate) fn get_at_mut(&mut self, i: u32) -> Option<&mut P> {
        self.slots.get_mut(i as usize)?.payload.as_mut()
    }

    /// [`Heap::dup_child`] for the parent at slot `i` (an index from [`Heap::index_of`] or [`Heap::child_index`] with
    /// no release since).
    pub(crate) fn dup_child_at(
        &mut self,
        i: u32,
        pick: impl FnOnce(&P) -> Option<&Handle>,
    ) -> Result<Handle, HeapError> {
        let (idx, gen, brand) = {
            let p = self
                .slots
                .get(i as usize)
                .and_then(|s| s.payload.as_ref())
                .ok_or(HeapError::Integrity)?;
            pick(p).ok_or(HeapError::Integrity)?.parts()
        };
        let child = Handle::new(idx, gen, brand);
        let r = self.dup(&child);
        child.consume();
        r
    }

    // Inlined into its callers: out of line, the result is returned through memory as three 32-bit stores and a
    // caller that reads two of them as one 64-bit load stalls on a blocked store-to-load forward (measured on every
    // native call that duplicates a string argument).
    #[inline(always)]
    pub(crate) fn dup(&mut self, h: &Handle) -> Result<Handle, HeapError> {
        let i = self.slot_of(h)?;
        let s = &mut self.slots[i];
        s.rc = s.rc.checked_add(1).ok_or(HeapError::CountOverflow)?;
        let (idx, gen, brand) = h.parts();
        Ok(Handle::new(idx, gen, brand))
    }

    /// Ends one reference (−1, validated); destroys the object and every object only it kept alive. Infallible in
    /// signature: an invalid handle or a count underflow latches an integrity fault.
    #[inline]
    pub(crate) fn release(&mut self, h: Handle) {
        let Ok(i) = self.slot_of(&h) else {
            h.consume();
            return;
        };
        h.consume();
        let s = &mut self.slots[i];
        if s.rc == 0 {
            self.latch();
            return;
        }
        s.rc -= 1;
        if s.rc == 0 {
            self.cascade(i);
        }
    }

    /// Destroys the object in slot `first` and, transitively, every object whose count reaches zero. The pending list
    /// is threaded through the dying slots; nothing is allocated.
    #[inline(never)]
    fn cascade(&mut self, first: usize) {
        let brand = self.brand;
        let mut head = first as u32;
        self.slots[first].next_dying = NONE;
        while head != NONE {
            let cur = head as usize;
            #[cfg(test)]
            DESTROYED.with(|d| d.borrow_mut().push(cur as u32));
            head = self.slots[cur].next_dying;
            let payload = self.slots[cur]
                .payload
                .take()
                .expect("dying slot holds its payload");
            let charged = payload.charged_bytes();
            {
                let s = &mut self.slots[cur];
                if s.gen == u32::MAX {
                    // Generation space exhausted: retire (never reissue this index; keeps the `used` bit).
                    self.stats.retired += 1;
                } else {
                    s.gen += 1;
                    self.used.clear(cur);
                    self.free.set(cur);
                    self.free_count += 1;
                }
            }
            self.live -= 1;
            self.bytes -= charged;
            self.stats.frees += 1;
            let slots = &mut self.slots;
            let fault = &self.fault;
            payload.release_children(&mut |child: Handle| {
                let (idx, gen, b) = child.parts();
                child.consume();
                match slots.get_mut(idx as usize) {
                    Some(s) if b == brand && s.gen == gen && s.payload.is_some() => {
                        if s.rc == 0 {
                            fault.set(true);
                        } else {
                            s.rc -= 1;
                            if s.rc == 0 {
                                s.next_dying = head;
                                head = idx;
                            }
                        }
                    }
                    _ => fault.set(true),
                }
            });
        }
    }

    /// Grows the accounted buffer that `pick` selects inside the live object `h` so that it admits at least `need`
    /// elements. Order, each step before any effect of the next:
    ///
    /// 1. `h` is resolved once (an invalid handle latches the fault: `Integrity`); `pick` must select a buffer, and
    ///    `need` must not exceed [`MAX_ELEMENTS`] (the caller checks the structural length bound first); either
    ///    violation is a latched `Integrity` fault with nothing changed.
    /// 2. Logical admission: the first of the geometric candidates of [`growth_target`] whose new buffer fits while the
    ///    old one is still charged (`bytes + reserved_bytes + c × e ≤ max_bytes`, checked arithmetic). None fits:
    ///    `ByteLimit`, nothing changed.
    /// 3. Physical allocation, fallible (`try_reserve_exact`): a refusal is `Storage`, nothing changed (the buffer is
    ///    intact and nothing was charged); there is no retry with a smaller candidate.
    /// 4. Commit: the buffer records the new admitted capacity (with the heap's [`CapacityToken`]) and the byte count
    ///    moves by `(c − L) × e`, so the object's stored charge and the heap's byte count change together.
    pub(crate) fn grow(
        &mut self,
        h: &Handle,
        need: u64,
        pick: impl FnOnce(&mut P) -> Option<&mut dyn Body>,
    ) -> Result<Grow, HeapError> {
        #[cfg(test)]
        self.check_coverage("grow");
        let i = self.slot_of(h)?;
        let room = self.headroom();
        #[cfg(test)]
        let refuse_physical = std::mem::take(&mut self.fail_buf_physical);
        #[cfg(not(test))]
        let refuse_physical = false;
        let bytes = self.bytes;
        let payload = self.slots[i].payload.as_mut().expect("validated live slot");
        let outcome = match pick(payload) {
            None => Err(HeapError::Integrity),
            Some(body) => {
                let (l, e) = (body.admitted(), body.elem_bytes());
                if need <= l {
                    Ok(Grow::Kept)
                } else if need > MAX_ELEMENTS {
                    Err(HeapError::Integrity)
                } else {
                    match growth_target(l, need, e, room) {
                        None => Err(HeapError::ByteLimit),
                        Some(c) => {
                            // `l × e` is part of `bytes` (it was admitted), and `c × e ≤ room ≤ max_bytes`.
                            let next = l
                                .checked_mul(e)
                                .and_then(|old| bytes.checked_sub(old))
                                .and_then(|b| c.checked_mul(e).and_then(|new| b.checked_add(new)));
                            match next {
                                None => Err(HeapError::Integrity),
                                Some(next) => {
                                    // The test seam stands in for an allocator refusal on the same path.
                                    let token = CapacityToken::with_budget(c.saturating_mul(e));
                                    let physical = if refuse_physical {
                                        Err(())
                                    } else {
                                        body.try_reserve_physical(c, &token)
                                    };
                                    match physical {
                                        Err(()) => Err(HeapError::Storage),
                                        Ok(()) => {
                                            body.set_admitted(c, &token);
                                            Ok((Grow::Grown { from: l, to: c }, next))
                                        }
                                    }
                                }
                            }
                            .map(|(g, next)| {
                                self.bytes = next;
                                g
                            })
                        }
                    }
                }
            }
        };
        match outcome {
            Ok(Grow::Grown { .. }) => self.stats.buf_grows += 1,
            Err(HeapError::ByteLimit) => self.stats.buf_grow_byte_refusals += 1,
            Err(HeapError::Storage) => self.stats.buf_grow_storage_refusals += 1,
            Err(HeapError::Integrity) => self.latch(),
            _ => {}
        }
        outcome
    }

    /// Bytes still admissible: `max_bytes − bytes − reserved_bytes`. The saturation only ever yields 0 when the counts
    /// already exceed the limit (unreachable: every admission is checked), which refuses every further admission
    /// (fail closed); it never makes room that does not exist.
    pub(crate) fn headroom(&self) -> u64 {
        self.limits
            .max_bytes
            .saturating_sub(self.bytes)
            .saturating_sub(self.reserved_bytes)
    }

    /// Advisory shrink of the accounted buffer that `pick` selects inside `h`: when the admitted capacity `L` is at least
    /// 16 and at most a quarter of it is used, the elements move into a new buffer of `c = max(2 × len, 4)` elements (at
    /// most half). Order, each step before any effect of the next:
    ///
    /// 1. `h` is resolved once; `pick` must select a buffer (otherwise a latched `Integrity` fault, nothing changed).
    /// 2. Accounting: the new buffer's bytes `c × e` and the committed byte count `bytes − (L − c) × e` are computed with
    ///    checked arithmetic; an inconsistency is a latched `Integrity` fault before any change.
    /// 3. Logical admission: the new buffer coexists with the old one until the move completes, so it must fit within
    ///    the headroom (`bytes + reserved_bytes + c × e ≤ max_bytes`, outstanding reservations and every other live
    ///    object included). If it does not, the shrink is refused: `Shrink::Refused`, nothing changed, nothing latched.
    /// 4. Physical allocation, fallible; a refusal is also `Shrink::Refused` with the old storage and contents kept.
    /// 5. Commit: the admitted capacity and the byte count change together.
    ///
    /// A refused shrink is never an error: the old storage stays valid and charged.
    pub(crate) fn shrink(
        &mut self,
        h: &Handle,
        pick: impl FnOnce(&mut P) -> Option<&mut dyn Body>,
    ) -> Result<Shrink, HeapError> {
        #[cfg(test)]
        self.check_coverage("shrink");
        enum Step {
            Fault,
            NotNeeded,
            ByteRefused,
            StorageRefused,
            Shrunk { from: u64, to: u64, bytes: u64 },
        }
        let i = self.slot_of(h)?;
        let room = self.headroom();
        let bytes = self.bytes;
        #[cfg(test)]
        let refuse_physical = std::mem::take(&mut self.fail_buf_physical);
        #[cfg(not(test))]
        let refuse_physical = false;
        let payload = self.slots[i].payload.as_mut().expect("validated live slot");
        let step = match pick(payload) {
            None => Step::Fault,
            Some(body) => {
                let (l, n, e) = (body.admitted(), body.len(), body.elem_bytes());
                if l < 16 || n > l / 4 {
                    Step::NotNeeded
                } else {
                    // `n ≤ l / 4`, so `c = max(2n, 4) ≤ l / 2 < l`.
                    let c = n.saturating_mul(2).max(4);
                    let new_buf = c.checked_mul(e);
                    let next = (l - c)
                        .checked_mul(e)
                        .and_then(|freed| bytes.checked_sub(freed));
                    match (new_buf, next) {
                        (Some(new_buf), Some(next)) => {
                            if new_buf > room {
                                Step::ByteRefused
                            } else {
                                let token = CapacityToken::with_budget(c.saturating_mul(e));
                                // The test seam stands in for an allocator refusal on the same path.
                                let physical = if refuse_physical {
                                    Err(())
                                } else {
                                    body.try_shrink_physical(c, &token)
                                };
                                match physical {
                                    Err(()) => Step::StorageRefused,
                                    Ok(()) => {
                                        body.set_admitted(c, &token);
                                        Step::Shrunk {
                                            from: l,
                                            to: c,
                                            bytes: next,
                                        }
                                    }
                                }
                            }
                        }
                        _ => Step::Fault,
                    }
                }
            }
        };
        match step {
            Step::Fault => {
                self.latch();
                Err(HeapError::Integrity)
            }
            Step::NotNeeded => Ok(Shrink::NotNeeded),
            Step::ByteRefused => {
                self.stats.buf_shrink_byte_refusals += 1;
                Ok(Shrink::Refused)
            }
            Step::StorageRefused => {
                self.stats.buf_shrink_refusals += 1;
                Ok(Shrink::Refused)
            }
            Step::Shrunk { from, to, bytes } => {
                self.bytes = bytes;
                self.stats.buf_shrinks += 1;
                Ok(Shrink::Shrunk { from, to })
            }
        }
    }

    /// Releases all storage of the empty accounted buffer that `pick` selects inside `h` (the caller has released the
    /// elements first). Allocates nothing and cannot fail for lack of storage; the byte count falls by `L × e`, computed
    /// and checked before the storage is dropped. A non-empty buffer, an unresolvable `h`, no selection or an
    /// accounting inconsistency is a latched `Integrity` fault with nothing changed.
    pub(crate) fn release_capacity(
        &mut self,
        h: &Handle,
        pick: impl FnOnce(&mut P) -> Option<&mut dyn Body>,
    ) -> Result<u64, HeapError> {
        let i = self.slot_of(h)?;
        let bytes = self.bytes;
        let payload = self.slots[i].payload.as_mut().expect("validated live slot");
        let released = match pick(payload) {
            Some(body) if body.len() == 0 => {
                let accounted = body
                    .admitted()
                    .checked_mul(body.elem_bytes())
                    .and_then(|freed| bytes.checked_sub(freed).map(|next| (freed, next)));
                if accounted.is_some() {
                    body.release_physical(&CapacityToken::with_budget(0));
                }
                accounted
            }
            _ => None,
        };
        let Some((freed, next)) = released else {
            self.latch();
            return Err(HeapError::Integrity);
        };
        self.bytes = next;
        self.stats.buf_releases += 1;
        Ok(freed)
    }

    /// Admits `bytes` of payload storage that will coexist with everything currently charged (new storage of an
    /// existing object, built before its old storage is released): `bytes + reserved_bytes + bytes ≤ max_bytes`, with
    /// checked arithmetic. A refusal is `ByteLimit` and changes nothing. The admission adds to the reserved bytes until it
    /// is installed ([`Heap::install`]) or cancelled ([`Heap::cancel`]); it admits no object.
    pub(crate) fn admit_bytes(&mut self, bytes: u64) -> Result<ByteAdmission, HeapError> {
        #[cfg(test)]
        self.check_coverage("admit_bytes");
        if bytes > self.headroom() {
            return Err(HeapError::ByteLimit);
        }
        self.reserved_bytes += bytes;
        Ok(ByteAdmission::new(self.brand, bytes))
    }

    /// Returns an unused byte admission. A foreign admission is an integrity fault and changes no count.
    ///
    /// Contract: storage built with a token of `a` is installed (by `install`, which consumes `a`) or dropped before
    /// `a` is cancelled; buffers do not borrow the admission, so this order is the caller's obligation (checked in
    /// test builds at every admission decision and at each cancel and unreserve).
    pub(crate) fn cancel(&mut self, a: ByteAdmission) {
        let (brand, bytes) = a.parts();
        a.consume();
        if brand != self.brand {
            self.latch();
            return;
        }
        self.reserved_bytes -= bytes;
        #[cfg(test)]
        self.check_coverage("cancel");
    }

    /// A capacity token for building the storage of an object whose bytes `r` reserved (before `alloc`, which checks
    /// that the payload's stored charge fits the reservation).
    /// The token borrows `r` and its budget is the reserved bytes. A reservation of another heap gets an empty token
    /// (every allocation with it is refused) and latches an integrity fault.
    pub(crate) fn token_for_reservation<'r>(&self, r: &'r Reservation) -> CapacityToken<'r> {
        let (brand, bytes) = r.parts();
        if brand != self.brand {
            self.latch();
            return CapacityToken::with_budget(0);
        }
        CapacityToken {
            budget: Budget::Shared {
                drawn: r.drawn(),
                limit: bytes,
            },
        }
    }

    /// A capacity token for building storage that `a` admitted (only before it is installed or cancelled).
    /// The token borrows `a` (so `a` can be neither cancelled nor installed while it lives) and its budget is the
    /// admitted bytes. An admission of another heap gets an empty token and latches an integrity fault.
    pub(crate) fn token_for<'a>(&self, a: &'a ByteAdmission) -> CapacityToken<'a> {
        let (brand, bytes) = a.parts();
        if brand != self.brand {
            self.latch();
            return CapacityToken::with_budget(0);
        }
        CapacityToken {
            budget: Budget::Shared {
                drawn: a.drawn(),
                limit: bytes,
            },
        }
    }

    /// Commits a change of the live object `h`'s storage that `a` admitted: runs `f` on the payload (which may swap in
    /// storage built under `a`, detach or release storage, and move entries; it must not fail), then reconciles the
    /// byte count with the payload's stored charge, `bytes − before + after`, where the new charge may exceed the old
    /// by at most the admitted bytes. The admission is consumed. An unresolvable `h`, a foreign admission, or a charge
    /// that grew beyond the admission is a latched integrity fault; in the first two cases `f` does not run. On a fault
    /// after `f` ran, its result is handed back with the error, so the caller can still release what it owns; the byte
    /// count always follows the stored charges.
    pub(crate) fn install<R>(
        &mut self,
        h: &Handle,
        a: ByteAdmission,
        f: impl FnOnce(&mut P, &CapacityToken<'_>) -> R,
    ) -> Result<R, (HeapError, Option<R>)> {
        let (brand, admitted) = a.parts();
        if brand != self.brand {
            a.consume();
            self.latch();
            return Err((HeapError::Integrity, None));
        }
        let i = match self.slot_of(h) {
            Ok(i) => i,
            Err(e) => {
                self.cancel(a);
                return Err((e, None));
            }
        };
        a.consume();
        self.reserved_bytes -= admitted;
        let payload = self.slots[i].payload.as_mut().expect("validated live slot");
        let before = payload.charged_bytes();
        // `f` only installs storage built beforehand under the admission: its token allows no allocation.
        let r = f(payload, &CapacityToken::with_budget(0));
        let after = payload.charged_bytes();
        // The byte count always follows the stored charges, so accounting stays exact even if the postcondition fails;
        // a charge that grew beyond the admission is then a latched integrity fault (the run stops).
        let next = self
            .bytes
            .checked_sub(before)
            .and_then(|b| b.checked_add(after));
        match next {
            Some(b) => self.bytes = b,
            None => {
                self.latch();
                return Err((HeapError::Integrity, Some(r)));
            }
        }
        if after > before.saturating_add(admitted) {
            self.latch();
            return Err((HeapError::Integrity, Some(r)));
        }
        Ok(r)
    }

    /// The post-commit settlement of an in-place change committed with nothing admitted — exactly what
    /// [`Heap::install`] does after its closure with a zero-byte admission: the byte count follows the stored charge
    /// (`bytes − before + after`; an impossible count is a latched integrity fault), and a charge above `before` (more
    /// than the nothing admitted) is a latched integrity fault.
    pub(crate) fn settle_charge(&mut self, before: u64, after: u64) -> Result<(), HeapError> {
        match self
            .bytes
            .checked_sub(before)
            .and_then(|b| b.checked_add(after))
        {
            Some(b) => self.bytes = b,
            None => {
                self.latch();
                return Err(HeapError::Integrity);
            }
        }
        if after > before {
            self.latch();
            return Err(HeapError::Integrity);
        }
        Ok(())
    }

    /// A weak reference to the live object behind `h` (validated: an invalid handle latches the fault). It owns no count
    /// and is not charged to any limit.
    pub(crate) fn downgrade(&self, h: &Handle) -> Result<WeakRef, HeapError> {
        self.slot_of(h)?;
        let (idx, gen, brand) = h.parts();
        Ok(WeakRef::new(idx, gen, brand))
    }

    /// The state of `w`'s target. Never latches: a destroyed target is an ordinary outcome, and a foreign reference is
    /// reported as such (the caller decides; [`Heap::upgrade`] treats it as an integrity fault).
    pub(crate) fn probe(&self, w: &WeakRef) -> WeakProbe {
        let (idx, gen, brand) = w.parts();
        if brand != self.brand {
            return WeakProbe::Foreign;
        }
        match self.slots.get(idx as usize) {
            Some(s) if s.gen == gen && s.payload.is_some() => WeakProbe::Live,
            _ => WeakProbe::Dead,
        }
    }

    /// A counted reference to `w`'s target if it is alive (+1, validated), `None` if it was destroyed. A count
    /// overflow is `CountOverflow` with nothing changed; a foreign reference is a latched `Integrity` fault.
    pub(crate) fn upgrade(&mut self, w: &WeakRef) -> Result<Option<Handle>, HeapError> {
        match self.probe(w) {
            WeakProbe::Dead => Ok(None),
            WeakProbe::Foreign => {
                self.latch();
                Err(HeapError::Integrity)
            }
            WeakProbe::Live => {
                let (idx, gen, brand) = w.parts();
                let s = &mut self.slots[idx as usize];
                s.rc = s.rc.checked_add(1).ok_or(HeapError::CountOverflow)?;
                Ok(Some(Handle::new(idx, gen, brand)))
            }
        }
    }

    /// Test seam: makes the next physical resize of an accounted buffer fail (allocator refusal).
    #[cfg(test)]
    pub(crate) fn refuse_next_buf_resize_for_test(&mut self) {
        self.fail_buf_physical = true;
    }

    /// Test seam: sets the count of the live object behind `h` (defect injection, e.g. a count at its maximum).
    #[cfg(test)]
    pub(crate) fn force_rc_for_test(&mut self, h: &Handle, rc: u32) {
        let i = self.slot_of(h).expect("live handle");
        self.slots[i].rc = rc;
    }

    /// Accounting audit (tests and evidence): the byte count equals the sum of the live objects' stored charges.
    #[cfg(test)]
    pub(crate) fn accounting_holds(&self) -> bool {
        let sum: u64 = self
            .slots
            .iter()
            .filter_map(|s| s.payload.as_ref())
            .map(Payload::charged_bytes)
            .sum();
        sum == self.bytes
    }

    /// Idle reclamation: truncates the free tail of the table (raising the generation floors of the truncated
    /// blocks) and shrinks the table's capacity by the same hysteresis as register storage (only when at most a
    /// quarter is in use; fallible — a refused shrink keeps the storage). Never runs with reservations outstanding.
    pub(crate) fn reclaim_idle(&mut self) {
        if self.reserved != 0 {
            return;
        }
        let keep = self.used.last_set().map_or(0, |i| i + 1);
        let len = self.slots.len();
        if keep < len {
            for i in keep..len {
                let g = self.slots[i].gen;
                let f = &mut self.floors[i / 64];
                *f = (*f).max(g);
                self.free.clear(i);
            }
            self.free_count -= len - keep;
            self.slots.truncate(keep);
        }
        let cap = self.slots.capacity();
        let target = keep.saturating_mul(2).max(SLOT_FLOOR);
        if cap > SLOT_FLOOR && keep <= cap / 4 && target < cap {
            let mut smaller: Vec<Slot<P>> = Vec::new();
            if smaller.try_reserve_exact(target).is_ok() {
                smaller.append(&mut self.slots);
                self.slots = smaller;
                self.covered = self.covered.min(self.slots.capacity());
                self.stats.shrinks += 1;
            } else {
                self.stats.shrink_refusals += 1;
            }
        }
    }
}

impl<P: Payload> std::fmt::Debug for Heap<P> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Heap")
            .field("brand", &self.brand)
            .field("live", &self.live)
            .field("reserved", &self.reserved)
            .field("slots", &self.slots.len())
            .field("fault", &self.fault.get())
            .finish()
    }
}

impl<P: Payload> Drop for Heap<P> {
    /// Storage-only teardown: every remaining payload's child handles are consumed without counting (the whole heap is
    /// going away). Releasing the run's own handles before this point is the interpreter's teardown.
    fn drop(&mut self) {
        for s in &mut self.slots {
            if let Some(p) = s.payload.take() {
                p.release_children(&mut |h| h.consume());
            }
        }
    }
}

/// The size of one heap slot for the interpreter's object type (tests).
#[cfg(test)]
pub(crate) fn slot_size_for_test() -> usize {
    std::mem::size_of::<Slot<crate::value::HObj>>()
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_accounted;
#[cfg(test)]
mod tests_transient;

#[cfg(test)]
thread_local! {
    /// L2: transient admissions made by [`Heap::admit_transient`] (path probe).
    pub(crate) static TRANSIENT_ADMISSIONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}
