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

mod handle;

#[cfg(test)]
pub(crate) use handle::{lenient_scope, LenientScope};
pub(crate) use handle::{Handle, Reservation};

/// Storage-only teardown of one handle (its heap is being discarded): consumes it without touching any count. A
/// misuse can only leak (never underflow, forge or duplicate), and it is used only by run teardown.
#[inline]
pub(crate) fn discard_handle(h: Handle) {
    h.consume();
}

use std::cell::Cell;
use std::sync::atomic::{AtomicU32, Ordering};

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
        self.reserved += 1;
        self.reserved_bytes += bytes;
        Ok(Reservation::new(self.brand, bytes))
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
    pub(crate) fn unreserve(&mut self, r: Reservation) {
        let (brand, bytes) = r.parts();
        r.consume();
        if brand != self.brand {
            self.latch();
            return;
        }
        self.reserved -= 1;
        self.reserved_bytes -= bytes;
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

#[cfg(test)]
mod tests;
