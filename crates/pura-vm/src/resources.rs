//! Errors and native resources of a run (format v6): the immutable `Error` value and the per-run handle table.
//!
//! **`Error`.** An immutable value: a message, an ordered list of stored secondary errors, a count of secondaries that
//! were not stored because of a limit, its **weight** (nodes reachable with multiplicity, itself included) and its
//! **text bytes** (message bytes with multiplicity). Both are computed once, at construction. The weight is exact: it
//! is computed with checked 64-bit arithmetic and an append never exceeds the configured `max_error_weight`. The text
//! bytes are **not** bounded by any limit (a message's length is not limited, and a shared message counts once per
//! occurrence), so their sum saturates at `u64::MAX` instead of wrapping: a saturated value is a lower bound, not an
//! exact count, and every budget comparison it enters fails closed (it exceeds every limit). The omitted count also
//! saturates (at `u32::MAX`). Appending a secondary checks the secondaries limit and the exact weight sum **before**
//! anything is allocated; an append that would exceed either stores nothing and counts the secondary as omitted (never
//! silently dropped). Destruction is iterative, so a deep chain does not use the host stack.
//!
//! **Handles.** A handle is an immediate `(type, slot, generation)`; the table maps slots to native resource state.
//! Generations start at 1 and advance with checked arithmetic when a slot is released; a slot whose generation cannot
//! advance is retired and never reused, so a stale handle can never be revalidated. Every access validates type, slot,
//! occupancy and generation first. Releasing invalidates the slot **before** the native disposal runs, so disposal is
//! effective at most once.

use std::any::Any;
use std::rc::Rc;

/// An immutable `Error` value (shared by reference counting).
#[derive(Debug)]
pub struct ErrorObj {
    message: Rc<str>,
    secondaries: Vec<Rc<ErrorObj>>,
    omitted: u32,
    weight: u64,
    text_bytes: u64,
}

impl ErrorObj {
    /// A new error with `message` and no secondaries (weight 1).
    #[must_use]
    pub fn new(message: Rc<str>) -> Self {
        let text_bytes = message.len() as u64;
        ErrorObj {
            message,
            secondaries: Vec::new(),
            omitted: 0,
            weight: 1,
            text_bytes,
        }
    }

    #[must_use]
    pub fn message(&self) -> &Rc<str> {
        &self.message
    }

    #[must_use]
    pub fn secondaries(&self) -> &[Rc<ErrorObj>] {
        &self.secondaries
    }

    #[must_use]
    pub fn omitted(&self) -> u32 {
        self.omitted
    }

    /// Nodes reachable with multiplicity, this one included.
    #[must_use]
    pub fn weight(&self) -> u64 {
        self.weight
    }

    /// Message bytes reachable with multiplicity, this one included, saturated at `u64::MAX` (a saturated value is a
    /// lower bound).
    #[must_use]
    pub fn text_bytes(&self) -> u64 {
        self.text_bytes
    }

    /// An error with the given parts, for tests of values no run can afford to build (e.g. a saturated byte total).
    #[cfg(test)]
    pub(crate) fn from_parts_for_test(
        message: Rc<str>,
        secondaries: Vec<Rc<ErrorObj>>,
        omitted: u32,
        weight: u64,
        text_bytes: u64,
    ) -> Self {
        ErrorObj {
            message,
            secondaries,
            omitted,
            weight,
            text_bytes,
        }
    }

    /// The number of secondaries `append` would copy (its step charge is `1 + copy_cost`).
    #[must_use]
    pub fn copy_cost(&self) -> u64 {
        self.secondaries.len() as u64
    }

    /// `primary` with `secondary` appended, under the limits: when `primary` already stores `max_secondaries`
    /// secondaries, or the exact weight sum would exceed `max_weight`, the result stores nothing new and counts one
    /// more omitted secondary. Both checks happen before any allocation.
    #[must_use]
    pub fn append(
        primary: &Rc<ErrorObj>,
        secondary: &Rc<ErrorObj>,
        max_secondaries: u32,
        max_weight: u64,
    ) -> ErrorObj {
        let fits_count = (primary.secondaries.len() as u64) < u64::from(max_secondaries);
        let new_weight = primary.weight.checked_add(secondary.weight);
        let fits_weight = new_weight.is_some_and(|w| w <= max_weight);
        if fits_count && fits_weight {
            let mut secondaries = Vec::with_capacity(primary.secondaries.len() + 1);
            secondaries.extend(primary.secondaries.iter().cloned());
            secondaries.push(Rc::clone(secondary));
            ErrorObj {
                message: Rc::clone(&primary.message),
                secondaries,
                omitted: primary.omitted,
                weight: new_weight.unwrap_or(u64::MAX),
                text_bytes: primary.text_bytes.saturating_add(secondary.text_bytes),
            }
        } else {
            ErrorObj {
                message: Rc::clone(&primary.message),
                secondaries: primary.secondaries.clone(),
                omitted: primary.omitted.saturating_add(1),
                weight: primary.weight,
                text_bytes: primary.text_bytes,
            }
        }
    }
}

impl Drop for ErrorObj {
    /// Iterative destruction: uniquely owned secondaries are moved to a worklist instead of being dropped recursively.
    // Available for inlining in every codegen unit, so the destruction chain's code does not depend on which codegen
    // unit the partitioner assigns this function to.
    #[inline]
    fn drop(&mut self) {
        let mut work: Vec<Rc<ErrorObj>> = std::mem::take(&mut self.secondaries);
        while let Some(e) = work.pop() {
            if let Ok(mut inner) = Rc::try_unwrap(e) {
                work.append(&mut inner.secondaries);
            }
        }
    }
}

/// An opaque native handle value: a handle type of the native catalog, a table slot and that slot's generation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Handle {
    pub ty: u16,
    pub slot: u32,
    pub generation: u32,
}

enum Slot {
    Free {
        generation: u32,
    },
    Reserved {
        generation: u32,
    },
    Live {
        ty: u16,
        generation: u32,
        state: Box<dyn Any>,
        /// The table's occupancy count when this slot was occupied (which native call issued it).
        epoch: u64,
    },
    Retired,
}

/// Why a handle-table operation could not proceed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HandleFault {
    /// The table holds `max_slots` slots and none is free.
    Exhausted,
    /// The handle does not denote a live slot of its type and generation.
    Stale,
}

/// The per-run handle table.
pub struct HandleTable {
    slots: Vec<Slot>,
    max_slots: u32,
    free: Vec<u32>,
    /// Number of occupations so far (monotonic): lets a native call tell handles it issued from pre-existing ones.
    epoch: u64,
}

impl std::fmt::Debug for HandleTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HandleTable")
            .field("slots", &self.slots.len())
            .field("max_slots", &self.max_slots)
            .finish()
    }
}

/// A reserved slot: no handle exists yet and no host resource has been acquired for it.
#[derive(Debug)]
pub struct Reservation {
    slot: u32,
}

impl HandleTable {
    #[must_use]
    pub fn new(max_slots: u32) -> Self {
        HandleTable {
            slots: Vec::new(),
            max_slots,
            free: Vec::new(),
            epoch: 0,
        }
    }

    /// Reserves a slot **before** the host acquisition (no effect on the host): a free slot, or a new one while the
    /// table holds fewer than `max_slots`.
    pub fn reserve(&mut self) -> Result<Reservation, HandleFault> {
        if let Some(slot) = self.free.pop() {
            let generation = match self.slots[slot as usize] {
                Slot::Free { generation } => generation,
                _ => return Err(HandleFault::Exhausted),
            };
            self.slots[slot as usize] = Slot::Reserved { generation };
            return Ok(Reservation { slot });
        }
        if (self.slots.len() as u64) >= u64::from(self.max_slots) {
            return Err(HandleFault::Exhausted);
        }
        let slot = self.slots.len() as u32;
        self.slots.push(Slot::Reserved { generation: 1 });
        Ok(Reservation { slot })
    }

    /// Returns a reservation unused (the host acquisition failed): the slot becomes free again with the **same**
    /// generation, since no handle was ever issued for it.
    pub fn rollback(&mut self, r: Reservation) {
        if let Some(Slot::Reserved { generation }) = self.slots.get(r.slot as usize) {
            let generation = *generation;
            self.slots[r.slot as usize] = Slot::Free { generation };
            self.free.push(r.slot);
        }
    }

    /// Occupies a reservation with the acquired resource state and issues its handle.
    pub fn occupy(&mut self, r: Reservation, ty: u16, state: Box<dyn Any>) -> Handle {
        let generation = match self.slots.get(r.slot as usize) {
            Some(Slot::Reserved { generation }) => *generation,
            _ => 1,
        };
        self.epoch = self.epoch.saturating_add(1);
        self.slots[r.slot as usize] = Slot::Live {
            ty,
            generation,
            state,
            epoch: self.epoch,
        };
        Handle {
            ty,
            slot: r.slot,
            generation,
        }
    }

    /// The live resource state of `h`, after validating its type, slot, occupancy and generation.
    pub fn get_mut(&mut self, h: Handle) -> Result<&mut Box<dyn Any>, HandleFault> {
        match self.slots.get_mut(h.slot as usize) {
            Some(Slot::Live {
                ty,
                generation,
                state,
                ..
            }) if *ty == h.ty && *generation == h.generation => Ok(state),
            _ => Err(HandleFault::Stale),
        }
    }

    /// Releases `h`: the slot is invalidated first (its generation advances, or the slot is retired when it cannot)
    /// and the resource state is returned for disposal. A stale handle releases nothing (`Stale`).
    pub fn release(&mut self, h: Handle) -> Result<Box<dyn Any>, HandleFault> {
        let idx = h.slot as usize;
        let live = matches!(
            self.slots.get(idx),
            Some(Slot::Live { ty, generation, .. }) if *ty == h.ty && *generation == h.generation
        );
        if !live {
            return Err(HandleFault::Stale);
        }
        let next = match h.generation.checked_add(1) {
            Some(g) => Slot::Free { generation: g },
            None => Slot::Retired,
        };
        let old = std::mem::replace(&mut self.slots[idx], next);
        if matches!(self.slots[idx], Slot::Free { .. }) {
            self.free.push(h.slot);
        }
        match old {
            Slot::Live { state, .. } => Ok(state),
            _ => Err(HandleFault::Stale),
        }
    }

    /// The current occupancy count (see [`HandleTable::release_if_issued_since`]).
    pub(crate) fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Releases `h` only if it is live and was issued after occupancy count `since` (i.e. by the current native
    /// call); a pre-existing handle — one the program may still hold — is never freed here. Returns whether it freed.
    pub(crate) fn release_if_issued_since(&mut self, h: Handle, since: u64) -> bool {
        let fresh = matches!(
            self.slots.get(h.slot as usize),
            Some(Slot::Live { ty, generation, epoch, .. }) if *ty == h.ty && *generation == h.generation && *epoch > since
        );
        fresh && self.release(h).is_ok()
    }

    /// The number of slots currently live (for tests and measurements).
    #[must_use]
    pub fn live(&self) -> usize {
        self.slots
            .iter()
            .filter(|s| matches!(s, Slot::Live { .. }))
            .count()
    }

    /// Test hook: sets a free slot's generation (to exercise retirement at the generation limit).
    #[cfg(test)]
    pub(crate) fn set_free_generation(&mut self, slot: u32, generation: u32) {
        if let Some(s) = self.slots.get_mut(slot as usize) {
            *s = Slot::Free { generation };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn e(msg: &str) -> Rc<ErrorObj> {
        Rc::new(ErrorObj::new(Rc::from(msg)))
    }

    #[test]
    fn append_respects_the_secondaries_limit_exactly() {
        let mut p = e("p");
        for i in 0..3 {
            p = Rc::new(ErrorObj::append(&p, &e("s"), 3, 1 << 20));
            assert_eq!(p.secondaries().len(), i + 1);
        }
        let q = ErrorObj::append(&p, &e("s"), 3, 1 << 20);
        assert_eq!((q.secondaries().len(), q.omitted()), (3, 1));
    }

    #[test]
    fn append_checks_the_exact_weight_sum() {
        // weight(p) = 1, weight(c) = 3: the sum 4 fits a limit of 4 and not of 3.
        let c = Rc::new(ErrorObj::append(&e("c"), &e("x"), 8, 8));
        let c = Rc::new(ErrorObj::append(&c, &e("y"), 8, 8));
        assert_eq!(c.weight(), 3);
        let ok = ErrorObj::append(&e("p"), &c, 8, 4);
        assert_eq!((ok.weight(), ok.omitted()), (4, 0));
        let over = ErrorObj::append(&e("p"), &c, 8, 3);
        assert_eq!(
            (over.weight(), over.omitted(), over.secondaries().len()),
            (1, 1, 0)
        );
    }

    #[test]
    fn shared_structures_count_with_multiplicity() {
        let s = e("0123456789");
        let p = Rc::new(ErrorObj::append(&e("p"), &s, 8, 64));
        let p = Rc::new(ErrorObj::append(&p, &s, 8, 64));
        assert_eq!(p.weight(), 3);
        assert_eq!(p.text_bytes(), 21);
        let q = ErrorObj::append(&p, &p, 8, 64);
        assert_eq!(q.weight(), 6);
        assert_eq!(q.text_bytes(), 42);
    }

    #[test]
    fn a_maximal_chain_is_built_and_destroyed_on_a_1_mib_stack() {
        // The longest chain the weight limit admits (2^20 nodes), built and dropped on a thread with a 1 MiB stack.
        let t = std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(|| {
                let mut c = e("leaf");
                for _ in 1..(1u64 << 20) {
                    c = Rc::new(ErrorObj::append(&e("n"), &c, 1, 1 << 20));
                }
                assert_eq!(c.weight(), 1 << 20);
                // One more node would exceed the weight limit: counted as omitted, nothing stored.
                let over = ErrorObj::append(&e("n"), &c, 1, 1 << 20);
                assert_eq!((over.weight(), over.omitted()), (1, 1));
                drop(c);
            })
            .expect("spawn");
        t.join().expect("no stack overflow");
    }

    #[test]
    fn a_deep_chain_is_destroyed_iteratively() {
        let mut c = e("leaf");
        for _ in 0..200_000 {
            c = Rc::new(ErrorObj::append(&e("n"), &c, 1, u64::MAX));
        }
        drop(c); // no stack overflow
    }

    #[test]
    fn handles_are_validated_and_released_once() {
        let mut t = HandleTable::new(2);
        let r = t.reserve().expect("slot");
        let h = t.occupy(r, 0, Box::new(7_i32));
        assert!(t.get_mut(h).is_ok());
        assert!(
            t.get_mut(Handle { ty: 1, ..h }).is_err(),
            "type mismatch is stale"
        );
        assert!(t.release(h).is_ok());
        assert_eq!(t.release(h).unwrap_err(), HandleFault::Stale);
        assert_eq!(t.get_mut(h).unwrap_err(), HandleFault::Stale);
        // The slot is reused with the next generation; the old handle stays stale.
        let r = t.reserve().expect("slot");
        let h2 = t.occupy(r, 0, Box::new(8_i32));
        assert_eq!((h2.slot, h2.generation), (h.slot, h.generation + 1));
        assert_eq!(t.get_mut(h).unwrap_err(), HandleFault::Stale);
    }

    #[test]
    fn exhaustion_and_rollback() {
        let mut t = HandleTable::new(1);
        let r = t.reserve().expect("slot");
        assert_eq!(t.reserve().unwrap_err(), HandleFault::Exhausted);
        t.rollback(r);
        let r = t.reserve().expect("slot after rollback");
        let h = t.occupy(r, 0, Box::new(()));
        assert_eq!(
            h.generation, 1,
            "a rolled-back reservation issued no handle"
        );
        let mut zero = HandleTable::new(0);
        assert_eq!(zero.reserve().unwrap_err(), HandleFault::Exhausted);
    }

    #[test]
    fn a_slot_at_the_generation_limit_is_retired() {
        let mut t = HandleTable::new(1);
        let r = t.reserve().expect("slot");
        let h = t.occupy(r, 0, Box::new(()));
        t.release(h).expect("release");
        t.set_free_generation(h.slot, u32::MAX);
        let r = t.reserve().expect("slot");
        let h = t.occupy(r, 0, Box::new(()));
        assert_eq!(h.generation, u32::MAX);
        t.release(h).expect("release");
        // Retired: never reused; the table (limit 1) is now exhausted.
        assert_eq!(t.reserve().unwrap_err(), HandleFault::Exhausted);
    }
}
