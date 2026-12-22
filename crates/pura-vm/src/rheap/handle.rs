//! The heap's linear capabilities: [`Handle`] (one counted reference to a heap object) and [`Reservation`] (one
//! reserved object slot). This is a **leaf module**: it is the only code that can name the private marker [`Lin`], so
//! neither type can be made `Copy` or `Clone` anywhere else in the crate (a field of a non-`Copy` type that cannot be
//! named outside this module rejects `impl Copy`), and only the parent heap module can construct them.
//!
//! Debug builds detect a capability that is dropped instead of consumed by the heap (a lost reference count or a lost
//! object-limit unit) by panicking in `Drop`; release builds carry no drop glue for either type.

use std::marker::PhantomData;

/// Private zero-sized marker: not `Copy`, not nameable outside this module, and neither `Send` nor `Sync` (the raw-pointer
/// phantom), so handles and reservations can never cross threads.
#[derive(Debug)]
struct Lin(PhantomData<*const ()>);

const LIN: Lin = Lin(PhantomData);

/// One counted reference to a live heap object, branded with its heap. Neither `Copy` nor `Clone`: a second reference
/// is obtained only through the heap's validated `dup`, and a reference ends only through the heap's `release`.
#[derive(Debug)]
pub struct Handle {
    idx: u32,
    gen: u32,
    brand: u32,
    _lin: Lin,
}

impl Handle {
    #[inline(always)]
    pub(super) fn new(idx: u32, gen: u32, brand: u32) -> Handle {
        Handle {
            idx,
            gen,
            brand,
            _lin: LIN,
        }
    }
    /// `(index, generation, brand)`.
    #[inline(always)]
    pub(super) fn parts(&self) -> (u32, u32, u32) {
        (self.idx, self.gen, self.brand)
    }
    /// Test seam: a second capability for the same object without any count (defect injection only).
    #[cfg(test)]
    pub(crate) fn clone_for_test(&self) -> Handle {
        Handle::new(self.idx, self.gen, self.brand)
    }

    /// Object identity: the same slot, generation and heap.
    #[inline]
    pub(crate) fn same_object(&self, other: &Handle) -> bool {
        self.parts() == other.parts()
    }
    /// Ends this capability without touching any count (the heap has already accounted for it).
    #[inline(always)]
    pub(super) fn consume(self) {
        std::mem::forget(self);
    }
}

#[cfg(test)]
thread_local! {
    /// Test scaffolding only (`#[cfg(test)]`): unit tests that build values outside a run may opt out of the debug
    /// loss check for their own scope ([`lenient_scope`]). Never available outside tests; every run is checked.
    static LENIENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Test-only guard: while it lives, dropped heap capabilities on this thread are not reported (scaffolding values).
#[cfg(test)]
pub(crate) struct LenientScope(bool);
#[cfg(test)]
pub(crate) fn lenient_scope() -> LenientScope {
    LenientScope(LENIENT.with(|l| l.replace(true)))
}
#[cfg(test)]
impl Drop for LenientScope {
    fn drop(&mut self) {
        LENIENT.with(|l| l.set(self.0));
    }
}

#[cfg(debug_assertions)]
fn lenient() -> bool {
    #[cfg(test)]
    {
        LENIENT.with(std::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        false
    }
}

#[cfg(debug_assertions)]
impl Drop for Handle {
    fn drop(&mut self) {
        if !std::thread::panicking() && !lenient() {
            panic!("heap handle dropped without release (lost reference count): {self:?}");
        }
    }
}

/// One reserved object slot (and its payload bytes), branded with its heap. Consumed only by `alloc` or `unreserve`.
#[derive(Debug)]
pub struct Reservation {
    brand: u32,
    bytes: u64,
    /// Physical buffer bytes already allocated under this reserved amount, by every token issued for it. Never
    /// decreases: storage dropped before commit does not restore the budget.
    drawn: std::cell::Cell<u64>,
    _lin: Lin,
}

impl Reservation {
    #[inline(always)]
    pub(super) fn new(brand: u32, bytes: u64) -> Reservation {
        Reservation {
            brand,
            bytes,
            drawn: std::cell::Cell::new(0),
            _lin: LIN,
        }
    }
    /// The cumulative physical-allocation counter shared by every token issued for this amount.
    #[inline(always)]
    pub(super) fn drawn(&self) -> &std::cell::Cell<u64> {
        &self.drawn
    }
    /// `(brand, reserved payload bytes)`.
    #[inline(always)]
    pub(super) fn parts(&self) -> (u32, u64) {
        (self.brand, self.bytes)
    }
    #[inline(always)]
    pub(super) fn consume(self) {
        std::mem::forget(self);
    }
}

#[cfg(debug_assertions)]
impl Drop for Reservation {
    fn drop(&mut self) {
        if !std::thread::panicking() && !lenient() {
            panic!("heap reservation dropped without alloc/unreserve (lost object-limit unit): {self:?}");
        }
    }
}

/// Admitted payload bytes not attached to any object yet (e.g. the new storage of a resizable object while its old
/// storage is still charged). Branded with its heap; consumed only by the heap's `install` (commit) or `cancel`.
#[derive(Debug)]
pub struct ByteAdmission {
    brand: u32,
    bytes: u64,
    /// Physical buffer bytes already allocated under this admitted amount, by every token issued for it. Never
    /// decreases: storage dropped before commit does not restore the budget.
    drawn: std::cell::Cell<u64>,
    _lin: Lin,
}

impl ByteAdmission {
    #[inline(always)]
    pub(super) fn new(brand: u32, bytes: u64) -> ByteAdmission {
        ByteAdmission {
            brand,
            bytes,
            drawn: std::cell::Cell::new(0),
            _lin: LIN,
        }
    }
    /// The cumulative physical-allocation counter shared by every token issued for this amount.
    #[inline(always)]
    pub(super) fn drawn(&self) -> &std::cell::Cell<u64> {
        &self.drawn
    }
    /// `(brand, admitted bytes)`.
    #[inline(always)]
    pub(super) fn parts(&self) -> (u32, u64) {
        (self.brand, self.bytes)
    }
    /// The admitted bytes.
    pub(crate) fn bytes(&self) -> u64 {
        self.bytes
    }
    #[inline(always)]
    pub(super) fn consume(self) {
        std::mem::forget(self);
    }
}

#[cfg(debug_assertions)]
impl Drop for ByteAdmission {
    fn drop(&mut self) {
        if !std::thread::panicking() && !lenient() {
            panic!("heap byte admission dropped without install/cancel (lost admitted bytes): {self:?}");
        }
    }
}

/// A non-owning reference to a heap object's identity: the slot index, the generation the object carries and the
/// heap's brand. It owns no count and keeps nothing alive, so it is plain data (`Copy`); it is constructed only by the
/// parent heap module (from a validated live [`Handle`]), never from arbitrary integers outside it. Because a slot's
/// generation only ever increases (free, truncation floors, retirement at exhaustion), the triple names at most one
/// object for the heap's whole lifetime: once that object is destroyed no later object can carry it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeakRef {
    idx: u32,
    gen: u32,
    brand: u32,
}

impl WeakRef {
    pub(super) fn new(idx: u32, gen: u32, brand: u32) -> WeakRef {
        WeakRef { idx, gen, brand }
    }

    pub(super) fn parts(&self) -> (u32, u32, u32) {
        (self.idx, self.gen, self.brand)
    }
}
