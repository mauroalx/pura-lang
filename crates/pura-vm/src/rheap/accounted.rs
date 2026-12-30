//! Accounted resizable storage: a buffer whose **admitted capacity** (the capacity the heap has charged) is stored next
//! to its elements and changes only through the heap ([`super::Heap::grow`], [`super::Heap::shrink`],
//! [`super::Heap::release_capacity`]), each of which moves the heap's byte count by exactly the same amount. The
//! object's stored charge is therefore `admitted × element size`, a function of stored state, never of the vector's
//! physical capacity, and releasing the object subtracts exactly what was added.
//!
//! Three quantities are kept distinct: the **length** (elements present), the **admitted capacity** `L` (charged), and
//! the **physical capacity** of the vector. Invariant: `length ≤ L ≤ physical capacity`. Appends are accepted only
//! below `L` and never allocate, so the physical capacity changes only inside the heap's resize primitive. (The
//! allocator may return more physical capacity than requested; that surplus is never used and never charged.)

use super::CapacityToken;

#[cfg(test)]
thread_local! {
    /// Test instrumentation: the bytes of every physical buffer a resize requests (growth: the whole target capacity;
    /// shrink: the new smaller buffer), recorded before the request.
    pub(crate) static PHYSICAL_REQUEST_BYTES: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The structural length bound of one accounted buffer: `2^32 − 2` elements (`u32::MAX` is kept as a sentinel). The
/// caller checks it before asking the heap to grow (the heap treats a larger request as an integrity fault).
pub(crate) const MAX_ELEMENTS: u64 = (u32::MAX - 1) as u64;

mod sealed {
    /// Seals [`super::Body`]: only this module's buffers implement it, so the heap's byte count never depends on a
    /// foreign implementation's report of its own sizes.
    pub(crate) trait Sealed {}
}

/// The resizable storage of an object, as seen by the heap's resize primitive. Sealed: implemented only by
/// [`AccountedBuf`].
pub(crate) trait Body: sealed::Sealed {
    /// Elements present.
    fn len(&self) -> u64;
    /// The admitted (charged) capacity in elements.
    fn admitted(&self) -> u64;
    /// Bytes charged per admitted element.
    fn elem_bytes(&self) -> u64;
    /// Makes the physical capacity at least `cap` elements, fallibly; on `Err` nothing changed. Only the heap holds a
    /// token, so no physical allocation can bypass its admission.
    fn try_reserve_physical(&mut self, cap: u64, token: &CapacityToken<'_>) -> Result<(), ()>;
    /// Moves the elements into new storage of `cap ≥ len` elements, allocated fallibly first; on `Err` nothing changed.
    /// Requires the heap's token, like every physical change.
    fn try_shrink_physical(&mut self, cap: u64, token: &CapacityToken<'_>) -> Result<(), ()>;
    /// Records the admitted capacity (only the heap holds a token).
    fn set_admitted(&mut self, cap: u64, token: &CapacityToken<'_>);
    /// Drops the storage of an empty buffer and records an admitted capacity of zero; allocates nothing.
    fn release_physical(&mut self, token: &CapacityToken<'_>);
}

/// The geometric growth target for a buffer of admitted capacity `l` that must hold `need > l` elements of `e` bytes,
/// given `room` bytes of admissible headroom (`max_bytes − bytes − reserved_bytes`; the old buffer is part of `bytes`,
/// so the new one is admitted while the old one is still charged). The candidates, in order, are
/// `max(2l, l + Δ, need)`, `max(⌈3l/2⌉, l + Δ, need)` and `max(l + Δ, need)` with `Δ = max(⌈l/4⌉, 4)`, each clamped to
/// [`MAX_ELEMENTS`] (never below `need`); the first whose new buffer fits is returned. Every product and sum is checked:
/// an overflowing candidate does not fit. `None`: nothing fits. Growth is never linear or exact-fit, so the total
/// copying of a growing buffer stays linear in its final size.
pub(crate) fn growth_target(l: u64, need: u64, e: u64, room: u64) -> Option<u64> {
    let delta = l.div_ceil(4).max(4);
    let floor = l.checked_add(delta)?.max(need);
    let candidates = [
        l.checked_mul(2).map(|c| c.max(floor)),
        l.checked_mul(3).map(|c| c.div_ceil(2).max(floor)),
        Some(floor),
    ];
    candidates.into_iter().flatten().find_map(|c| {
        let c = c.min(MAX_ELEMENTS).max(need);
        c.checked_mul(e).filter(|bytes| *bytes <= room).map(|_| c)
    })
}

/// A vector whose capacity is admitted by the heap (see the module documentation).
///
/// **Layout.** The buffer is exactly 32 bytes with no padding: the vector, the admitted capacity and one `u32` word of
/// owner state (`owner`) that would otherwise be padding. A nested 32-byte buffer with 4 padding bytes plus a separate
/// `u64` would make the object enum 48 bytes instead of 40, growing every heap slot (measured: see the size tests);
/// with the owner word, an object variant holding the buffer and one more `u32` keeps the enum at 40 bytes.
#[derive(Debug)]
pub(crate) struct AccountedBuf<T> {
    items: Vec<T>,
    admitted: u32,
    /// Owner state stored in the buffer's otherwise unused word (e.g. part of a collection's modification counter).
    /// The heap never reads or writes it.
    pub(crate) owner: u32,
}

// Test instrumentation: the physical bytes (`capacity × size_of::<T>()`) of every live accounted buffer of this
// thread, and whether the heap checks, at each admission decision and each cancel or unreserve, that they are
// covered by its charged plus reserved bytes.
#[cfg(test)]
thread_local! {
    pub(crate) static LIVE_BUF_BYTES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static COVERAGE_CHECK: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Test guard: turns the coverage check off for a test that uses several heaps on one thread (the live-byte counter
/// is per thread, not per heap) or that deliberately commits the misuse the check detects.
#[cfg(test)]
pub(crate) struct NoCoverageCheck(bool);

#[cfg(test)]
impl NoCoverageCheck {
    pub(crate) fn new() -> Self {
        NoCoverageCheck(COVERAGE_CHECK.with(|c| c.replace(false)))
    }
}

#[cfg(test)]
impl Drop for NoCoverageCheck {
    fn drop(&mut self) {
        COVERAGE_CHECK.with(|c| c.set(self.0));
    }
}

#[cfg(test)]
fn track<T>(old_cap: usize, new_cap: usize) {
    let e = std::mem::size_of::<T>() as u64;
    LIVE_BUF_BYTES.with(|l| {
        let v = l
            .get()
            .checked_sub(old_cap as u64 * e)
            .expect("live accounted bytes underflow");
        l.set(v + new_cap as u64 * e);
    });
}

#[cfg(test)]
impl<T> Drop for AccountedBuf<T> {
    fn drop(&mut self) {
        track::<T>(self.items.capacity(), 0);
    }
}

impl<T> AccountedBuf<T> {
    /// An empty buffer with no storage and nothing admitted.
    pub(crate) const fn new() -> Self {
        AccountedBuf {
            items: Vec::new(),
            admitted: 0,
            owner: 0,
        }
    }

    /// A buffer with storage for `cap` elements, allocated fallibly, its capacity admitted by the heap (the token is
    /// issued only for storage the heap has admitted). `Err` allocates nothing.
    pub(crate) fn try_with_capacity(cap: u64, token: &CapacityToken<'_>) -> Result<Self, ()> {
        let n = usize::try_from(cap).map_err(|_| ())?;
        let admitted = u32::try_from(cap)
            .ok()
            .filter(|&c| u64::from(c) <= MAX_ELEMENTS)
            .ok_or(())?;
        token.draw(cap.checked_mul(std::mem::size_of::<T>() as u64).ok_or(())?)?;
        let mut items = Vec::new();
        #[cfg(test)]
        PHYSICAL_REQUEST_BYTES.with(|r| {
            r.borrow_mut()
                .push(cap.saturating_mul(std::mem::size_of::<T>() as u64))
        });
        items.try_reserve_exact(n).map_err(|_| ())?;
        #[cfg(test)]
        track::<T>(0, items.capacity());
        Ok(AccountedBuf {
            items,
            admitted,
            owner: 0,
        })
    }

    /// Takes the whole buffer out, leaving an empty one with nothing admitted. Changing what an object is charged
    /// for, it needs the heap's token (the heap reconciles the byte count around the change).
    pub(crate) fn detach(&mut self, _token: &CapacityToken<'_>) -> Self {
        std::mem::replace(self, AccountedBuf::new())
    }

    /// Replaces this buffer by `other` (built under the heap's admission), returning the old one.
    pub(crate) fn replace(&mut self, other: Self, _token: &CapacityToken<'_>) -> Self {
        std::mem::replace(self, other)
    }

    pub(crate) fn len(&self) -> usize {
        self.items.len()
    }

    /// The physical capacity in elements (GIP: checked before an in-place growth is committed).
    pub(crate) fn physical(&self) -> u64 {
        self.items.capacity() as u64
    }

    pub(crate) fn get(&self, i: usize) -> Option<&T> {
        self.items.get(i)
    }

    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.items
    }

    /// Drops the elements from `len` on (they must own nothing); never allocates.
    pub(crate) fn truncate(&mut self, len: usize) {
        self.items.truncate(len);
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The admitted capacity in elements.
    pub(crate) fn admitted(&self) -> u32 {
        self.admitted
    }

    /// The bytes this buffer contributes to its object's stored charge: `admitted × size_of::<T>()`. The admitted
    /// capacity is set only by the heap, after admitting exactly `admitted × size_of::<T>() ≤ max_bytes` with checked
    /// arithmetic, so this product never saturates for any reachable state (the saturation is a fail-safe that keeps
    /// a charge from wrapping, never a source of accounting).
    pub(crate) fn charge(&self) -> u64 {
        u64::from(self.admitted).saturating_mul(std::mem::size_of::<T>() as u64)
    }

    pub(crate) fn as_slice(&self) -> &[T] {
        &self.items
    }

    pub(crate) fn get_mut(&mut self, i: usize) -> Option<&mut T> {
        self.items.get_mut(i)
    }

    /// Appends `x` if the admitted capacity has room, without allocating; otherwise hands `x` back (the caller grows
    /// the buffer through the heap first).
    pub(crate) fn push_within(&mut self, x: T) -> Result<(), T> {
        if self.items.len() < self.admitted as usize {
            debug_assert!(self.items.len() < self.items.capacity());
            self.items.push(x);
            Ok(())
        } else {
            Err(x)
        }
    }

    /// Appends `n` copies of `x` if the admitted capacity has room for all of them, without allocating; otherwise
    /// appends nothing and returns `Err` (one capacity check for the whole run instead of one per element).
    pub(crate) fn fill_within(&mut self, n: usize, x: T) -> Result<(), ()>
    where
        T: Clone,
    {
        let end = self.items.len().checked_add(n).ok_or(())?;
        if end > self.admitted as usize {
            return Err(());
        }
        debug_assert!(end <= self.items.capacity());
        self.items.resize(end, x);
        Ok(())
    }

    /// Appends `f(s)` for every element `s` of `src`, in order, if the admitted capacity has room for all of them,
    /// without allocating; otherwise appends nothing and returns `Err` (one capacity check for the whole run).
    pub(crate) fn extend_within_map<S>(
        &mut self,
        src: &[S],
        f: impl FnMut(&S) -> T,
    ) -> Result<(), ()> {
        let end = self.items.len().checked_add(src.len()).ok_or(())?;
        if end > self.admitted as usize {
            return Err(());
        }
        debug_assert!(end <= self.items.capacity());
        self.items.extend(src.iter().map(f));
        Ok(())
    }

    pub(crate) fn pop(&mut self) -> Option<T> {
        self.items.pop()
    }

    /// Takes every element out (for release by the owner), keeping the storage and the admitted capacity.
    pub(crate) fn take_all(&mut self) -> std::vec::Drain<'_, T> {
        self.items.drain(..)
    }

    /// Consumes the buffer, yielding its elements (destruction).
    pub(crate) fn into_items(mut self) -> Vec<T> {
        let items = std::mem::take(&mut self.items);
        #[cfg(test)]
        track::<T>(items.capacity(), 0);
        items
    }
}

impl<T> sealed::Sealed for AccountedBuf<T> {}

impl<T> Body for AccountedBuf<T> {
    fn len(&self) -> u64 {
        self.items.len() as u64
    }

    fn admitted(&self) -> u64 {
        u64::from(self.admitted)
    }

    fn elem_bytes(&self) -> u64 {
        std::mem::size_of::<T>() as u64
    }

    fn try_reserve_physical(&mut self, cap: u64, token: &CapacityToken<'_>) -> Result<(), ()> {
        token.draw(cap.checked_mul(std::mem::size_of::<T>() as u64).ok_or(())?)?;
        let cap = usize::try_from(cap).map_err(|_| ())?;
        let extra = cap.checked_sub(self.items.len()).ok_or(())?;
        #[cfg(test)]
        PHYSICAL_REQUEST_BYTES.with(|r| {
            r.borrow_mut()
                .push((cap as u64).saturating_mul(std::mem::size_of::<T>() as u64))
        });
        #[cfg(test)]
        let old = self.items.capacity();
        self.items.try_reserve_exact(extra).map_err(|_| ())?;
        #[cfg(test)]
        track::<T>(old, self.items.capacity());
        Ok(())
    }

    fn try_shrink_physical(&mut self, cap: u64, token: &CapacityToken<'_>) -> Result<(), ()> {
        token.draw(cap.checked_mul(std::mem::size_of::<T>() as u64).ok_or(())?)?;
        let cap = usize::try_from(cap).map_err(|_| ())?;
        if cap < self.items.len() {
            return Err(());
        }
        let mut smaller: Vec<T> = Vec::new();
        #[cfg(test)]
        PHYSICAL_REQUEST_BYTES.with(|r| {
            r.borrow_mut()
                .push((cap as u64).saturating_mul(std::mem::size_of::<T>() as u64))
        });
        smaller.try_reserve_exact(cap).map_err(|_| ())?;
        // Element-wise moves into reserved capacity: `push` below capacity never reallocates (unlike bulk insertion,
        // which may), so nothing here can abort on allocation.
        #[cfg(test)]
        track::<T>(self.items.capacity(), smaller.capacity());
        for x in self.items.drain(..) {
            smaller.push(x);
        }
        self.items = smaller;
        Ok(())
    }

    fn set_admitted(&mut self, cap: u64, _token: &CapacityToken<'_>) {
        debug_assert!(cap >= self.items.len() as u64 && cap as usize <= self.items.capacity());
        self.admitted = u32::try_from(cap).expect("admitted capacity within MAX_ELEMENTS");
    }

    fn release_physical(&mut self, _token: &CapacityToken<'_>) {
        debug_assert!(self.items.is_empty());
        #[cfg(test)]
        track::<T>(self.items.capacity(), 0);
        self.items = Vec::new();
        self.admitted = 0;
    }
}
