//! Collection objects (`List`, `Map`, `Set`): heap representation, key ordering and the internal operations that the
//! language will expose. Nothing here is reachable from bytecode yet; the operations are crate-internal functions over
//! heap handles.
//!
//! **Layering.** This module owns the collection bodies. Their storage is accounted ([`crate::rheap::AccountedBuf`]):
//! every capacity change, detachment or replacement of a body buffer needs the heap's capacity token, which the heap
//! issues only around an admitted change ([`crate::rheap::Heap::grow`], [`crate::rheap::Heap::install`],
//! reservations), so an object's stored charge and the heap's byte count change together. Bodies are mutated only by
//! the functions of this module.
//!
//! **Charging.** Work is charged before it is done. A [`Meter`] charges the operation's base step at creation and then
//! `ext(U)` further steps for `U` cumulative work units (`ext(u) = ⌊(u − 1)/64⌋`), each before the work it pays for;
//! in ordinary execution nothing is charged. Keyed operations also charge a [`keys::KeyBudget`] (key pre-walk and every
//! comparison, cumulatively), which applies in both execution modes.

// The operations are reached only by the tests until the bytecode exposes collections.
#![allow(dead_code)]

pub(crate) mod keys;
pub(crate) mod list;
pub(crate) mod table;

#[cfg(test)]
mod bench_tests;
pub(crate) use keys::MAX_KEY_WORK;

#[cfg(test)]
mod charge_tests;
#[cfg(test)]
mod dense_rebuild_tests;
#[cfg(test)]
mod direct_compaction_tests;
#[cfg(test)]
mod direct_conversion_failure_tests;
#[cfg(test)]
mod direct_index_tests;
#[cfg(test)]
mod hash_tests;
#[cfg(test)]
mod insertion_path_tests;
#[cfg(test)]
mod tests;

use crate::exec::charge_steps;
use crate::limits::Limits;
use crate::rheap::HeapError;

/// A refused or failed collection operation (mapped to the VM's controlled errors when the operations become
/// reachable). Every refusal leaves the collection, the heap counts and every reference count as they were.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CollError {
    /// The finite step budget does not cover the work (charged before it).
    StepBudget,
    /// The key's work (pre-walk and comparisons) would exceed the per-operation key-work limit.
    KeyWork,
    /// An index read of an absent key.
    KeyNotFound,
    /// A list index outside `0..len`.
    IndexOutOfBounds,
    /// The collection would exceed its structural length bound.
    LengthExceeded,
    /// The heap's object limit.
    ObjectLimit,
    /// The heap's byte limit.
    ByteLimit,
    /// The allocator refused storage.
    Storage,
    /// A reference count would overflow.
    CountOverflow,
    /// The iterated collection changed structurally since the iteration started.
    Modified,
    /// A broken invariant (latched in the heap where it concerns the heap).
    Integrity,
}

impl From<HeapError> for CollError {
    fn from(e: HeapError) -> CollError {
        match e {
            HeapError::ObjectLimit => CollError::ObjectLimit,
            HeapError::ByteLimit => CollError::ByteLimit,
            HeapError::Storage | HeapError::BrandsExhausted => CollError::Storage,
            HeapError::CountOverflow => CollError::CountOverflow,
            HeapError::Integrity => CollError::Integrity,
        }
    }
}

/// Step accounting of one collection operation: the base step is charged at creation, then `ext(U)` extra steps for
/// the cumulative work units `U` charged so far, each charge before the work it pays for.
pub(crate) struct Meter<'a> {
    steps: &'a mut u64,
    limits: &'a Limits,
    units: u64,
    charged: u64,
}

impl<'a> Meter<'a> {
    /// Starts an operation, charging its base step.
    pub(crate) fn start(steps: &'a mut u64, limits: &'a Limits) -> Result<Meter<'a>, CollError> {
        charge_steps(steps, limits, 1).map_err(|_| CollError::StepBudget)?;
        Ok(Meter {
            steps,
            limits,
            units: 0,
            charged: 1,
        })
    }

    /// Continues an operation whose base step the caller has already charged (an instruction's dispatch step).
    pub(crate) fn after_base(steps: &'a mut u64, limits: &'a Limits) -> Meter<'a> {
        Meter {
            steps,
            limits,
            units: 0,
            charged: 1,
        }
    }

    /// Test-only: (work units charged, steps charged) so far.
    #[cfg(test)]
    pub(crate) fn tally(&self) -> (u64, u64) {
        (self.units, self.charged)
    }

    /// Charges `u` more work units (before the work).
    ///
    /// L1: always inlined (out of line it cost a call and its frame per charge on the map write and removal paths).
    #[inline(always)]
    pub(crate) fn units(&mut self, u: u64) -> Result<(), CollError> {
        let units = self.units.checked_add(u).ok_or(CollError::StepBudget)?;
        let want = 1 + units.saturating_sub(1) / 64;
        if want > self.charged {
            charge_steps(self.steps, self.limits, want - self.charged)
                .map_err(|_| CollError::StepBudget)?;
            self.charged = want;
        }
        self.units = units;
        Ok(())
    }

    /// Charges `n` more whole steps (before the work).
    pub(crate) fn steps(&mut self, n: u64) -> Result<(), CollError> {
        charge_steps(self.steps, self.limits, n).map_err(|_| CollError::StepBudget)?;
        self.charged = self.charged.saturating_add(n);
        self.units = self.units.saturating_add(n.saturating_mul(64));
        Ok(())
    }
}

/// Advances a structural generation by exactly one (checked; the bound is unreachable in practice).
pub(crate) fn next_gen(g: u64) -> Result<u64, CollError> {
    g.checked_add(1).ok_or(CollError::Integrity)
}
