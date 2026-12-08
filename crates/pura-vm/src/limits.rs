//! Runtime resource limits (M0.4 Batch 1, step 1 — initial policy).
//!
//! `Limits` is the VM's **layer-4** resource budget (runtime execution), **distinct** from the
//! decoder's load limits and the verifier's budget. It bounds memory and CPU so
//! a (valid but hostile or runaway) module cannot exhaust the host, failing with a **controlled**
//! `VmError` — it is **not** a security sandbox.
//!
//! **Provisional defaults (pending ratification).** The values below are conservative-but-generous
//! for the M0 subset and are an autonomous, **reversible** engineering decision reported in the batch
//! report; they are **not** normative and do not change any approved contract. They must be comfortably
//! above any realistic M0 program yet prevent unbounded allocation / non-termination.
//!
//! - `max_frame_registers = 4096` — a single frame already far exceeds any M0 function's needs
//!   (accepted provisionally for M0; not a permanent language restriction).
//! - `max_total_registers = 1_048_576` — the **aggregate** register count across **all active frames**
//!   — **independent** of the individual caps: it is **less** than `max_frame_registers ×
//!   max_call_depth` (4096 × 1024 = 4,194,304), so it bounds total frame memory beyond their
//!   combination (≈ 1,048,576 × 24 B ≈ 24 MiB of register slots).
//! - `max_call_depth = 1024` — bounds recursion without relying on the host stack.
//! - `max_steps = 100_000_000` — bounds non-terminating execution under a budget (a valid infinite
//!   loop stops with `StepBudgetExceeded`, by resource policy, not by a correctness claim).
//!
//! **Execution budget.** `max_steps` counts **every** dispatched instruction across the whole
//! execution, **including** instructions inside calls and recursion; it is **never** reset per frame.
//! It also carries call argument windows, runtime type-resolution work (L13 units) and comparison work
//! (a comparison of `U` work units costs `max(1, ceil(U / 64))` steps in total). It is **distinct** from
//! memory (the register caps) and from **wall-clock time** (which it does **not** bound): it is **not** a
//! sandbox and **not** a maximum-runtime guarantee.
//!
//! Size computations that derive from these (a frame, an argument window, the aggregate register
//! total) use **checked / 64-bit** arithmetic so they cannot overflow, and limits are checked
//! **before** allocation.

/// The VM's runtime resource budget. Configurable; defaults are provisional (see module docs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum registers in a single frame (validated before allocating the window).
    pub max_frame_registers: u32,
    /// Maximum **aggregate** registers across all active frames.
    pub max_total_registers: u64,
    /// Maximum call-stack depth.
    pub max_call_depth: u32,
    /// Maximum number of steps across the whole execution (never reset per frame): dispatched
    /// instructions plus argument windows, resolution work and comparison work (see the module docs).
    pub max_steps: u64,
    /// Maximum work units one structural-equality comparison (`CompositeEq` or `ValueEq`) may spend
    /// (A1.2). Bounds both comparison work and the equality worklist (auxiliary memory). Exceeding it is
    /// a controlled `VmError::EqLimitExceeded` for both `==` and `!=`. Per-comparison (reset for each
    /// comparison); the same units are also charged to `max_steps`, which is whole-execution.
    pub max_eq_work: u64,
    /// **L13** — maximum work of a **single** runtime type-resolution site execution (a generic `Call`
    /// resolving its type arguments and parameter types, an open `NewRecord`/`NewEnum` construction, or the
    /// return-type check of a generic function): one unit per type-expression node substituted and one per
    /// frozen-table lookup. Exceeding it is the controlled `ResolveLimitExceeded`. It bounds one site
    /// execution, not how often a site runs: every unit is **also** charged to the global step budget
    /// (`max_steps`), which is never reset. Ratified initial Alpha default `1 << 20`.
    pub max_resolve_work: u64,
    /// Live cleanup entries across all frames — registered, detached while unwinding, or being run (v6). Checked
    /// **before** a registration allocates; exceeding it is a resource-limit termination. `0..=1,048,576`.
    pub max_cleanup_entries: u32,
    /// Secondary errors one `Error` value stores (v6); further ones are counted as omitted. `0..=4096`.
    pub max_error_secondaries: u32,
    /// Weight (nodes with multiplicity) of one `Error` value (v6); an append that would exceed it is counted as
    /// omitted. `1..=1,048,576` (a single `Error` has weight 1, so `0` is rejected).
    pub max_error_weight: u64,
    /// Secondary failures one panic report records (v6); further ones are counted. `0..=4096`.
    pub max_report_secondaries: u32,
    /// Slots of the run's native handle table (v6). `0..=1,048,576` (`0` makes every acquisition exhaust).
    pub max_handle_slots: u32,
}

/// Supported ceilings of the v6 VM limits (configuration above them is refused before execution, never clamped).
pub const MAX_SUPPORTED_CLEANUP_ENTRIES: u32 = 1 << 20;
pub const MAX_SUPPORTED_ERROR_SECONDARIES: u32 = 4096;
pub const MAX_SUPPORTED_ERROR_WEIGHT: u64 = 1 << 20;
pub const MAX_SUPPORTED_REPORT_SECONDARIES: u32 = 4096;
pub const MAX_SUPPORTED_HANDLE_SLOTS: u32 = 1 << 20;

impl Default for Limits {
    fn default() -> Self {
        // Provisional (initial proposal; awaiting final ratification). `max_total_registers = 1,048,576`
        // is now an **independent** bound — less than `max_frame_registers × max_call_depth`
        // (4096 × 1024 = 4,194,304) — so it constrains aggregate frame memory beyond what the
        // individual caps imply. Not a permanent limit for long-running desktop applications.
        Limits {
            max_frame_registers: 4096,
            max_total_registers: 1_048_576,
            max_call_depth: 1024,
            max_steps: 100_000_000,
            // Default: 1 << 20 work units per structural-equality comparison, mirroring
            // `MAX_PRINT_WORK`. Bounds time and the equality worklist (aux memory ≤ ~16 MiB worst case).
            max_eq_work: crate::value::MAX_EQ_WORK,
            max_resolve_work: 1 << 20,
            max_cleanup_entries: 65_536,
            max_error_secondaries: 64,
            max_error_weight: 4096,
            max_report_secondaries: 64,
            max_handle_slots: 65_536,
        }
    }
}

impl Limits {
    /// Validates the v6 limits against their supported ranges, before any execution.
    ///
    /// # Errors
    /// [`crate::VmError::UnsupportedLimit`] naming the first out-of-range limit.
    pub fn validate(&self) -> Result<(), crate::VmError> {
        let checks: [(&'static str, u64, u64, u64); 5] = [
            (
                "max_cleanup_entries",
                u64::from(self.max_cleanup_entries),
                0,
                u64::from(MAX_SUPPORTED_CLEANUP_ENTRIES),
            ),
            (
                "max_error_secondaries",
                u64::from(self.max_error_secondaries),
                0,
                u64::from(MAX_SUPPORTED_ERROR_SECONDARIES),
            ),
            (
                "max_error_weight",
                self.max_error_weight,
                1,
                MAX_SUPPORTED_ERROR_WEIGHT,
            ),
            (
                "max_report_secondaries",
                u64::from(self.max_report_secondaries),
                0,
                u64::from(MAX_SUPPORTED_REPORT_SECONDARIES),
            ),
            (
                "max_handle_slots",
                u64::from(self.max_handle_slots),
                0,
                u64::from(MAX_SUPPORTED_HANDLE_SLOTS),
            ),
        ];
        for (what, configured, min, max) in checks {
            if configured < min || configured > max {
                return Err(crate::VmError::UnsupportedLimit {
                    what,
                    configured,
                    supported_max: max,
                });
            }
        }
        Ok(())
    }

    /// Conservative defaults (same as [`Default`]).
    #[must_use]
    pub fn conservative() -> Self {
        Self::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_are_positive_and_configurable() {
        let d = Limits::default();
        assert!(d.max_frame_registers > 0 && d.max_call_depth > 0 && d.max_steps > 0);
        let custom = Limits {
            max_frame_registers: 16,
            ..Limits::default()
        };
        assert_eq!(custom.max_frame_registers, 16);
        assert_eq!(custom.max_call_depth, d.max_call_depth);
    }
}
