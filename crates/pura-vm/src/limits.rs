//! Runtime resource limits and the execution-step policy.
//!
//! `Limits` is the VM's **layer-4** resource budget (runtime execution), **distinct** from the decoder's load limits
//! and the verifier's budget. Its structural and per-operation limits (frame and aggregate registers, call depth,
//! comparison and type-resolution work, cleanup entries, error and report sizes, handle slots) apply in every
//! execution mode and make a valid but hostile or runaway module fail with a **controlled** `VmError` instead of
//! exhausting the host through them. It is **not** a security sandbox, not a wall-clock bound and not a memory bound.
//!
//! **Execution-step policy** ([`StepPolicy`]). Ordinary execution ([`StepPolicy::Ordinary`], the default) imposes no
//! cumulative instruction ceiling: a program runs until it ends, for as long as its own logic and the host allow.
//! A host that needs a bound asks for **finite** execution ([`StepPolicy::Finite`]) with a [`StepBudget`]: every
//! dispatched instruction counts one step, across the whole execution (never reset per frame), together with call
//! argument windows, runtime type-resolution work (L13 units) and comparison work (a comparison of `U` work units
//! costs `max(1, ceil(U / 64))` steps in total); exceeding the budget is `VmError::StepBudgetExceeded`, a
//! resource-limit termination. Finite accounting uses checked arithmetic: an overflowing charge is exhaustion, never a
//! renewed or disabled budget. Program code cannot read, renew, extend or disable the host's budget. A finite budget
//! bounds instructions, not CPU time, wall-clock time or memory.
//!
//! **Validation.** [`Limits::validate`] checks every limit against its supported range before anything executes
//! (out of range is `VmError::UnsupportedLimit`, never clamped). The supported ceilings are admission ceilings,
//! derived from the memory each unit can hold (a register slot is 32 bytes, a frame record 40 bytes on 64-bit
//! targets, plus one auxiliary entry for a generic, indirect or cleanup activation); the defaults are provisional admission defaults, revisable with evidence.

/// The largest finite step budget. Every single step charge is at most 2^32 (argument windows, type arguments,
/// captures, `ceil(units / 64)` of a comparison bounded by `max_eq_work`, an error's weight), so with budgets at most
/// 2^62 a charge can never overflow the counter before exhausting the budget; overflow is still checked.
pub const MAX_STEP_BUDGET: u64 = 1 << 62;

/// A finite execution-step budget, valid by construction (`0 ..= MAX_STEP_BUDGET`). A budget of 0 stops execution
/// before the first instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StepBudget(u64);

impl StepBudget {
    /// A budget of `steps`, or `None` above [`MAX_STEP_BUDGET`].
    #[must_use]
    pub const fn new(steps: u64) -> Option<Self> {
        if steps <= MAX_STEP_BUDGET {
            Some(StepBudget(steps))
        } else {
            None
        }
    }

    /// The number of steps.
    #[must_use]
    pub const fn get(self) -> u64 {
        self.0
    }
}

/// How a run counts execution steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum StepPolicy {
    /// No cumulative instruction ceiling and no step accounting (the default).
    #[default]
    Ordinary,
    /// Execution stops with `VmError::StepBudgetExceeded` when the steps would exceed the budget.
    Finite(StepBudget),
}

impl StepPolicy {
    /// Finite execution with a budget of `steps`, or `None` above [`MAX_STEP_BUDGET`].
    #[must_use]
    pub const fn finite(steps: u64) -> Option<Self> {
        match StepBudget::new(steps) {
            Some(b) => Some(StepPolicy::Finite(b)),
            None => None,
        }
    }
}

/// Supported ceiling of `max_total_registers`: 2^27 register slots (4 GiB at 32 bytes per slot).
pub const MAX_SUPPORTED_TOTAL_REGISTERS: u64 = 1 << 27;
/// Supported ceiling of `max_call_depth`: 2^22 frames (about 160 MiB of frame records at 40 bytes each, plus
/// auxiliary entries; their registers are bounded separately by `max_total_registers`).
pub const MAX_SUPPORTED_CALL_DEPTH: u32 = 1 << 22;
/// Supported ceiling of `max_eq_work` and `max_resolve_work`: 2^26 work units per operation (an equality worklist
/// entry is 16 bytes, so at most 1 GiB of auxiliary memory per comparison).
pub const MAX_SUPPORTED_OPERATION_WORK: u64 = 1 << 26;

/// The VM's runtime resource budget. Configurable; defaults are provisional (see module docs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum registers in a single frame (validated before allocating the window).
    pub max_frame_registers: u32,
    /// Maximum **aggregate** registers across all active frames.
    pub max_total_registers: u64,
    /// Maximum call-stack depth.
    pub max_call_depth: u32,
    /// The execution-step policy: ordinary (no cumulative ceiling, the default) or finite (see the module docs).
    pub steps: StepPolicy,
    /// Maximum work units one structural-equality comparison (`CompositeEq` or `ValueEq`) may spend
    /// (A1.2). Bounds both comparison work and the equality worklist (auxiliary memory). Exceeding it is
    /// a controlled `VmError::EqLimitExceeded` for both `==` and `!=`. Per-comparison (reset for each
    /// comparison); under a finite step policy the same units are also charged to the step budget, which is
    /// whole-execution.
    pub max_eq_work: u64,
    /// Maximum work units of one keyed collection operation (and of each construction entry): one per value node of
    /// the unfolded argument key, plus its string bytes, plus every unit of every key comparison, cumulatively, in
    /// ordinary and finite execution. Exceeding it is the controlled `VmError::KeyWorkLimitExceeded`, charged before
    /// the work; supported range `0..=MAX_SUPPORTED_OPERATION_WORK`.
    pub max_key_work: u64,
    /// **L13** — maximum work of a **single** runtime type-resolution site execution (a generic `Call`
    /// resolving its type arguments and parameter types, an open `NewRecord`/`NewEnum` construction, or the
    /// return-type check of a generic function): one unit per type-expression node substituted and one per
    /// frozen-table lookup. Exceeding it is the controlled `ResolveLimitExceeded`. It bounds one site
    /// execution, not how often a site runs: under a finite step policy every unit is **also** charged to the step
    /// budget, which is never reset. Ratified initial Alpha default `1 << 20`.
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
    /// Maximum live heap objects. Default `u32::MAX` (unbounded in practice; only host memory bounds it): a finite
    /// value is an opt-in admission limit (`VmError::ObjectLimitExceeded`).
    pub max_objects: u32,
    /// Maximum heap payload bytes, charged by allocated capacity. Default `u64::MAX` (unbounded).
    pub max_heap_bytes: u64,
    /// Maximum bytes of per-run decoded program data (the run's internal instruction stream, reference-register sets
    /// and constant table), charged before each is built (`VmError::DecodedBytesExceeded`). Default `u64::MAX`
    /// (unbounded: the default refuses no program).
    pub max_decoded_bytes: u64,
    /// Maximum **preparation work** of one run: the work done on the verified module before its first instruction
    /// executes, in units charged **before** each phase does its work (`VmError::PrepareWorkExceeded`):
    /// one unit per function (sizing), one per closed type of the verified universe (the run's single type
    /// resolver), one per native of the host catalog (its agreement with the verified registry), one per instruction
    /// for the reference-register sets, one per instruction for the internal instruction stream, and one per
    /// constant. Each phase makes a bounded number of passes over what it was charged for, so a run's preparation
    /// work is linear in those five sizes and never a product of two of them. It is separate from the step budget
    /// (execution), from `max_decoded_bytes` (retained bytes) and from the verifier's own budgets. Default `u64::MAX`
    /// (unbounded: the default refuses no program).
    pub max_prepare_work: u64,
}

/// Supported ceilings of the v6 VM limits (configuration above them is refused before execution, never clamped).
pub const MAX_SUPPORTED_CLEANUP_ENTRIES: u32 = 1 << 20;
pub const MAX_SUPPORTED_ERROR_SECONDARIES: u32 = 4096;
pub const MAX_SUPPORTED_ERROR_WEIGHT: u64 = 1 << 20;
pub const MAX_SUPPORTED_REPORT_SECONDARIES: u32 = 4096;
pub const MAX_SUPPORTED_HANDLE_SLOTS: u32 = 1 << 20;

impl Default for Limits {
    fn default() -> Self {
        // Provisional admission defaults. `max_total_registers = 1,048,576` (32 MiB of register slots) is an
        // **independent** bound — less than `max_frame_registers × max_call_depth` (4096 × 1024 = 4,194,304) — so it
        // constrains aggregate frame memory beyond what the individual caps imply.
        Limits {
            max_frame_registers: 4096,
            max_total_registers: 1_048_576,
            max_call_depth: 1024,
            steps: StepPolicy::Ordinary,
            // Default: 1 << 20 work units per structural-equality comparison, mirroring
            // `MAX_PRINT_WORK`. Bounds time and the equality worklist (aux memory ≤ ~16 MiB worst case).
            max_eq_work: crate::value::MAX_EQ_WORK,
            max_key_work: crate::collections::MAX_KEY_WORK,
            max_resolve_work: 1 << 20,
            max_cleanup_entries: 65_536,
            max_error_secondaries: 64,
            max_error_weight: 4096,
            max_report_secondaries: 64,
            max_handle_slots: 65_536,
            max_objects: u32::MAX,
            max_heap_bytes: u64::MAX,
            max_decoded_bytes: u64::MAX,
            max_prepare_work: u64::MAX,
        }
    }
}

impl Limits {
    /// Validates every limit against its supported range (and `max_frame_registers <= max_total_registers`), before
    /// any execution.
    ///
    /// # Errors
    /// [`crate::VmError::UnsupportedLimit`] naming the first out-of-range limit.
    pub fn validate(&self) -> Result<(), crate::VmError> {
        let checks: [(&'static str, u64, u64, u64); 11] = [
            (
                "max_frame_registers",
                u64::from(self.max_frame_registers),
                0,
                self.max_total_registers.min(MAX_SUPPORTED_TOTAL_REGISTERS),
            ),
            (
                "max_total_registers",
                self.max_total_registers,
                0,
                MAX_SUPPORTED_TOTAL_REGISTERS,
            ),
            (
                "max_call_depth",
                u64::from(self.max_call_depth),
                0,
                u64::from(MAX_SUPPORTED_CALL_DEPTH),
            ),
            (
                "max_eq_work",
                self.max_eq_work,
                0,
                MAX_SUPPORTED_OPERATION_WORK,
            ),
            (
                "max_key_work",
                self.max_key_work,
                0,
                MAX_SUPPORTED_OPERATION_WORK,
            ),
            (
                "max_resolve_work",
                self.max_resolve_work,
                0,
                MAX_SUPPORTED_OPERATION_WORK,
            ),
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
    fn every_limit_is_validated_at_its_ceiling_and_one_above() {
        let ok = |l: Limits| l.validate().is_ok();
        let d = Limits::default();
        assert!(ok(Limits {
            max_total_registers: MAX_SUPPORTED_TOTAL_REGISTERS,
            ..d
        }));
        assert!(!ok(Limits {
            max_total_registers: MAX_SUPPORTED_TOTAL_REGISTERS + 1,
            ..d
        }));
        assert!(ok(Limits {
            max_call_depth: MAX_SUPPORTED_CALL_DEPTH,
            ..d
        }));
        assert!(!ok(Limits {
            max_call_depth: MAX_SUPPORTED_CALL_DEPTH + 1,
            ..d
        }));
        for (eq, resolve) in [
            (MAX_SUPPORTED_OPERATION_WORK, 1),
            (1, MAX_SUPPORTED_OPERATION_WORK),
        ] {
            assert!(ok(Limits {
                max_eq_work: eq,
                max_resolve_work: resolve,
                ..d
            }));
        }
        assert!(!ok(Limits {
            max_eq_work: MAX_SUPPORTED_OPERATION_WORK + 1,
            ..d
        }));
        assert!(!ok(Limits {
            max_resolve_work: MAX_SUPPORTED_OPERATION_WORK + 1,
            ..d
        }));
        // A frame may not be larger than the aggregate register budget (a frame that could never be admitted is a
        // configuration error, not a run-time failure).
        assert!(ok(Limits {
            max_frame_registers: 64,
            max_total_registers: 64,
            ..d
        }));
        assert!(!ok(Limits {
            max_frame_registers: 65,
            max_total_registers: 64,
            ..d
        }));
        // Zero stays a supported (degenerate) configuration for every limit that accepted it.
        assert!(ok(Limits {
            max_frame_registers: 0,
            max_total_registers: 0,
            max_call_depth: 0,
            max_eq_work: 0,
            max_resolve_work: 0,
            ..d
        }));
    }

    #[test]
    fn defaults_are_positive_and_configurable() {
        let d = Limits::default();
        assert!(d.max_frame_registers > 0 && d.max_call_depth > 0);
        assert_eq!(d.steps, StepPolicy::Ordinary);
        assert!(d.validate().is_ok());
        let custom = Limits {
            max_frame_registers: 16,
            ..Limits::default()
        };
        assert_eq!(custom.max_frame_registers, 16);
        assert_eq!(custom.max_call_depth, d.max_call_depth);
    }
}
