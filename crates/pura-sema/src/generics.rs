//! A1.3 generics — resource limits.
//!
//! The **ratified initial Alpha defaults** for the generics (closed subset) resource budget. They are
//! **configurable** and **subject to later evidence-based revision** — they are **not** benchmark-proven
//! optimal values.
//!
//! These limits bound **language-level** resource consumption and yield a **controlled** error instead
//! of unbounded language-level allocation; they do **not**, and cannot, guarantee operating-system
//! memory availability. Per-item caps (params/depth) do **not** by themselves bound aggregate usage, so
//! both per-item and aggregate caps are present. Every aggregate counter is `u64` and charged with
//! `checked_add` **before** the work/allocation it guards (never post-hoc).
//!
//! Enforcement points (each layer has its own copy of the limits it enforces): the per-item and metadata
//! caps at **decode**, the instantiation/closure and work caps at **verify**, inference work at
//! **sema**, and the resolve-work cap at **runtime** (per resolution site — generic calls and composite
//! constructions). Under the frozen canonical instance universe there is **no runtime instantiation
//! creation**, so a materialized instance set and its depth are exactly the frozen closure's and are
//! already bounded at verify by the distinct-instantiations and depth caps.

/// Identifies a single generics resource limit, for diagnostics and controlled errors.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GenericsLimit {
    /// L1 — type parameters per declaration/function.
    TypeParamsPerDecl,
    /// L2 — type arguments per application (arity exactness; `= n_params`).
    TypeArgsArity,
    /// L3 — aggregate distinct concrete **type** instances per module (frozen universe size).
    DistinctInstantiations,
    /// L4 — `App` nesting depth of any instance.
    InstantiationDepth,
    /// L5 — aggregate `TypeExpr` nodes per module (including substitution/canonicalization-generated).
    TypeExprNodes,
    /// L6 — aggregate distinct concrete `(FuncIdx, canonical args)` function instantiations per module.
    FunctionInstantiations,
    /// L7 — aggregate substitution + canonicalization + growth-analysis steps (verify).
    SubstitutionWork,
    /// L8 — aggregate unification steps (sema inference).
    InferenceWork,
    /// L9 — aggregate capability-derivation steps (`caps_sym`; memoized and bounded).
    CapabilityDerivationWork,
    /// L10 — aggregate generic metadata bytes (decode, pre-allocation).
    GenericMetadataBytes,
    /// L13 — per-resolution-site `resolve` steps (runtime; calls and composite constructions).
    ResolveWork,
}

impl GenericsLimit {
    /// A short, stable identifier for diagnostics (English First).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            GenericsLimit::TypeParamsPerDecl => "max_type_params_per_decl",
            GenericsLimit::TypeArgsArity => "max_type_args",
            GenericsLimit::DistinctInstantiations => "max_distinct_instantiations",
            GenericsLimit::InstantiationDepth => "max_instantiation_depth",
            GenericsLimit::TypeExprNodes => "max_type_expr_nodes",
            GenericsLimit::FunctionInstantiations => "max_function_instantiations",
            GenericsLimit::SubstitutionWork => "max_substitution_work",
            GenericsLimit::InferenceWork => "max_inference_work",
            GenericsLimit::CapabilityDerivationWork => "max_capability_derivation_work",
            GenericsLimit::GenericMetadataBytes => "max_generic_metadata_bytes",
            GenericsLimit::ResolveWork => "max_resolve_work",
        }
    }
}

/// A controlled "generics resource limit exceeded" condition. Never a panic / host OOM: the consumer
/// maps this to the appropriate `DecodeError` / `VerifyError` / sema diagnostic / `VmError` at its layer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GenericsLimitExceeded {
    /// Which limit was hit.
    pub limit: GenericsLimit,
    /// The configured cap (maximum allowed).
    pub cap: u64,
    /// The value that would have exceeded the cap (`attempted`), i.e. `used + requested`. On `u64`
    /// overflow of the accumulator this is saturated to `u64::MAX` (still a controlled error).
    pub attempted: u64,
}

/// The configurable generics resource budget. Defaults are the ratified initial Alpha values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GenericsLimits {
    /// L1 (per declaration/function).
    pub max_type_params_per_decl: u32,
    /// L3 (aggregate / module).
    pub max_distinct_instantiations: u32,
    /// L4 (`App` nesting depth).
    pub max_instantiation_depth: u32,
    /// L5 (aggregate / module).
    pub max_type_expr_nodes: u32,
    /// L6 (aggregate / module).
    pub max_function_instantiations: u32,
    /// L7 (aggregate work).
    pub max_substitution_work: u64,
    /// L8 (aggregate work).
    pub max_inference_work: u64,
    /// L9 (aggregate work).
    pub max_capability_derivation_work: u64,
    /// L10 (aggregate bytes).
    pub max_generic_metadata_bytes: u64,
    /// L13 (per-resolution-site work).
    pub max_resolve_work: u64,
}

impl GenericsLimits {
    /// The ratified initial Alpha defaults. Configurable; **not** benchmark-proven optimal.
    pub const DEFAULT: Self = GenericsLimits {
        max_type_params_per_decl: 16,
        max_distinct_instantiations: 4096,
        max_instantiation_depth: 32,
        max_type_expr_nodes: 65_536,
        max_function_instantiations: 4096,
        max_substitution_work: 1 << 20,
        max_inference_work: 1 << 20,
        max_capability_derivation_work: 1 << 20,
        max_generic_metadata_bytes: 1 << 24,
        max_resolve_work: 1 << 20,
    };

    /// Per-item check: the number of type parameters on one declaration/function (L1). `n == cap` is
    /// allowed; `n == cap + 1` is the controlled error (exact boundary).
    ///
    /// # Errors
    /// [`GenericsLimitExceeded`] when `n` exceeds `max_type_params_per_decl`.
    pub const fn check_type_params(&self, n: u32) -> Result<(), GenericsLimitExceeded> {
        if n > self.max_type_params_per_decl {
            return Err(GenericsLimitExceeded {
                limit: GenericsLimit::TypeParamsPerDecl,
                cap: self.max_type_params_per_decl as u64,
                attempted: n as u64,
            });
        }
        Ok(())
    }

    /// Per-item check: arity exactness (L2). The number of type arguments must equal the declared number
    /// of parameters, and must not exceed L1 (a malformed over-arity is a controlled error, not a panic).
    ///
    /// # Errors
    /// [`GenericsLimitExceeded`] when `provided != declared` or `provided` exceeds L1.
    pub const fn check_arity(
        &self,
        declared: u32,
        provided: u32,
    ) -> Result<(), GenericsLimitExceeded> {
        if provided != declared || provided > self.max_type_params_per_decl {
            return Err(GenericsLimitExceeded {
                limit: GenericsLimit::TypeArgsArity,
                cap: declared as u64,
                attempted: provided as u64,
            });
        }
        Ok(())
    }

    /// Per-item check: `App` nesting depth (L4). `depth == cap` is allowed; `cap + 1` errors.
    ///
    /// # Errors
    /// [`GenericsLimitExceeded`] when `depth` exceeds `max_instantiation_depth`.
    pub const fn check_depth(&self, depth: u32) -> Result<(), GenericsLimitExceeded> {
        if depth > self.max_instantiation_depth {
            return Err(GenericsLimitExceeded {
                limit: GenericsLimit::InstantiationDepth,
                cap: self.max_instantiation_depth as u64,
                attempted: depth as u64,
            });
        }
        Ok(())
    }

    /// Opens an aggregate counter for the given limit, using this budget's cap for it. Use for L3, L5,
    /// L6 (counts), L7, L8, L9, L10, L13 (work/bytes). The caller charges **before** the guarded work.
    #[must_use]
    pub const fn counter(&self, limit: GenericsLimit) -> BudgetCounter {
        let cap = match limit {
            GenericsLimit::DistinctInstantiations => self.max_distinct_instantiations as u64,
            GenericsLimit::TypeExprNodes => self.max_type_expr_nodes as u64,
            GenericsLimit::FunctionInstantiations => self.max_function_instantiations as u64,
            GenericsLimit::SubstitutionWork => self.max_substitution_work,
            GenericsLimit::InferenceWork => self.max_inference_work,
            GenericsLimit::CapabilityDerivationWork => self.max_capability_derivation_work,
            GenericsLimit::GenericMetadataBytes => self.max_generic_metadata_bytes,
            GenericsLimit::ResolveWork => self.max_resolve_work,
            // Per-item limits are not aggregate counters; model them as a cap for uniformity.
            GenericsLimit::TypeParamsPerDecl => self.max_type_params_per_decl as u64,
            GenericsLimit::InstantiationDepth => self.max_instantiation_depth as u64,
            GenericsLimit::TypeArgsArity => self.max_type_params_per_decl as u64,
        };
        BudgetCounter {
            used: 0,
            cap,
            limit,
        }
    }
}

impl Default for GenericsLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// An aggregate budget counter that charges work/counts/bytes **before** they are performed, failing
/// closed with a controlled [`GenericsLimitExceeded`] rather than overflowing or over-allocating.
#[derive(Clone, Copy, Debug)]
pub struct BudgetCounter {
    used: u64,
    cap: u64,
    limit: GenericsLimit,
}

impl BudgetCounter {
    /// Charges `n` units against the budget **before** the work they account for. `used + n <= cap`
    /// succeeds (so charging exactly up to `cap` is allowed); the first unit beyond `cap` errors.
    /// Uses `checked_add`, so a `u64` overflow is itself reported as the controlled error (attempted
    /// saturated to `u64::MAX`), never a wrap.
    ///
    /// # Errors
    /// [`GenericsLimitExceeded`] when the charge would exceed the cap (or overflow the accumulator).
    pub fn charge(&mut self, n: u64) -> Result<(), GenericsLimitExceeded> {
        let attempted = self.used.checked_add(n);
        match attempted {
            Some(total) if total <= self.cap => {
                self.used = total;
                Ok(())
            }
            Some(total) => Err(GenericsLimitExceeded {
                limit: self.limit,
                cap: self.cap,
                attempted: total,
            }),
            None => Err(GenericsLimitExceeded {
                limit: self.limit,
                cap: self.cap,
                attempted: u64::MAX,
            }),
        }
    }

    /// The units charged so far.
    #[must_use]
    pub const fn used(&self) -> u64 {
        self.used
    }

    /// The configured cap.
    #[must_use]
    pub const fn cap(&self) -> u64 {
        self.cap
    }

    /// The limit this counter enforces.
    #[must_use]
    pub const fn limit(&self) -> GenericsLimit {
        self.limit
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_match_ratified_d5_values() {
        let l = GenericsLimits::DEFAULT;
        assert_eq!(l.max_type_params_per_decl, 16);
        assert_eq!(l.max_distinct_instantiations, 4096);
        assert_eq!(l.max_instantiation_depth, 32);
        assert_eq!(l.max_type_expr_nodes, 65_536);
        assert_eq!(l.max_function_instantiations, 4096);
        assert_eq!(l.max_substitution_work, 1 << 20);
        assert_eq!(l.max_inference_work, 1 << 20);
        assert_eq!(l.max_capability_derivation_work, 1 << 20);
        assert_eq!(l.max_generic_metadata_bytes, 1 << 24);
        assert_eq!(l.max_resolve_work, 1 << 20);
        assert_eq!(GenericsLimits::default(), l);
    }

    #[test]
    fn type_params_exact_boundary() {
        let l = GenericsLimits::DEFAULT;
        assert!(l.check_type_params(0).is_ok());
        assert!(l.check_type_params(16).is_ok()); // == cap
        let err = l.check_type_params(17).unwrap_err(); // cap + 1
        assert_eq!(err.limit, GenericsLimit::TypeParamsPerDecl);
        assert_eq!(err.cap, 16);
        assert_eq!(err.attempted, 17);
    }

    #[test]
    fn depth_exact_boundary() {
        let l = GenericsLimits::DEFAULT;
        assert!(l.check_depth(32).is_ok()); // == cap
        assert!(l.check_depth(33).is_err()); // cap + 1
    }

    #[test]
    fn arity_exactness_and_over_arity() {
        let l = GenericsLimits::DEFAULT;
        assert!(l.check_arity(2, 2).is_ok());
        assert!(l.check_arity(2, 1).is_err()); // under
        assert!(l.check_arity(2, 3).is_err()); // over
                                               // Over L1 even if "declared" matches would be rejected (malformed): declared huge.
        assert!(l.check_arity(17, 17).is_err());
    }

    #[test]
    fn aggregate_counter_exact_boundary() {
        let l = GenericsLimits::DEFAULT;
        let mut c = l.counter(GenericsLimit::DistinctInstantiations);
        assert_eq!(c.cap(), 4096);
        // Charge exactly up to the cap in chunks: allowed.
        for _ in 0..4096 {
            c.charge(1).unwrap();
        }
        assert_eq!(c.used(), 4096);
        // One more unit beyond the cap: controlled error (exact +1 boundary).
        let err = c.charge(1).unwrap_err();
        assert_eq!(err.limit, GenericsLimit::DistinctInstantiations);
        assert_eq!(err.cap, 4096);
        assert_eq!(err.attempted, 4097);
    }

    #[test]
    fn aggregate_counter_single_large_charge_at_boundary() {
        let l = GenericsLimits::DEFAULT;
        let mut c = l.counter(GenericsLimit::SubstitutionWork);
        c.charge(1 << 20).unwrap(); // exactly cap
        assert!(c.charge(1).is_err()); // + 1
    }

    #[test]
    fn aggregate_counter_rejects_overflow_before_wrap() {
        let l = GenericsLimits::DEFAULT;
        let mut c = l.counter(GenericsLimit::GenericMetadataBytes);
        // A charge that would overflow u64 is reported as a controlled error, never wrapped.
        let err = c.charge(u64::MAX).unwrap_err();
        assert_eq!(err.limit, GenericsLimit::GenericMetadataBytes);
        // used stays 0 (fail-closed: nothing charged on error).
        assert_eq!(c.used(), 0);
    }

    #[test]
    fn limit_names_are_stable() {
        assert_eq!(
            GenericsLimit::DistinctInstantiations.as_str(),
            "max_distinct_instantiations"
        );
        assert_eq!(GenericsLimit::ResolveWork.as_str(), "max_resolve_work");
    }
}
