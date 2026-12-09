//! Resolution limits and the aggregate budget that charges them before the protected work.
//!
//! The default values are provisional engineering values. Each limit is configurable within `[1, ceiling]`; a value
//! outside that range is rejected, never clamped.

/// Configurable resolution limits. See [`ResolutionLimits::DEFAULT`] and [`ResolutionLimits::CEILING`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ResolutionLimits {
    /// Packages in the resolver input (the application and every library).
    pub max_packages: u64,
    /// Alias records in the resolver input.
    pub max_aliases: u64,
    /// Modules discovered, the entry included.
    pub max_modules: u64,
    /// Bytes of one source file.
    pub max_file_bytes: u64,
    /// Bytes of all source files together.
    pub max_total_source_bytes: u64,
    /// Import declarations in all modules together.
    pub max_import_occurrences: u64,
    /// Segments of one module path, both as written and after normalization.
    pub max_path_segments: u64,
    /// Distinct module lookups that failed.
    pub max_failed_lookups: u64,
    /// Name associations made by imports (selective items, re-exports, aliases, wildcard expansion).
    ///
    /// The value bounds two phases, each with its own counter: the resolver charges the associations an import
    /// declares when it is discovered (before semantic analysis exists), and semantic name binding charges the
    /// binding sets it builds, including wildcard expansion and re-export propagation, which the resolver never
    /// performs. Neither phase's charge covers the other's work, so the total binding work of a compilation is at
    /// most twice this value.
    pub max_binding_work: u64,
    /// Logical bytes of names propagated between modules by name binding: every time an imported name is hashed,
    /// compared or bound in another module's scope, its length is charged before the operation. Bounds the time
    /// spent on long names reaching many importers; retained memory per binding does not depend on name length
    /// (names are shared). A logical-byte budget, not a process memory bound.
    pub max_binding_bytes: u64,
    /// Logical bytes of the program-wide names of the declarations of non-entry modules
    /// (`<canonical module name>.<name>`), counted once per copy the compiler pipeline materializes (semantic
    /// analysis, the published model, lowering and the bytecode names). Charged by a preflight before any declaration is
    /// registered. Bounds the product of declaration count and canonical-name length; not a process memory bound.
    pub max_declaration_name_bytes: u64,
    /// Resolution work: path normalization, lookups, edges, graph traversal and diagnostic preparation. The command
    /// line also uses this value as the bound of semantic analysis's ambiguous-name lookup work (a separate counter,
    /// for work the resolver does not perform).
    pub max_resolution_work: u64,
}

impl ResolutionLimits {
    /// Default values (provisional).
    pub const DEFAULT: ResolutionLimits = ResolutionLimits {
        max_packages: 256,
        max_aliases: 1_024,
        max_modules: 4_096,
        max_file_bytes: 16 << 20,
        max_total_source_bytes: 64 << 20,
        max_import_occurrences: 65_536,
        max_path_segments: 32,
        max_failed_lookups: 64,
        max_binding_work: 1 << 20,
        max_binding_bytes: 64 << 20,
        max_declaration_name_bytes: 64 << 20,
        max_resolution_work: 4 << 20,
    };

    /// Supported ceilings. Every ceiling keeps the global source offset space (`u32`) and all counters far from
    /// overflow: 256 MiB of source plus one gap byte per module stays below 4 GiB.
    pub const CEILING: ResolutionLimits = ResolutionLimits {
        max_packages: 4_096,
        max_aliases: 65_536,
        max_modules: 65_536,
        max_file_bytes: 64 << 20,
        max_total_source_bytes: 256 << 20,
        max_import_occurrences: 1 << 20,
        max_path_segments: 256,
        max_failed_lookups: 4_096,
        max_binding_work: 16 << 20,
        max_binding_bytes: 1 << 30,
        max_declaration_name_bytes: 1 << 30,
        max_resolution_work: 64 << 20,
    };

    fn fields(&self) -> [(&'static str, u64); 12] {
        [
            ("max_packages", self.max_packages),
            ("max_aliases", self.max_aliases),
            ("max_modules", self.max_modules),
            ("max_file_bytes", self.max_file_bytes),
            ("max_total_source_bytes", self.max_total_source_bytes),
            ("max_import_occurrences", self.max_import_occurrences),
            ("max_path_segments", self.max_path_segments),
            ("max_failed_lookups", self.max_failed_lookups),
            ("max_binding_work", self.max_binding_work),
            ("max_binding_bytes", self.max_binding_bytes),
            (
                "max_declaration_name_bytes",
                self.max_declaration_name_bytes,
            ),
            ("max_resolution_work", self.max_resolution_work),
        ]
    }

    /// Checks every limit is within `[1, ceiling]`. The first offending limit is reported; nothing is clamped.
    pub fn validate(&self) -> Result<(), LimitError> {
        for ((name, value), (_, ceiling)) in self.fields().into_iter().zip(Self::CEILING.fields()) {
            if value == 0 || value > ceiling {
                return Err(LimitError {
                    limit: name,
                    value,
                    ceiling,
                });
            }
        }
        Ok(())
    }
}

impl Default for ResolutionLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// A configured limit outside its supported range `[1, ceiling]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LimitError {
    pub limit: &'static str,
    pub value: u64,
    pub ceiling: u64,
}

/// The budget dimension that ran out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dimension {
    Modules,
    SourceBytes,
    ImportOccurrences,
    PathSegments,
    FailedLookups,
    BindingWork,
    ResolutionWork,
}

impl Dimension {
    #[must_use]
    pub fn describe(self) -> &'static str {
        match self {
            Dimension::Modules => "modules",
            Dimension::SourceBytes => "source bytes",
            Dimension::ImportOccurrences => "import declarations",
            Dimension::PathSegments => "module path segments",
            Dimension::FailedLookups => "failed module lookups",
            Dimension::BindingWork => "import binding work",
            Dimension::ResolutionWork => "resolution work",
        }
    }
}

/// Aggregate counters for one compilation. Every `charge_*` call checks the limit **before** the caller does the work
/// it pays for, with checked arithmetic; on failure nothing is charged and the caller must not do the work.
#[derive(Debug)]
pub struct Budget {
    limits: ResolutionLimits,
    modules: u64,
    source_bytes: u64,
    import_occurrences: u64,
    failed_lookups: u64,
    /// Failed-lookup units reserved for lookups in progress.
    reserved_failures: u64,
    binding_work: u64,
    resolution_work: u64,
}

fn charge(counter: &mut u64, amount: u64, limit: u64, d: Dimension) -> Result<(), Dimension> {
    match counter.checked_add(amount) {
        Some(next) if next <= limit => {
            *counter = next;
            Ok(())
        }
        _ => Err(d),
    }
}

impl Budget {
    /// A fresh budget. `limits` must already be validated.
    #[must_use]
    pub fn new(limits: ResolutionLimits) -> Self {
        Budget {
            limits,
            modules: 0,
            source_bytes: 0,
            import_occurrences: 0,
            failed_lookups: 0,
            reserved_failures: 0,
            binding_work: 0,
            resolution_work: 0,
        }
    }

    #[must_use]
    pub fn limits(&self) -> &ResolutionLimits {
        &self.limits
    }

    pub fn charge_module(&mut self) -> Result<(), Dimension> {
        charge(
            &mut self.modules,
            1,
            self.limits.max_modules,
            Dimension::Modules,
        )
    }

    /// The most bytes a read may retain now: the per-file limit or what is left of the aggregate, whichever is
    /// smaller.
    #[must_use]
    pub fn read_allowance(&self) -> u64 {
        let remaining = self
            .limits
            .max_total_source_bytes
            .saturating_sub(self.source_bytes);
        remaining.min(self.limits.max_file_bytes)
    }

    pub fn charge_source_bytes(&mut self, n: u64) -> Result<(), Dimension> {
        charge(
            &mut self.source_bytes,
            n,
            self.limits.max_total_source_bytes,
            Dimension::SourceBytes,
        )
    }

    pub fn charge_import_occurrence(&mut self) -> Result<(), Dimension> {
        charge(
            &mut self.import_occurrences,
            1,
            self.limits.max_import_occurrences,
            Dimension::ImportOccurrences,
        )
    }

    /// Checks a path length (written or normalized) against the segment limit. Not a cumulative counter.
    pub fn check_path_segments(&self, n: usize) -> Result<(), Dimension> {
        if u64::try_from(n).map_or(true, |n| n > self.limits.max_path_segments) {
            Err(Dimension::PathSegments)
        } else {
            Ok(())
        }
    }

    /// Reserves one failed-lookup unit before a lookup that may fail. The reservation counts against the limit until
    /// it is released (the lookup succeeded) or committed (it failed).
    pub fn reserve_failed_lookup(&mut self) -> Result<(), Dimension> {
        let in_use = self
            .failed_lookups
            .checked_add(self.reserved_failures)
            .ok_or(Dimension::FailedLookups)?;
        if in_use >= self.limits.max_failed_lookups {
            return Err(Dimension::FailedLookups);
        }
        self.reserved_failures += 1;
        Ok(())
    }

    /// The lookup succeeded: the reserved unit is returned.
    pub fn release_failed_lookup(&mut self) {
        self.reserved_failures = self.reserved_failures.saturating_sub(1);
    }

    /// The lookup failed: the reserved unit is kept for good.
    pub fn commit_failed_lookup(&mut self) {
        self.reserved_failures = self.reserved_failures.saturating_sub(1);
        self.failed_lookups = self.failed_lookups.saturating_add(1);
    }

    pub fn charge_binding(&mut self, n: u64) -> Result<(), Dimension> {
        charge(
            &mut self.binding_work,
            n,
            self.limits.max_binding_work,
            Dimension::BindingWork,
        )
    }

    pub fn charge_work(&mut self, n: u64) -> Result<(), Dimension> {
        charge(
            &mut self.resolution_work,
            n,
            self.limits.max_resolution_work,
            Dimension::ResolutionWork,
        )
    }

    /// Counters, for evidence and tests: `(modules, source bytes, import occurrences, failed lookups, binding work,
    /// resolution work)`.
    #[must_use]
    pub fn counters(&self) -> (u64, u64, u64, u64, u64, u64) {
        (
            self.modules,
            self.source_bytes,
            self.import_occurrences,
            self.failed_lookups,
            self.binding_work,
            self.resolution_work,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_and_ceilings_validate_and_out_of_range_values_are_rejected_not_clamped() {
        assert_eq!(ResolutionLimits::DEFAULT.validate(), Ok(()));
        assert_eq!(ResolutionLimits::CEILING.validate(), Ok(()));
        let mut l = ResolutionLimits::DEFAULT;
        l.max_modules = 0;
        assert_eq!(
            l.validate(),
            Err(LimitError {
                limit: "max_modules",
                value: 0,
                ceiling: 65_536
            })
        );
        let mut l = ResolutionLimits::DEFAULT;
        l.max_resolution_work = ResolutionLimits::CEILING.max_resolution_work + 1;
        assert_eq!(l.validate().unwrap_err().limit, "max_resolution_work");
        let mut l = ResolutionLimits::DEFAULT;
        l.max_binding_bytes = ResolutionLimits::CEILING.max_binding_bytes + 1;
        assert_eq!(l.validate().unwrap_err().limit, "max_binding_bytes");
        let mut l = ResolutionLimits::DEFAULT;
        l.max_binding_bytes = 0;
        assert_eq!(l.validate().unwrap_err().limit, "max_binding_bytes");
        let mut l = ResolutionLimits::DEFAULT;
        l.max_binding_bytes = ResolutionLimits::CEILING.max_binding_bytes;
        assert_eq!(l.validate(), Ok(()));
        for (v, ok) in [
            (0, false),
            (1, true),
            (ResolutionLimits::CEILING.max_declaration_name_bytes, true),
            (
                ResolutionLimits::CEILING.max_declaration_name_bytes + 1,
                false,
            ),
            (u64::MAX, false),
        ] {
            let mut l = ResolutionLimits::DEFAULT;
            l.max_declaration_name_bytes = v;
            assert_eq!(l.validate().is_ok(), ok, "{v}");
            if !ok {
                assert_eq!(
                    l.validate().unwrap_err().limit,
                    "max_declaration_name_bytes"
                );
            }
        }
        let mut l = ResolutionLimits::DEFAULT;
        l.max_failed_lookups = u64::MAX;
        assert_eq!(l.validate().unwrap_err().limit, "max_failed_lookups");
        // The minimum (1 everywhere) is a supported configuration.
        let one = ResolutionLimits {
            max_packages: 1,
            max_aliases: 1,
            max_modules: 1,
            max_file_bytes: 1,
            max_total_source_bytes: 1,
            max_import_occurrences: 1,
            max_path_segments: 1,
            max_failed_lookups: 1,
            max_binding_work: 1,
            max_binding_bytes: 1,
            max_declaration_name_bytes: 1,
            max_resolution_work: 1,
        };
        assert_eq!(one.validate(), Ok(()));
    }

    #[test]
    fn the_ceiling_source_space_fits_the_global_offset_space() {
        // Every module adds one gap byte to the offset space; the worst case must stay below u32::MAX.
        let worst = ResolutionLimits::CEILING.max_total_source_bytes
            + ResolutionLimits::CEILING.max_modules;
        assert!(worst < u64::from(u32::MAX));
    }

    #[test]
    fn charges_fail_at_limit_plus_one_without_charging() {
        let mut l = ResolutionLimits::DEFAULT;
        l.max_binding_work = 10;
        let mut b = Budget::new(l);
        assert_eq!(b.charge_binding(10), Ok(()));
        assert_eq!(b.charge_binding(1), Err(Dimension::BindingWork));
        assert_eq!(b.counters().4, 10);
        // Overflowing amounts fail too.
        let mut b = Budget::new(l);
        assert_eq!(b.charge_binding(u64::MAX), Err(Dimension::BindingWork));
        assert_eq!(b.counters().4, 0);
    }

    #[test]
    fn failed_lookup_reservations_are_released_on_success() {
        let mut l = ResolutionLimits::DEFAULT;
        l.max_failed_lookups = 2;
        let mut b = Budget::new(l);
        // Many successful lookups never exhaust the failed-lookup allowance.
        for _ in 0..100 {
            b.reserve_failed_lookup().unwrap();
            b.release_failed_lookup();
        }
        assert_eq!(b.counters().3, 0);
        // Two failures use it up; the third reservation is refused before any lookup happens.
        b.reserve_failed_lookup().unwrap();
        b.commit_failed_lookup();
        b.reserve_failed_lookup().unwrap();
        b.commit_failed_lookup();
        assert_eq!(b.reserve_failed_lookup(), Err(Dimension::FailedLookups));
        // An outstanding reservation counts against the limit.
        let mut b = Budget::new(l);
        b.reserve_failed_lookup().unwrap();
        b.reserve_failed_lookup().unwrap();
        assert_eq!(b.reserve_failed_lookup(), Err(Dimension::FailedLookups));
    }

    #[test]
    fn read_allowance_is_the_smaller_of_file_and_remaining_aggregate() {
        let mut l = ResolutionLimits::DEFAULT;
        l.max_file_bytes = 100;
        l.max_total_source_bytes = 250;
        let mut b = Budget::new(l);
        assert_eq!(b.read_allowance(), 100);
        b.charge_source_bytes(200).unwrap();
        assert_eq!(b.read_allowance(), 50);
        b.charge_source_bytes(50).unwrap();
        assert_eq!(b.read_allowance(), 0);
        assert_eq!(b.charge_source_bytes(1), Err(Dimension::SourceBytes));
    }

    #[test]
    fn path_segment_check_is_inclusive() {
        let mut l = ResolutionLimits::DEFAULT;
        l.max_path_segments = 3;
        let b = Budget::new(l);
        assert_eq!(b.check_path_segments(3), Ok(()));
        assert_eq!(b.check_path_segments(4), Err(Dimension::PathSegments));
    }
}
