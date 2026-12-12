//! Structured diagnostics for Pura-Lang (Milestone 0).
//!
//! Contract (MILESTONE_0 §10, T-H/T-Q): every error has a **category + stable code +
//! message + location (span)**. The conformance suite compares **category:code**, not the
//! full message text (which may evolve). No secrets/sensitive data (§14).

use std::borrow::Cow;

use pura_span::{SourceFile, SourceSet, Span};

/// The most UTF-8 bytes a diagnostic message spends on one presented piece of program text that is not written at the
/// diagnostic's location — a rendered type, or a name copied from its declaration — the elision marker included.
/// Presentation only: names and types of any length remain valid program text.
pub const PRESENTATION_MAX_BYTES: usize = 4096;

/// The marker that stands for the elided rest of a presented piece of text (U+2026, 3 bytes).
pub const ELISION: &str = "\u{2026}";

/// The largest `i <= at` (capped at `s.len()`) such that `s[..i]` ends on a character boundary.
#[must_use]
pub fn floor_char_boundary(s: &str, at: usize) -> usize {
    let mut i = at.min(s.len());
    while !s.is_char_boundary(i) {
        i -= 1;
    }
    i
}

/// `text` as a diagnostic message presents it: unchanged (borrowed) when it has at most [`PRESENTATION_MAX_BYTES`]
/// bytes; otherwise its longest prefix that ends on a character boundary and has at most
/// `PRESENTATION_MAX_BYTES - ELISION.len()` bytes, followed by [`ELISION`]. Only the kept prefix is copied, into a
/// buffer of exactly the presented size.
#[must_use]
pub fn presented(text: &str) -> Cow<'_, str> {
    if text.len() <= PRESENTATION_MAX_BYTES {
        return Cow::Borrowed(text);
    }
    let cut = floor_char_boundary(text, PRESENTATION_MAX_BYTES - ELISION.len());
    let mut out = String::with_capacity(cut + ELISION.len());
    out.push_str(&text[..cut]);
    out.push_str(ELISION);
    Cow::Owned(out)
}

/// Stable semantic category of a diagnostic (MILESTONE_0 §10 — error planes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Category {
    /// Lexical error (tokenization).
    Lexical,
    /// Syntax error (parser).
    Syntax,
    /// Semantic error (name resolution, type checking — M0.2).
    Semantic,
    /// Module-resolution error (A4): resolver input, module paths, source access, the import graph.
    Module,
}

impl Category {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Category::Lexical => "lexical",
            Category::Syntax => "syntax",
            Category::Semantic => "semantic",
            Category::Module => "module",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

/// A structured diagnostic. `code` is stable (e.g. "E0001"); `message` is presentation only.
#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub category: Category,
    pub code: &'static str,
    pub message: String,
    pub span: Span,
}

impl Diagnostic {
    #[must_use]
    pub fn error(
        category: Category,
        code: &'static str,
        message: impl Into<String>,
        span: Span,
    ) -> Self {
        Diagnostic {
            severity: Severity::Error,
            category,
            code,
            message: message.into(),
            span,
        }
    }

    /// A non-blocking warning. Its `category:code` identity is stable exactly like an error's;
    /// severity is a separate axis, so a code is not tied to a single severity. A warning does
    /// not make [`Diagnostics::has_errors`] true and does not gate later phases.
    #[must_use]
    pub fn warning(
        category: Category,
        code: &'static str,
        message: impl Into<String>,
        span: Span,
    ) -> Self {
        Diagnostic {
            severity: Severity::Warning,
            category,
            code,
            message: message.into(),
            span,
        }
    }

    /// Stable semantic identity used by the conformance suite: `category:code`.
    #[must_use]
    pub fn semantic_id(&self) -> String {
        format!("{}:{}", self.category.as_str(), self.code)
    }

    /// Human-readable rendering for a diagnostic whose span lies in the global offset space of `set` (A4): the file is
    /// found from the span's start, and the span is made file-local before rendering exactly as [`Diagnostic::render`]
    /// does for a single file. For a set holding one file at base 0 the output is identical to `render`.
    #[must_use]
    pub fn render_in(&self, set: &SourceSet) -> String {
        match set.locate(self.span.lo) {
            Some((id, sf, lo)) => {
                let base = set.base(id).unwrap_or(0);
                let hi = self.span.hi.saturating_sub(base).max(lo);
                let local = Diagnostic {
                    span: Span::new(lo, hi),
                    ..self.clone()
                };
                local.render(sf)
            }
            None => format!(
                "{sev}[{code}] ({cat}): {msg}",
                sev = self.severity.as_str(),
                code = self.code,
                cat = self.category.as_str(),
                msg = self.message,
            ),
        }
    }

    /// Human-readable rendering with `file:line:column` + the source line + a caret.
    #[must_use]
    pub fn render(&self, sf: &SourceFile) -> String {
        let lc = sf.line_col(self.span.lo);
        let line_text = sf.line_text(self.span.lo);
        let caret_pad = (lc.col.saturating_sub(1)) as usize;
        let caret_len = (self.span.len().max(1) as usize).min(line_text.len().max(1));
        let caret = format!("{}{}", " ".repeat(caret_pad), "^".repeat(caret_len.max(1)));
        format!(
            "{sev}[{code}] ({cat}): {msg}\n  --> {name}:{line}:{col}\n   | {line_text}\n   | {caret}",
            sev = self.severity.as_str(),
            code = self.code,
            cat = self.category.as_str(),
            msg = self.message,
            name = sf.name,
            line = lc.line,
            col = lc.col,
            line_text = line_text,
            caret = caret,
        )
    }
}

/// Provisional compilation-wide **diagnostic budget** (ratified *shape*, default value).
///
/// This is a **single aggregate** limit over the diagnostics **stored** for one compilation. Errors are
/// admission (exceeding the budget makes the compilation incomplete); warnings are presentation (at most half
/// of the budget is shown, the rest are counted). The value is the previously adopted provisional limit; it is
/// configurable via [`Diagnostics::with_budget`] so a stricter environment can tighten it.
pub const DEFAULT_DIAGNOSTIC_BUDGET: usize = 100;

/// Reserved **terminal** diagnostic code emitted once when the error budget is exhausted. It marks
/// the compilation **incomplete** and stops further diagnostic accumulation (bounded memory under
/// adversarial input).
///
/// `E0098` is drawn from the reserved **compiler-internal band `E0090`–`E0099`**, kept separate from
/// the frontend diagnostic range (lexer/parser/sema, currently `E0001`–`E0026`), so this terminal
/// marker cannot collide with a real language diagnostic (verified: no other `E0098` exists in the
/// workspace). See [`BUDGET_EXHAUSTED_CODE`] reservation test.
pub const BUDGET_EXHAUSTED_CODE: &str = "E0098";

/// A collection of diagnostics produced by a compilation, with a single compilation-wide **budget**.
///
/// The budget makes adversarial or pathological input unable to produce an unbounded number of stored
/// diagnostics / unbounded memory growth. A program can never store more than `budget` diagnostics in
/// **total**, including the terminal marker (at most `budget - 1` ordinary ones):
///
/// - **Errors** (admission): when an error finds no ordinary slot left, a single terminal diagnostic
///   ([`BUDGET_EXHAUSTED_CODE`]) is emitted, the compilation is marked **incomplete**, and further errors are
///   dropped.
/// - **Warnings** (presentation): kept warnings occupy at most `budget / 2` slots and never the terminal's;
///   any other warning is only counted ([`Diagnostics::omitted_warnings`]). Warnings are **never**
///   reinterpreted as errors, never set [`Diagnostics::has_errors`] and never mark the compilation incomplete,
///   so a valid program is not refused because of its warnings, and because warnings cannot fill the other half
///   of the budget, they never displace the errors of an invalid program.
///
/// This type is the generic bounded **collector**: each instance enforces the aggregate limit on the
/// diagnostics *it* retains. The compilation-wide **production** bound is enforced by the driver
/// pipeline, which threads the **remaining** budget into each successive stage: the first stage is given
/// the full [`DEFAULT_DIAGNOSTIC_BUDGET`]; each later stage is constructed with
/// [`Diagnostics::with_budget`]`(remaining)`, where `remaining` is the full budget minus what the
/// aggregate has already retained (or `0` once it is exhausted), and every stage's output is merged into
/// the one aggregate via [`Diagnostics::absorb`]. Because no stage is ever granted more than the whole
/// compilation has left, the **total** diagnostics produced across all stages cannot exceed one budget —
/// it is not `budget` per stage. A zero budget is valid: nothing is stored, any error marks the compilation
/// incomplete and any warning is only counted.
///
/// This budget bounds **retained diagnostics** (the count of stored [`Diagnostic`] items), which is what
/// governs reporting size and diagnostic-memory growth. It is deliberately **not** a limit on total
/// computational work, on wall-clock time, or on transient allocations a stage may make internally while
/// analyzing a program; those are separate concerns with their own mechanisms (e.g. the VM work budget)
/// and are not what this counter measures.
#[derive(Clone, Debug)]
pub struct Diagnostics {
    items: Vec<Diagnostic>,
    budget: usize,
    budget_exhausted: bool,
    error_count: usize,
    warning_count: usize,
    /// Warnings not kept because no room was left for them (presentation only; never makes a compilation incomplete).
    omitted_warnings: usize,
}

impl Default for Diagnostics {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            budget: DEFAULT_DIAGNOSTIC_BUDGET,
            budget_exhausted: false,
            error_count: 0,
            warning_count: 0,
            omitted_warnings: 0,
        }
    }
}

impl Diagnostics {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Create a collection with an explicit aggregate budget (e.g. stricter homologation).
    ///
    /// A budget of `0` is valid: the collector retains no diagnostics at all — not even the
    /// terminal marker — and any attempt to record one marks the compilation incomplete
    /// ([`Diagnostics::budget_exhausted`]) without storing anything, so the total never exceeds zero.
    #[must_use]
    pub fn with_budget(budget: usize) -> Self {
        Self {
            budget,
            ..Self::default()
        }
    }

    /// Record a diagnostic, subject to the single compilation-wide aggregate budget.
    ///
    /// **Errors** are admission: once the aggregate count (errors + kept warnings) reaches the budget, a single
    /// terminal diagnostic ([`BUDGET_EXHAUSTED_CODE`]) is emitted, the compilation is marked incomplete, and every
    /// subsequent diagnostic is dropped. **Warnings** are presentation: kept warnings occupy at most half of the
    /// budget (so the other half always stays available for errors, which are never displaced by warnings) and
    /// never the terminal marker's slot; any other warning is counted as omitted ([`Diagnostics::omitted_warnings`]).
    /// A warning never marks the compilation incomplete, so a valid program is never refused because it has many
    /// warnings. Storage stays bounded by the budget either way.
    pub fn push(&mut self, d: Diagnostic) {
        if d.severity == Severity::Warning {
            if !self.budget_exhausted
                && self.warning_count < self.budget / 2
                && self.count() + 1 < self.budget
            {
                self.warning_count += 1;
                self.items.push(d);
            } else {
                self.omitted_warnings = self.omitted_warnings.saturating_add(1);
            }
            return;
        }
        if self.budget_exhausted {
            return;
        }
        // Zero-budget edge: a configured budget of zero leaves no slot even for the terminal
        // marker, so the stored total must stay at zero. A dropped diagnostic still means something was
        // suppressed, so the compilation is INCOMPLETE — mark it exhausted (fail-closed) but store
        // nothing. The total then never exceeds the configured budget, including the terminal.
        if self.budget == 0 {
            self.budget_exhausted = true;
            return;
        }
        // The terminal marker occupies one of the `budget` slots, so the TOTAL stored (ordinary
        // diagnostics + the terminal) never exceeds `budget` — the adopted contract is "100 including
        // the terminal". At most `budget - 1` ordinary diagnostics are kept; the next one is replaced
        // by the single terminal marker.
        if self.count() + 1 >= self.budget {
            self.push_terminal(d.span);
            return;
        }
        self.error_count += 1;
        self.items.push(d);
    }

    /// Emits the single terminal marker (idempotent) and marks the compilation incomplete.
    fn push_terminal(&mut self, span: Span) {
        if self.budget_exhausted {
            return;
        }
        // A zero budget cannot hold even the terminal marker; the compilation is still incomplete.
        if self.budget == 0 {
            self.budget_exhausted = true;
            return;
        }
        self.items.push(Diagnostic::error(
            Category::Semantic,
            BUDGET_EXHAUSTED_CODE,
            format!(
                "diagnostic budget of {} exhausted; compilation is incomplete",
                self.budget
            ),
            span,
        ));
        self.budget_exhausted = true;
    }

    /// Merges another stage's diagnostics into this **aggregate** collector, under **this** collector's
    /// budget, re-enforcing the compilation-wide limit on the *merged* total. This merge is the final
    /// guard on the returned set; production is **also** bounded upstream, because the driver constructs
    /// each stage with only the aggregate's remaining budget (see the type-level note), so the total
    /// produced across all stages never exceeds one budget rather than one budget per stage. The other
    /// collector's own terminal marker (if any) is not copied — the aggregate terminal is re-derived here.
    /// Ordering is preserved.
    ///
    /// Incompleteness propagates: if the merged stage was itself budget-exhausted (its own output was
    /// truncated), the whole compilation is incomplete, so this collector is marked exhausted with a
    /// terminal marker even if its own count has not reached the aggregate budget — the merged stage
    /// already dropped diagnostics, so the compilation cannot be reported as complete.
    pub fn absorb(&mut self, other: &Diagnostics) {
        self.omitted_warnings = self.omitted_warnings.saturating_add(other.omitted_warnings);
        for d in &other.items {
            if self.budget_exhausted && d.severity == Severity::Error {
                return;
            }
            if d.code == BUDGET_EXHAUSTED_CODE {
                continue; // re-derive the terminal from this collector's own budget
            }
            self.push(d.clone());
        }
        if other.budget_exhausted && !self.budget_exhausted {
            // The merged stage truncated its own diagnostics → the compilation is incomplete.
            let span = other
                .items
                .iter()
                .find(|d| d.code == BUDGET_EXHAUSTED_CODE)
                .map_or_else(|| Span::new(0, 0), |d| d.span);
            self.push_terminal(span);
        }
    }

    /// Whether the budget was exhausted (the compilation is **incomplete**).
    #[must_use]
    pub fn budget_exhausted(&self) -> bool {
        self.budget_exhausted
    }

    /// Number of ordinary diagnostics recorded against the aggregate budget (excludes the terminal).
    #[must_use]
    pub fn count(&self) -> usize {
        self.error_count + self.warning_count
    }

    /// Number of error diagnostics recorded against the budget (excludes the terminal marker).
    #[must_use]
    pub fn error_count(&self) -> usize {
        self.error_count
    }

    /// Number of warning diagnostics recorded against the budget.
    #[must_use]
    pub fn warning_count(&self) -> usize {
        self.warning_count
    }

    /// Number of warnings not kept for lack of room (reported as a count, never as an incomplete compilation).
    #[must_use]
    pub fn omitted_warnings(&self) -> usize {
        self.omitted_warnings
    }

    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    #[must_use]
    pub fn has_warnings(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Warning)
    }

    #[must_use]
    pub fn items(&self) -> &[Diagnostic] {
        &self.items
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// List of `category:code` in emission order (for conformance).
    #[must_use]
    pub fn semantic_ids(&self) -> Vec<String> {
        self.items.iter().map(Diagnostic::semantic_id).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn render_in_locates_the_file_of_the_span() {
        let mut set = SourceSet::new();
        let (_, a) = set.add(SourceFile::new("a.pr", "fn f() {}\n")).unwrap();
        let (_, b) = set
            .add(SourceFile::new("lib/b.pr", "x\n  bad here\n"))
            .unwrap();
        let d = Diagnostic::error(
            Category::Module,
            "M0001",
            "module not found",
            Span::new(b + 4, b + 7),
        );
        let r = d.render_in(&set);
        assert!(
            r.starts_with("error[M0001] (module): module not found"),
            "{r}"
        );
        assert!(r.contains("--> lib/b.pr:2:3"), "{r}");
        assert!(r.contains("|   ^^^"), "{r}");
        // A single file at base 0 renders exactly as `render`.
        let single = Diagnostic::error(Category::Syntax, "S0001", "m", Span::new(a + 3, a + 4));
        assert_eq!(
            single.render_in(&set),
            single.render(set.file(pura_span::FileId(0)).unwrap())
        );
        assert_eq!(d.semantic_id(), "module:M0001");
    }

    #[test]
    fn semantic_id_and_errors() {
        let mut ds = Diagnostics::new();
        assert!(ds.is_empty());
        ds.push(Diagnostic::error(
            Category::Syntax,
            "E0100",
            "x",
            Span::new(0, 1),
        ));
        assert!(ds.has_errors());
        assert_eq!(ds.semantic_ids(), vec!["syntax:E0100".to_string()]);
    }

    #[test]
    fn render_points_to_location() {
        let sf = SourceFile::new("t.pr", "let = 1\n");
        let d = Diagnostic::error(
            Category::Syntax,
            "E0101",
            "identifier expected",
            Span::new(4, 5),
        );
        let out = d.render(&sf);
        assert!(out.contains("t.pr:1:5"));
        assert!(out.contains("syntax"));
    }

    #[test]
    fn warning_does_not_trigger_has_errors() {
        let mut ds = Diagnostics::new();
        ds.push(Diagnostic::warning(
            Category::Semantic,
            "E0019",
            "unreachable code",
            Span::new(0, 1),
        ));
        assert!(!ds.has_errors(), "a warning must not set has_errors");
        assert!(ds.has_warnings());
        assert_eq!(ds.semantic_ids(), vec!["semantic:E0019".to_string()]);
    }

    fn err(i: u32) -> Diagnostic {
        Diagnostic::error(Category::Semantic, "E0001", "e", Span::new(i, i + 1))
    }

    #[test]
    fn aggregate_budget_bounds_accumulation_and_emits_terminal_once() {
        let mut ds = Diagnostics::with_budget(3);
        for i in 0..100 {
            ds.push(err(i)); // 100 errors pushed, far beyond the budget of 3
        }
        assert!(ds.budget_exhausted(), "budget must be marked exhausted");
        // The terminal occupies one of the 3 budget slots: 2 ordinary + 1 terminal = 3 total.
        assert_eq!(
            ds.count(),
            2,
            "ordinary diagnostics are capped at budget - 1"
        );
        assert_eq!(
            ds.len(),
            3,
            "total stored never exceeds the budget (incl. terminal)"
        );
        let terminal: Vec<_> = ds
            .items()
            .iter()
            .filter(|d| d.code == BUDGET_EXHAUSTED_CODE)
            .collect();
        assert_eq!(terminal.len(), 1, "exactly one terminal diagnostic");
        assert!(ds.has_errors());
    }

    #[test]
    fn warnings_are_presentation_and_never_make_a_compilation_incomplete() {
        // Kept warnings occupy at most half of the budget; the rest are counted as omitted. They never set
        // has_errors or budget_exhausted, and they never take the room errors need.
        let mut ds = Diagnostics::with_budget(6);
        for i in 0..3 {
            ds.push(warn(i));
        }
        assert_eq!(ds.warning_count(), 3);
        assert_eq!(ds.omitted_warnings(), 0);
        ds.push(warn(3)); // a fourth warning exceeds the half-budget share
        assert_eq!(ds.warning_count(), 3);
        assert_eq!(ds.omitted_warnings(), 1);
        assert!(!ds.budget_exhausted());
        assert!(!ds.has_errors(), "warnings are nonfatal");
        // The other half stays available to errors: two errors are kept, the next becomes the terminal.
        ds.push(err(0));
        ds.push(err(1));
        assert_eq!(ds.error_count(), 2);
        assert!(!ds.budget_exhausted());
        ds.push(err(2));
        assert!(ds.budget_exhausted());
        assert_eq!(
            ds.len(),
            6,
            "total never exceeds the budget, terminal included"
        );
        // After exhaustion, warnings are still counted (presentation) and errors are dropped.
        ds.push(warn(9));
        ds.push(err(9));
        assert_eq!(ds.len(), 6);
        assert_eq!(ds.omitted_warnings(), 2);
    }

    #[test]
    fn errors_are_never_displaced_by_earlier_warnings() {
        // However many warnings come first, the first error is kept and shown (not replaced by the terminal).
        let mut ds = Diagnostics::new();
        for i in 0..10_000 {
            ds.push(warn(i));
        }
        assert_eq!(ds.warning_count(), DEFAULT_DIAGNOSTIC_BUDGET / 2);
        assert_eq!(
            ds.omitted_warnings(),
            10_000 - DEFAULT_DIAGNOSTIC_BUDGET / 2
        );
        ds.push(err(0));
        assert_eq!(ds.error_count(), 1);
        assert!(!ds.budget_exhausted());
        assert_eq!(ds.items().last().map(|d| d.code), Some("E0001"));
    }

    #[test]
    fn small_budgets_keep_their_meaning() {
        // Zero: nothing is stored; a warning is omitted, an error makes the compilation incomplete.
        let mut ds = Diagnostics::with_budget(0);
        ds.push(warn(0));
        assert!(!ds.budget_exhausted());
        assert_eq!((ds.len(), ds.omitted_warnings()), (0, 1));
        ds.push(err(0));
        assert!(ds.budget_exhausted());
        assert_eq!(ds.len(), 0);
        // One: no warning fits (half of one is zero); the first error becomes the terminal.
        let mut ds = Diagnostics::with_budget(1);
        ds.push(warn(0));
        assert_eq!((ds.len(), ds.omitted_warnings()), (0, 1));
        ds.push(err(0));
        assert!(ds.budget_exhausted());
        assert_eq!(ds.len(), 1);
        // Two: one warning fits; an error then finds the terminal's slot only.
        let mut ds = Diagnostics::with_budget(2);
        ds.push(warn(0));
        ds.push(warn(1));
        assert_eq!((ds.warning_count(), ds.omitted_warnings()), (1, 1));
        ds.push(err(0));
        assert!(ds.budget_exhausted());
        assert_eq!(ds.len(), 2);
    }

    #[test]
    fn absorbing_a_stage_carries_its_omitted_warnings() {
        let mut stage = Diagnostics::with_budget(4);
        for i in 0..5 {
            stage.push(warn(i));
        }
        assert_eq!((stage.warning_count(), stage.omitted_warnings()), (2, 3));
        let mut all = Diagnostics::with_budget(4);
        all.push(warn(10));
        all.absorb(&stage);
        // The aggregate keeps 2 of the 3 warnings (its own half-budget share) and counts the rest.
        assert_eq!(all.warning_count(), 2);
        assert_eq!(all.omitted_warnings(), 3 + 1);
        assert!(!all.budget_exhausted());
    }

    #[test]
    fn under_budget_behaviour_is_unchanged() {
        let mut ds = Diagnostics::new(); // default aggregate budget 100
        for i in 0..10 {
            ds.push(err(i));
        }
        assert!(!ds.budget_exhausted());
        assert_eq!(ds.count(), 10);
        assert_eq!(ds.len(), 10);
    }

    fn warn(i: u32) -> Diagnostic {
        Diagnostic::warning(Category::Semantic, "E0019", "w", Span::new(i, i + 1))
    }

    #[test]
    fn warnings_only_input_is_bounded_and_complete() {
        // Warnings must not accumulate unboundedly even with no errors: storage stays within the budget, and the
        // rest are only counted. Warnings alone never make the compilation incomplete.
        let mut ds = Diagnostics::with_budget(3);
        for i in 0..1000 {
            ds.push(warn(i));
        }
        assert!(!ds.budget_exhausted(), "warnings never exhaust the budget");
        assert_eq!(
            ds.warning_count(),
            1,
            "kept warnings are capped at half the budget"
        );
        assert_eq!(ds.len(), 1);
        assert_eq!(ds.omitted_warnings(), 999);
        assert!(!ds.has_errors());
    }

    #[test]
    fn mixed_errors_and_warnings_share_one_budget() {
        // Errors and warnings draw on ONE aggregate budget; the terminal takes the last slot, so the
        // total never exceeds the budget, and nothing accumulates afterwards.
        let mut ds = Diagnostics::with_budget(4);
        ds.push(warn(0));
        ds.push(err(0));
        ds.push(warn(1)); // 3 ordinary (budget 4 → 3 ordinary + terminal)
        assert_eq!(ds.count(), 3);
        assert!(!ds.budget_exhausted());
        ds.push(err(1)); // the 4th diagnostic crosses the budget → terminal, incomplete
        assert!(ds.budget_exhausted());
        assert_eq!(ds.len(), 4, "3 ordinary + terminal = budget");
        let before = ds.len();
        ds.push(warn(9)); // dropped after exhaustion
        ds.push(err(9)); // dropped after exhaustion
        assert_eq!(ds.len(), before, "nothing accumulates after exhaustion");
    }

    #[test]
    fn absorb_merges_stages_under_one_budget() {
        // Two stage collectors are merged into one compilation-wide collector; the aggregate budget
        // spans both stages (not one budget per stage), and the other stage's own terminal is not copied.
        let mut stage_a = Diagnostics::new();
        for i in 0..3 {
            stage_a.push(warn(i));
        }
        let mut stage_b = Diagnostics::new();
        for i in 0..3 {
            stage_b.push(err(i));
        }
        let mut whole = Diagnostics::with_budget(4);
        whole.absorb(&stage_a);
        whole.absorb(&stage_b);
        // Budget 4 → 3 ordinary + terminal, spanning both stages (3 warnings from A, then B's first
        // error takes the terminal slot).
        assert_eq!(
            whole.count(),
            3,
            "budget spans both stages (ordinary capped at budget - 1)"
        );
        assert!(whole.budget_exhausted());
        assert_eq!(
            whole.len(),
            4,
            "total never exceeds the budget including the terminal"
        );
        assert_eq!(
            whole
                .items()
                .iter()
                .filter(|d| d.code == BUDGET_EXHAUSTED_CODE)
                .count(),
            1,
            "exactly one terminal marker across the whole compilation"
        );
    }

    #[test]
    fn budget_is_compilation_wide_across_stages() {
        // §21: the budget is compilation-wide — one `Diagnostics` holding every stage's diagnostics,
        // not a per-stage counter. Errors from the lexical, syntax, and semantic planes all draw on the
        // same aggregate budget, so their total (not any single stage) triggers the terminal marker.
        // Budget 4 → 3 ordinary (one per stage) fit; the 4th crosses the compilation-wide budget.
        let mut ds = Diagnostics::with_budget(4);
        ds.push(Diagnostic::error(
            Category::Lexical,
            "E0001",
            "lex",
            Span::new(0, 1),
        ));
        ds.push(Diagnostic::error(
            Category::Syntax,
            "E0100",
            "syn",
            Span::new(1, 2),
        ));
        ds.push(Diagnostic::error(
            Category::Semantic,
            "E0010",
            "sem",
            Span::new(2, 3),
        ));
        assert_eq!(ds.error_count(), 3, "all three stages share one budget");
        assert!(
            !ds.budget_exhausted(),
            "3 ordinary fit a budget of 4 (terminal slot reserved)"
        );
        // A fourth error from any stage crosses the compilation-wide budget.
        ds.push(Diagnostic::error(
            Category::Semantic,
            "E0011",
            "sem2",
            Span::new(3, 4),
        ));
        assert!(ds.budget_exhausted(), "aggregate across stages is terminal");
        assert_eq!(ds.error_count(), 3);
        assert_eq!(ds.len(), 4, "3 ordinary + terminal = budget");
    }

    #[test]
    fn exact_boundary_total_never_exceeds_budget_including_terminal() {
        // Exact-boundary (adopted contract: total <= budget INCLUDING the terminal). With budget B,
        // exactly B-1 ordinary diagnostics are accepted with no terminal; the B-th crosses the budget,
        // and the terminal takes the last slot, so the total is exactly B (never B+1).
        let budget = 5;
        let mut ds = Diagnostics::with_budget(budget);
        for i in 0..(budget as u32 - 1) {
            ds.push(err(i));
        }
        assert_eq!(ds.count(), budget - 1, "B-1 ordinary diagnostics accepted");
        assert!(!ds.budget_exhausted(), "no terminal at B-1");
        assert_eq!(ds.len(), budget - 1, "no terminal marker yet");
        assert!(!ds.items().iter().any(|d| d.code == BUDGET_EXHAUSTED_CODE));
        // The B-th diagnostic crosses the boundary; the terminal takes the last slot.
        ds.push(err(budget as u32));
        assert!(ds.budget_exhausted());
        assert_eq!(
            ds.count(),
            budget - 1,
            "the overflowing diagnostic is not counted"
        );
        assert_eq!(
            ds.len(),
            budget,
            "total is exactly the budget, including the terminal"
        );
        assert_eq!(
            ds.items()
                .iter()
                .filter(|d| d.code == BUDGET_EXHAUSTED_CODE)
                .count(),
            1
        );
    }

    #[test]
    fn budget_exhausted_code_is_reserved_and_collision_free() {
        // §21 / E0098 registry check: the terminal marker is in the reserved compiler-internal band
        // E0090–E0099, disjoint from the frontend diagnostic range, so it cannot shadow a real code.
        assert_eq!(BUDGET_EXHAUSTED_CODE, "E0098");
        let n: u32 = BUDGET_EXHAUSTED_CODE
            .strip_prefix('E')
            .and_then(|s| s.parse().ok())
            .expect("code has the Ennnn shape");
        assert!(
            (90..=99).contains(&n),
            "terminal code must live in the reserved internal band E0090-E0099"
        );
    }

    #[test]
    fn zero_budget_stores_nothing_and_marks_incomplete() {
        // Residual edge: a configured budget of zero must remain valid — the total (including the
        // terminal) can never exceed zero, so NOTHING is stored, not even the terminal marker. A dropped
        // diagnostic still makes the compilation incomplete (fail-closed), never a silent success.
        let mut ds = Diagnostics::with_budget(0);
        assert!(ds.is_empty());
        assert!(
            !ds.budget_exhausted(),
            "an empty zero-budget collector is complete (nothing was dropped)"
        );
        ds.push(err(0));
        assert_eq!(
            ds.len(),
            0,
            "a zero budget stores no diagnostic, not even the terminal marker"
        );
        assert_eq!(ds.count(), 0);
        assert!(
            ds.budget_exhausted(),
            "a dropped diagnostic marks the compilation incomplete"
        );
        assert!(
            !ds.items().iter().any(|d| d.code == BUDGET_EXHAUSTED_CODE),
            "no terminal marker fits in a zero budget"
        );
        // Further pushes remain dropped and bounded.
        ds.push(warn(1));
        ds.push(err(2));
        assert_eq!(ds.len(), 0, "nothing accumulates under a zero budget");
    }

    #[test]
    fn zero_budget_absorb_stores_nothing_and_marks_incomplete() {
        // The zero-budget contract also holds across stage aggregation: absorbing a stage's diagnostics
        // into a zero-budget aggregate stores nothing and marks the compilation incomplete.
        let mut stage = Diagnostics::new();
        for i in 0..3 {
            stage.push(err(i));
        }
        let mut whole = Diagnostics::with_budget(0);
        whole.absorb(&stage);
        assert_eq!(whole.len(), 0, "a zero-budget aggregate holds nothing");
        assert!(
            whole.budget_exhausted(),
            "suppressed stage diagnostics make the compilation incomplete"
        );
    }

    #[test]
    fn budget_of_one_holds_only_the_terminal() {
        // Exact boundary at B = 1: no ordinary diagnostic fits (B - 1 = 0); the first push is replaced
        // by the single terminal marker, and the total is exactly 1 (never 2).
        let mut ds = Diagnostics::with_budget(1);
        ds.push(err(0));
        assert!(ds.budget_exhausted());
        assert_eq!(ds.count(), 0, "no ordinary diagnostic fits a budget of 1");
        assert_eq!(ds.len(), 1, "exactly the terminal marker; total == budget");
        assert_eq!(
            ds.items()
                .iter()
                .filter(|d| d.code == BUDGET_EXHAUSTED_CODE)
                .count(),
            1
        );
        assert!(
            ds.has_errors(),
            "the terminal marker (incomplete compilation) is an error"
        );
        // Nothing accumulates after exhaustion.
        ds.push(err(1));
        assert_eq!(ds.len(), 1);
    }
}

#[cfg(test)]
mod presentation_tests {
    use super::{floor_char_boundary, presented, ELISION, PRESENTATION_MAX_BYTES};

    #[test]
    fn the_presentation_budget_has_its_specified_value() {
        assert_eq!(PRESENTATION_MAX_BYTES, 4096);
        assert_eq!(ELISION, "\u{2026}");
    }

    #[test]
    fn text_of_exactly_the_budget_is_borrowed_unchanged_and_one_byte_more_is_elided() {
        for len in [0, 1, 4095, 4096] {
            let t = "a".repeat(len);
            assert!(
                matches!(presented(&t), std::borrow::Cow::Borrowed(b) if b == t),
                "{len}"
            );
        }
        for len in [4097, 4098, 100_000] {
            let t = "a".repeat(len);
            let p = presented(&t);
            assert_eq!(p.len(), 4096, "{len}");
            assert_eq!(p, format!("{}{ELISION}", "a".repeat(4093)), "{len}");
        }
    }

    #[test]
    fn elision_never_splits_a_multibyte_character() {
        // A 2-byte character straddling every possible cut position.
        for pad in 0..4 {
            let t = format!("{}{}", "a".repeat(4092 + pad), "\u{e7}".repeat(10));
            let p = presented(&t);
            assert!(p.len() <= 4096, "{pad}");
            let keep = p.strip_suffix(ELISION).expect("elided");
            assert_eq!(keep, &t[..floor_char_boundary(&t, 4093)], "{pad}");
            assert!(t.starts_with(keep));
        }
        assert_eq!(floor_char_boundary("a\u{e7}", 2), 1);
        assert_eq!(floor_char_boundary("a\u{e7}", 3), 3);
        assert_eq!(floor_char_boundary("ab", 10), 2);
    }
}
