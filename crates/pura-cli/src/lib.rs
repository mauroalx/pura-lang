//! Pura-Lang CLI driver (M0.4 Batch 3, step 9) — the **outer coordination layer**.
//!
//! `pura run file.pr` assembles the whole pipeline and executes the result:
//!
//! Source → Lexer → Parser → Semantic analysis → Constant evaluation → Bytecode compilation →
//! Verification → VM execution.
//!
//! The user never runs a separate compile step. The CLI is the layer that holds the **source map**
//! and associates a **runtime** error (the VM reports `func`/`pc`) with a **source span**; the VM and
//! `pura-vm` stay independent of the frontend/compiler — only this crate depends on both. Program
//! output goes to **stdout**; diagnostics go to **stderr**; the exit code is **0** on success and
//! **non-zero** on failure.

use std::io::Write;

use pura_bytecode::{verify, FuncIdx};
use pura_compile::{evaluate_consts_with_budget, lower_module_with_budget, SourceMap};
use pura_diagnostics::{Diagnostics, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_parser::parse_source_with_budget;
use pura_sema::{analyze_with_budget, analyze_with_options, AnalysisOptions};
use pura_span::SourceFile;
use pura_vm::native::{render_error_for_report, ReportBudget};
use pura_vm::{run, Limits, NativeHost, PanicReport, Secondary, VmError};

/// Exit codes (stable within M0). `0` = success; every failure is non-zero.
pub mod exit {
    /// Successful execution.
    pub const SUCCESS: i32 = 0;
    /// A runtime (VM) failure.
    pub const RUNTIME_ERROR: i32 = 1;
    /// A detectable failure finalizing (flushing) program output.
    pub const OUTPUT_ERROR: i32 = 74;
    /// A compile-stage failure (lexical, syntax, semantic, const-eval, lowering, or verification).
    pub const COMPILE_ERROR: i32 = 2;
    /// A usage error (wrong arguments).
    pub const USAGE: i32 = 64;
    /// The input file could not be read (missing, unreadable, or invalid UTF-8).
    pub const INPUT_ERROR: i32 = 66;
}

/// The remaining slots of the single compilation-wide diagnostic budget, given the aggregate collected
/// so far. Threaded into the next stage so no stage can produce more than the whole compilation
/// has left: total diagnostics PRODUCED across all stages is bounded by one budget, not one per stage.
/// Returns `0` once the aggregate budget is exhausted (the compilation is already incomplete).
fn remaining_budget(aggregate: &Diagnostics) -> usize {
    if aggregate.budget_exhausted() {
        0
    } else {
        DEFAULT_DIAGNOSTIC_BUDGET.saturating_sub(aggregate.count())
    }
}

/// Options of [`run_source_with`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RunOptions {
    /// Compile and run against the conformance native catalog (the language natives plus test-only resource natives
    /// and handle types) instead of the language catalog. Used by the conformance suite; `pura run` never sets it.
    pub conformance_catalog: bool,
}

/// Compiles and runs `src` (named `name` for diagnostics), writing program output to `out` and
/// diagnostics to `err`. Returns the process exit code. This is the full pipeline + VM; the caller
/// provides the streams so it is deterministically testable.
pub fn run_source(name: &str, src: &str, out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    run_source_with(name, src, out, err, RunOptions::default())
}

/// [`run_source`] with explicit [`RunOptions`].
pub fn run_source_with(
    name: &str,
    src: &str,
    out: &mut dyn Write,
    err: &mut dyn Write,
    options: RunOptions,
) -> i32 {
    let sf = SourceFile::new(name, src);

    // Compilation-wide diagnostics (A1.0-F08 / BC-06): a SINGLE shared PRODUCTION budget across
    // the whole pipeline. Each stage is run with the budget REMAINING after the previous stages
    // (`remaining_budget`), so no stage can produce more than the whole compilation has left — the total
    // diagnostics produced across all stages is bounded by one budget, not one budget per stage. `diags`
    // is the aggregate that holds the merged, ordered result for rendering and carries the single
    // incompleteness marker. The pipeline is fail-fast: a stage that reports errors stops compilation
    // (later stages assume a valid model).
    let mut diags = Diagnostics::new();

    // Lexer + Parser (the first stage starts with the full budget).
    let (_, parsed) = parse_source_with_budget(name, src, DEFAULT_DIAGNOSTIC_BUDGET);
    diags.absorb(&parsed.diagnostics);
    if parsed.diagnostics.has_errors() {
        render_compile_diagnostics(&diags, &sf, err);
        return exit::COMPILE_ERROR;
    }

    // Semantic analysis (bounded by what the compilation-wide budget has left).
    let analysis = analyze_with_options(
        &parsed.program,
        remaining_budget(&diags),
        AnalysisOptions {
            conformance_catalog: options.conformance_catalog,
        },
    );
    diags.absorb(&analysis.diagnostics);
    let Some(model) = analysis.model else {
        render_compile_diagnostics(&diags, &sf, err);
        return exit::COMPILE_ERROR;
    };

    // Constant evaluation (bounded by the remaining shared budget).
    let consts = evaluate_consts_with_budget(&parsed.program, &model, remaining_budget(&diags));
    diags.absorb(&consts.diagnostics);
    if consts.diagnostics.has_errors() {
        render_compile_diagnostics(&diags, &sf, err);
        return exit::COMPILE_ERROR;
    }

    // Lowering → bytecode (+ source map) (bounded by the remaining shared budget).
    let low = lower_module_with_budget(
        &parsed.program,
        &model,
        &consts,
        name,
        remaining_budget(&diags),
    );
    diags.absorb(&low.diagnostics);
    if low.diagnostics.has_errors() {
        render_compile_diagnostics(&diags, &sf, err);
        return exit::COMPILE_ERROR;
    }

    // Compilation-wide incompleteness gate (A1.0-F08 / BC-06): if the *aggregate* diagnostic
    // budget was exhausted anywhere across the stages, the compilation is INCOMPLETE and must NOT be
    // verified or executed — an exhausted global budget can never yield successful execution or program
    // output. This is enforced on the aggregate collector explicitly, not merely per stage.
    if diags.budget_exhausted() {
        render_compile_diagnostics(&diags, &sf, err);
        return exit::COMPILE_ERROR;
    }

    // The compilation succeeded: whatever it reported are warnings. They go to stderr before verification and
    // execution, so they are visible whatever the run's outcome; they change neither the exit status nor stdout.
    render_compile_diagnostics(&diags, &sf, err);

    // Verification + execution. The host is the single source of native contracts.
    let host = if options.conformance_catalog {
        NativeHost::conformance()
    } else {
        NativeHost::standard()
    };
    let registry = host.registry();
    let verified = match verify(&low.module, &registry) {
        Ok(v) => v,
        Err(e) => {
            let _ = writeln!(err, "error: bytecode verification failed: {e}");
            return exit::COMPILE_ERROR;
        }
    };

    match run(&verified, &host, out, &Limits::default()) {
        Ok(_) => {
            // Output finalization: the CLI owns the final flush of program output. A detectable
            // flush failure is NOT a silent success — it is reported and yields a non-zero exit.
            // (Already-emitted bytes are not rolled back; external effects are not reverted.)
            if let Err(io_err) = out.flush() {
                let _ = writeln!(err, "error: failed to finalize output: {io_err}");
                return exit::OUTPUT_ERROR;
            }
            exit::SUCCESS
        }
        Err(e) => {
            render_runtime_error(&e, &low.source_map, &sf, err);
            exit::RUNTIME_ERROR
        }
    }
}

/// Runs the compile stages (lexer → parser → semantic analysis → constant evaluation → lowering) and
/// returns **one** aggregate [`Diagnostics`]. A SINGLE compilation-wide PRODUCTION budget is shared
/// across the stages (A1.0-F08 / BC-06): each stage runs with the budget remaining after the
/// previous stages, so the total diagnostics produced across the whole compilation is bounded by one
/// budget, not one per stage. No verification or execution is performed. The pipeline is fail-fast: once
/// a stage reports errors (its output is then invalid for later stages) the accumulated diagnostics are
/// returned. This is the diagnostic contract a future `pura check` would use.
#[must_use]
pub fn compile_diagnostics(name: &str, src: &str) -> Diagnostics {
    let mut diags = Diagnostics::new();

    let (_, parsed) = parse_source_with_budget(name, src, DEFAULT_DIAGNOSTIC_BUDGET);
    diags.absorb(&parsed.diagnostics);
    if parsed.diagnostics.has_errors() {
        return diags;
    }

    let analysis = analyze_with_budget(&parsed.program, remaining_budget(&diags));
    diags.absorb(&analysis.diagnostics);
    let Some(model) = analysis.model else {
        return diags;
    };

    let consts = evaluate_consts_with_budget(&parsed.program, &model, remaining_budget(&diags));
    diags.absorb(&consts.diagnostics);
    if consts.diagnostics.has_errors() {
        return diags;
    }

    let low = lower_module_with_budget(
        &parsed.program,
        &model,
        &consts,
        name,
        remaining_budget(&diags),
    );
    diags.absorb(&low.diagnostics);
    diags
}

fn render_compile_diagnostics(diags: &Diagnostics, sf: &SourceFile, err: &mut dyn Write) {
    for d in diags.items() {
        let _ = writeln!(err, "{}", d.render(sf));
    }
}

/// The `(func, pc)` a runtime error is attributed to, when it maps to a specific instruction.
fn error_location(e: &VmError) -> Option<(u32, u32)> {
    use VmError as E;
    match *e {
        E::UninitializedRegister { func, pc, .. }
        | E::TypeError { func, pc, .. }
        | E::IntOverflow { func, pc }
        | E::DivByZero { func, pc }
        | E::RemByZero { func, pc }
        | E::OutputWriteFailed { func, pc }
        | E::NativeNotFound { func, pc, .. }
        | E::NotPrintable { func, pc, .. }
        | E::FormatLimitExceeded { func, pc }
        | E::EqLimitExceeded { func, pc }
        | E::AcquisitionFailed { func, pc }
        | E::ResourceStale { func, pc }
        | E::ResourceTableExhausted { func, pc }
        | E::NotYetImplemented { func, pc, .. } => Some((func, pc)),
        // Frame/aggregate/depth/budget/entry/registry errors are not tied to one instruction span.
        _ => None,
    }
}

/// Renders a runtime error. A controlled panic whose unwinding recorded more than its primary failure also lists, in
/// order: the error that was in flight when the panicking cleanup ran, every failure of a cleanup run while unwinding
/// (bounded; the rest are counted), and the resource-limit or integrity failure that stopped the unwinding. `Error`
/// values share one presentation budget per report ([`ReportBudget`]): each is expanded in full only while the budget
/// allows, and otherwise shown in a bounded fallback form. Each line is written as soon as it is rendered (the report is
/// never assembled in memory), and the rendering stops at the first failed write. Rendering a report never runs program
/// code.
fn render_runtime_error(e: &VmError, source_map: &SourceMap, sf: &SourceFile, err: &mut dyn Write) {
    let mut locs = LocationCache::default();
    let VmError::Panicked(r) = e else {
        let _ = render_located("error", e, source_map, sf, &mut locs, err);
        return;
    };
    let _ = render_report(r, source_map, sf, &mut locs, err);
}

/// The lines of a panic report after the primary, in order; the first failed write ends it.
fn render_report(
    r: &PanicReport,
    source_map: &SourceMap,
    sf: &SourceFile,
    locs: &mut LocationCache,
    err: &mut dyn Write,
) -> std::io::Result<()> {
    let mut budget = ReportBudget::new();
    render_located("error", &r.primary, source_map, sf, locs, err)?;
    if let Some(c) = &r.context {
        writeln!(
            err,
            "note: the error being handled when the cleanup panicked: {}",
            render_error_for_report(c, &mut budget)
        )?;
    }
    for s in &r.secondaries {
        match s {
            Secondary::CleanupError(c) => {
                writeln!(
                    err,
                    "note: a cleanup run while unwinding failed: {}",
                    render_error_for_report(c, &mut budget)
                )?;
            }
            Secondary::Panic(p) => {
                render_located(
                    "note: a cleanup run while unwinding panicked",
                    p,
                    source_map,
                    sf,
                    locs,
                    err,
                )?;
            }
        }
    }
    if r.omitted > 0 {
        writeln!(
            err,
            "note: {} further cleanup failure(s) not shown",
            r.omitted
        )?;
    }
    if let Some(t) = &r.terminated_by {
        render_located("error: unwinding stopped", t, source_map, sf, locs, err)?;
    }
    Ok(())
}

/// What one report has already computed about the source, so repeated entries do not repeat the work. A report has at
/// most `S + 2` located entries, so each map holds at most `S + 2` entries.
///
/// - `seen`: the location (line and column) of each offset rendered. A column counts the characters from the line
///   start, so each distinct offset costs one such count; a repeated offset costs nothing.
/// - `lines`: the bounds of each source line used, by line index. Finding them strips the line's trailing `\n`/`\r`
///   bytes, a run as long as the source allows, so each line is stripped once per report however many entries (at any
///   offsets) it has.
#[derive(Default)]
struct LocationCache {
    seen: std::collections::HashMap<u32, pura_span::LineCol>,
    lines: std::collections::HashMap<usize, (usize, usize)>,
    /// How many line bounds were computed (one per distinct line in a report).
    line_scans: usize,
}

impl LocationCache {
    fn line_col(&mut self, sf: &SourceFile, offset: u32) -> pura_span::LineCol {
        *self
            .seen
            .entry(offset)
            .or_insert_with(|| sf.line_col(offset))
    }

    /// The bounds of the line containing `offset` ([`SourceFile::line_bounds`]), computed once per line.
    fn line_bounds(&mut self, sf: &SourceFile, offset: u32) -> (usize, usize) {
        let scans = &mut self.line_scans;
        *self.lines.entry(sf.line_index(offset)).or_insert_with(|| {
            *scans += 1;
            sf.line_bounds(offset)
        })
    }
}

/// The most source bytes a located entry shows.
const EXCERPT_BYTES: usize = 256;

/// The source excerpt and caret line of a located entry: at most [`EXCERPT_BYTES`] of the line, in a window that starts
/// up to 128 bytes before the location (moved left when the line ends sooner), both ends cut back to character
/// boundaries; `…` marks text cut at either end. The caret line indents to the location within the window and draws
/// the span's bytes up to the window's end (at least one caret; `…` when the span continues). A line that fits shows
/// whole, with the caret line it always had. The line's bounds come from the report's cache (`locs`); only the window
/// is read. The caret count is in bytes and the indentation in characters, so both stay bounded by the window; for text
/// with multi-byte characters the carets may extend past the excerpt's visual width (display-column alignment is not
/// computed).
fn source_excerpt(
    sf: &SourceFile,
    span: pura_span::Span,
    locs: &mut LocationCache,
) -> (String, String) {
    let src = sf.src.as_str();
    let mut lo = (span.lo as usize).min(src.len());
    while !src.is_char_boundary(lo) {
        lo -= 1;
    }
    let (ls, le) = locs.line_bounds(sf, lo as u32);
    let lo = lo.clamp(ls, le);
    let mut start = lo.saturating_sub(EXCERPT_BYTES / 2).max(ls);
    let mut end = (start + EXCERPT_BYTES).min(le);
    start = end.saturating_sub(EXCERPT_BYTES).max(ls);
    while !src.is_char_boundary(start) {
        start += 1;
    }
    while !src.is_char_boundary(end) {
        end -= 1;
    }
    let (lead, trail) = (start > ls, end < le);
    let excerpt = format!(
        "{}{}{}",
        if lead { "…" } else { "" },
        &src[start..end],
        if trail { "…" } else { "" }
    );
    let hi = (span.hi as usize).min(src.len());
    let indent = src[start..lo].chars().count() + usize::from(lead);
    let carets = hi.min(end).saturating_sub(lo).max(1);
    let caret = format!(
        "{}{}{}",
        " ".repeat(indent),
        "^".repeat(carets),
        if hi > end { "…" } else { "" }
    );
    (excerpt, caret)
}

/// Renders one failure as `<prefix>: <failure>`, adding the source location **only** when the source map provides one
/// — never fabricating a location. The location (`file:line:col`) is exact; the source line is shown as a bounded
/// excerpt ([`source_excerpt`]).
fn render_located(
    prefix: &str,
    e: &VmError,
    source_map: &SourceMap,
    sf: &SourceFile,
    locs: &mut LocationCache,
    err: &mut dyn Write,
) -> std::io::Result<()> {
    if let Some((func, pc)) = error_location(e) {
        if let Some(span) = source_map.span(FuncIdx(func), pc as usize) {
            let lc = locs.line_col(sf, span.lo);
            let (excerpt, caret) = source_excerpt(sf, span, locs);
            return writeln!(
                err,
                "{prefix}: {e}\n  --> {}:{}:{}\n   | {excerpt}\n   | {caret}",
                sf.name, lc.line, lc.col
            );
        }
    }
    // No source location available (e.g. a resource limit, or no mapping) — do not fabricate one.
    writeln!(err, "{prefix}: {e}")
}

#[cfg(test)]
mod report_tests {
    use super::*;
    use pura_vm::resources::ErrorObj;
    use std::rc::Rc;

    const MAX_PRINT_WORK: usize = 1 << 20;
    /// One fallback rendering: 256 message bytes, the ellipsis and metadata with two 20-digit numbers.
    const FALLBACK_MAX: usize = 256
        + "… (error too large to render: weight 18446744073709551615, at least 18446744073709551615 bytes)"
            .len();

    fn report(
        secondaries: Vec<Secondary>,
        context: Option<Rc<ErrorObj>>,
        omitted: u64,
    ) -> PanicReport {
        PanicReport {
            primary: VmError::DivByZero { func: 0, pc: 3 },
            context,
            secondaries,
            omitted,
            terminated_by: Some(VmError::StepBudgetExceeded { max: 9 }),
        }
    }

    fn render(r: &PanicReport, w: &mut dyn Write) -> std::io::Result<()> {
        render_report(
            r,
            &SourceMap::default(),
            &SourceFile::new("t.pr", ""),
            &mut LocationCache::default(),
            w,
        )
    }

    #[test]
    fn a_report_at_the_maximum_secondary_count_stays_bounded() {
        // The context and all 4,096 stored secondaries share one error whose charge alone is exactly the aggregate
        // budget: only the context is expanded; every secondary is a bounded fallback, in order, then the omitted count
        // and the failure that stopped the unwinding.
        let big = Rc::new(ErrorObj::new(Rc::from(
            "m".repeat(MAX_PRINT_WORK - 17).as_str(),
        )));
        let secondaries = (0..4096)
            .map(|i| {
                if i % 2 == 0 {
                    Secondary::CleanupError(Rc::clone(&big))
                } else {
                    Secondary::Panic(VmError::IntOverflow { func: 0, pc: i })
                }
            })
            .collect();
        let r = report(secondaries, Some(Rc::clone(&big)), 7);
        let mut out = Vec::new();
        render(&r, &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 1 + 1 + 4096 + 1 + 1);
        assert!(
            lines[0].starts_with("error: ") && lines[0].contains("division by zero"),
            "{}",
            lines[0]
        );
        assert_eq!(
            lines[1].len(),
            "note: the error being handled when the cleanup panicked: ".len() + MAX_PRINT_WORK - 17
        );
        for (i, l) in lines[2..2 + 4096].iter().enumerate() {
            if i % 2 == 0 {
                assert!(
                    l.starts_with("note: a cleanup run while unwinding failed: mmm"),
                    "{i}"
                );
                assert!(
                    l.ends_with("… (error too large to render: weight 1, 1048559 bytes)"),
                    "{i}: {l}"
                );
            } else {
                assert!(
                    l.starts_with("note: a cleanup run while unwinding panicked: "),
                    "{i}"
                );
            }
        }
        assert_eq!(lines[4098], "note: 7 further cleanup failure(s) not shown");
        assert!(lines[4099].starts_with("error: unwinding stopped: "));
        // The documented bound: one budget of expansion, plus a bounded line per entry.
        let per_entry = "note: a cleanup run while unwinding failed: ".len() + FALLBACK_MAX + 1;
        assert!(
            text.len() <= MAX_PRINT_WORK + 4097 * per_entry + 1024,
            "{}",
            text.len()
        );
    }

    #[test]
    fn the_budget_is_spent_in_report_order() {
        // Three errors that each fit alone (600,017 units): only the first in report order — the context — expands.
        let e = |c: char| {
            Rc::new(ErrorObj::new(Rc::from(
                c.to_string().repeat(600_000).as_str(),
            )))
        };
        let r = report(
            vec![
                Secondary::CleanupError(e('b')),
                Secondary::CleanupError(e('c')),
            ],
            Some(e('a')),
            0,
        );
        let mut out = Vec::new();
        render(&r, &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines[1].ends_with(&"a".repeat(600_000)));
        assert!(lines[2].contains("error too large to render: weight 1, 600000 bytes"));
        assert!(lines[3].contains("error too large to render: weight 1, 600000 bytes"));
        assert!(lines[2].contains(&"b".repeat(256)) && lines[3].contains(&"c".repeat(256)));
    }

    use pura_compile::FunctionSpans;
    use pura_span::Span;

    /// The source bytes an excerpt shows (its markers removed).
    fn content(excerpt: &str) -> &str {
        excerpt.trim_start_matches('…').trim_end_matches('…')
    }

    #[test]
    fn a_short_line_is_shown_whole_with_its_original_caret_line() {
        let sf = SourceFile::new("t.pr", "fn main() {\n    print(10 / zero)\n}\n");
        let lo = sf.src.find("10 / zero").unwrap() as u32;
        let span = Span::new(lo, lo + 9);
        let (excerpt, caret) = source_excerpt(&sf, span, &mut LocationCache::default());
        assert_eq!(excerpt, "    print(10 / zero)");
        // The original rendering: col − 1 spaces, then one caret per span byte.
        let col = sf.line_col(lo).col as usize;
        assert_eq!(caret, format!("{}{}", " ".repeat(col - 1), "^".repeat(9)));
    }

    #[test]
    fn a_long_line_is_shown_as_a_bounded_window_around_the_location() {
        let line = "a".repeat(100_000);
        let sf = SourceFile::new("t.pr", format!("x\n{line}\ny\n"));
        let base = 2u32;
        for (at, lead, trail) in [
            (3u32, false, true),
            (50_000, true, true),
            (99_998, true, false),
        ] {
            let lo = base + at;
            let (excerpt, caret) =
                source_excerpt(&sf, Span::new(lo, lo + 1), &mut LocationCache::default());
            assert_eq!(excerpt.starts_with('…'), lead, "at {at}");
            assert_eq!(excerpt.ends_with('…'), trail, "at {at}");
            assert_eq!(content(&excerpt).len(), 256, "at {at}");
            assert!(
                caret.len() <= 256 + 3 + 3 && caret.ends_with('^'),
                "at {at}: {}",
                caret.len()
            );
            // The caret sits under the location: the window starts 128 bytes before it unless the line is shorter.
            let indent = caret.chars().take_while(|c| *c == ' ').count();
            let window_start = if at < 128 {
                0
            } else if at > 100_000 - 128 {
                100_000 - 256
            } else {
                at - 128
            };
            assert_eq!(
                indent,
                (at - window_start) as usize + usize::from(lead),
                "at {at}"
            );
            // The location metadata stays exact.
            let mut locs = LocationCache::default();
            assert_eq!(locs.line_col(&sf, lo).col, at + 1);
        }
    }

    #[test]
    fn excerpts_cut_on_character_boundaries() {
        for (ch, width) in [("é", 2usize), ("€", 3), ("😀", 4)] {
            let line = ch.repeat(60_000);
            let sf = SourceFile::new("t.pr", line.clone());
            for k in [0usize, 1, 63, 64, 1_000, 59_999] {
                let lo = (k * width) as u32;
                let (excerpt, caret) = source_excerpt(
                    &sf,
                    Span::new(lo, lo + width as u32),
                    &mut LocationCache::default(),
                );
                let c = content(&excerpt);
                // Each end is cut back to a boundary, losing at most `width - 1` bytes.
                assert!(
                    c.len() <= 256 && c.len() >= 256 - 2 * (width - 1),
                    "{ch} at {k}: {}",
                    c.len()
                );
                assert!(c.chars().all(|x| x.to_string() == ch), "{ch} at {k}");
                assert!(caret.ends_with('^'));
            }
            // An offset inside a character (a malformed span) is floored, never a panic.
            let (excerpt, _) = source_excerpt(&sf, Span::new(1, 2), &mut LocationCache::default());
            assert!(content(&excerpt).len() <= 256);
        }
    }

    #[test]
    fn a_very_long_span_draws_at_most_the_window() {
        let sf = SourceFile::new("t.pr", "b".repeat(200_000));
        let (excerpt, caret) =
            source_excerpt(&sf, Span::new(10, 190_000), &mut LocationCache::default());
        assert_eq!(content(&excerpt).len(), 256);
        assert_eq!(caret, format!("{}{}…", " ".repeat(10), "^".repeat(246)));
    }

    #[test]
    fn located_entries_sharing_one_long_line_stay_bounded() {
        // 4,096 panic secondaries, the primary and `terminated_by`, all at the end of one 1 MiB line: every entry shows
        // a bounded excerpt, the column is computed once, and the order is kept.
        let line = "z".repeat(1 << 20);
        let sf = SourceFile::new("t.pr", line);
        let lo = (1u32 << 20) - 2;
        let mut map = SourceMap::new("t.pr");
        map.push_function(FunctionSpans::new(vec![Span::new(lo, lo + 1); 8]));
        let secondaries = (0..4096)
            .map(|_| Secondary::Panic(VmError::IntOverflow { func: 0, pc: 2 }))
            .collect();
        let r = PanicReport {
            primary: VmError::DivByZero { func: 0, pc: 1 },
            context: None,
            secondaries,
            omitted: 3,
            terminated_by: Some(VmError::DivByZero { func: 0, pc: 4 }),
        };
        let mut locs = LocationCache::default();
        let mut out = Vec::new();
        render_report(&r, &map, &sf, &mut locs, &mut out).unwrap();
        assert_eq!(locs.seen.len(), 1, "one distinct location, computed once");
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 4 * (1 + 4096 + 1) + 1);
        assert!(lines[0].starts_with("error: ") && lines[0].contains("division by zero"));
        assert_eq!(lines[1], format!("  --> t.pr:1:{}", lo + 1));
        assert!(lines[4].starts_with("note: a cleanup run while unwinding panicked: "));
        assert_eq!(
            lines[4 * 4097],
            "note: 3 further cleanup failure(s) not shown"
        );
        assert!(lines[4 * 4097 + 1].starts_with("error: unwinding stopped: "));
        for l in &lines {
            assert!(l.len() <= 600, "{}", l.len());
        }
        // The documented bound: (S + 2) located entries of at most 2 KiB plus the file name, and the fixed lines.
        assert!(
            text.len() <= (4096 + 2) * (2048 + 4) + 1024,
            "{}",
            text.len()
        );
    }

    #[test]
    fn each_source_line_is_bounded_once_per_report_whatever_its_trailing_carriage_returns() {
        // A line followed by a long run of carriage returns (the lexer reads them as whitespace) and a second short
        // line. 66 located entries at seven distinct offsets on the first line and one on the second: the first line's
        // trailing run is stripped once, not once per entry, and every excerpt is exact.
        let run = 1 << 16;
        let src = format!("print(1 / z){}\nok(2)\n", "\r".repeat(run));
        let second = (12 + run + 1) as u32;
        let sf = SourceFile::new("t.pr", src);
        let mut spans: Vec<Span> = (0..7).map(|k| Span::new(k, k + 1)).collect();
        spans.push(Span::new(second, second + 2));
        let mut map = SourceMap::new("t.pr");
        map.push_function(FunctionSpans::new(spans));
        let secondaries = (0..64)
            .map(|i| Secondary::Panic(VmError::IntOverflow { func: 0, pc: i % 8 }))
            .collect();
        let r = PanicReport {
            primary: VmError::DivByZero { func: 0, pc: 6 },
            context: None,
            secondaries,
            omitted: 0,
            terminated_by: Some(VmError::DivByZero { func: 0, pc: 7 }),
        };
        let mut locs = LocationCache::default();
        let mut out = Vec::new();
        render_report(&r, &map, &sf, &mut locs, &mut out).unwrap();
        assert_eq!(
            locs.line_scans, 2,
            "one bounds computation per distinct line"
        );
        assert_eq!(locs.lines.len(), 2);
        assert_eq!(
            locs.seen.len(),
            8,
            "one column computation per distinct offset"
        );
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 4 * 66);
        assert_eq!(lines[1], "  --> t.pr:1:7");
        assert_eq!(lines[2], "   | print(1 / z)");
        assert_eq!(lines[3], "   |       ^");
        assert_eq!(lines[4 * 65 + 1], "  --> t.pr:2:1");
        assert_eq!(lines[4 * 65 + 2], "   | ok(2)");
        assert_eq!(lines[4 * 65 + 3], "   | ^^");
        // Each entry's excerpt is the one an uncached computation gives.
        for (k, lo) in [(0u32, 0u32), (6, 6), (7, second)] {
            let span = Span::new(lo, lo + if k == 7 { 2 } else { 1 });
            let (ls, le) = sf.line_bounds(lo);
            assert_eq!(
                &sf.src[ls..le],
                if k == 7 { "ok(2)" } else { "print(1 / z)" }
            );
            let fresh = source_excerpt(&sf, span, &mut LocationCache::default());
            assert_eq!(source_excerpt(&sf, span, &mut locs), fresh);
        }
        assert_eq!(
            locs.line_scans, 2,
            "the shared cache still holds both lines"
        );
    }

    #[test]
    fn a_located_report_stops_at_the_first_failed_write_at_every_position() {
        let sf = SourceFile::new("t.pr", "q".repeat(5_000));
        let mut map = SourceMap::new("t.pr");
        map.push_function(FunctionSpans::new(vec![Span::new(4_000, 4_010); 4]));
        let r = PanicReport {
            primary: VmError::DivByZero { func: 0, pc: 1 },
            context: Some(std::rc::Rc::new(ErrorObj::new(std::rc::Rc::from("ctx")))),
            secondaries: vec![Secondary::Panic(VmError::IntOverflow { func: 0, pc: 2 }); 3],
            omitted: 1,
            terminated_by: Some(VmError::DivByZero { func: 0, pc: 3 }),
        };
        let mut full = Vec::new();
        render_report(&r, &map, &sf, &mut LocationCache::default(), &mut full).unwrap();
        for n in 0..full.len() {
            let mut w = FailAfter {
                left: n,
                calls: 0,
                failed_calls: 0,
            };
            assert!(render_report(&r, &map, &sf, &mut LocationCache::default(), &mut w).is_err());
            assert_eq!(w.failed_calls, 1, "at byte {n}");
        }
    }

    /// A writer that accepts `n` bytes, then fails every write; it counts the write calls.
    struct FailAfter {
        left: usize,
        calls: usize,
        failed_calls: usize,
    }
    impl Write for FailAfter {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            self.calls += 1;
            if self.left == 0 {
                self.failed_calls += 1;
                return Err(std::io::Error::other("closed"));
            }
            let n = buf.len().min(self.left);
            self.left -= n;
            Ok(n)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn rendering_stops_at_the_first_failed_write() {
        let small = Rc::new(ErrorObj::new(Rc::from("s")));
        let r = report(vec![Secondary::CleanupError(small); 4096], None, 0);
        let mut w = FailAfter {
            left: 100,
            calls: 0,
            failed_calls: 0,
        };
        assert!(render(&r, &mut w).is_err());
        // A line is written in several pieces; the first failing piece ends the report: exactly one failed call, after
        // the 100 accepted bytes (which hold only the first lines of the 4,098).
        assert_eq!(
            w.failed_calls, 1,
            "no write is attempted after the first failure"
        );
        assert_eq!(w.left, 0);
    }
}
