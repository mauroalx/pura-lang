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
use pura_vm::native::render_error_for_report;
use pura_vm::{run, Limits, NativeHost, Secondary, VmError};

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
/// values are rendered with a bounded rendering that cannot fail.
fn render_runtime_error(e: &VmError, source_map: &SourceMap, sf: &SourceFile, err: &mut dyn Write) {
    let VmError::Panicked(r) = e else {
        render_located("error", e, source_map, sf, err);
        return;
    };
    render_located("error", &r.primary, source_map, sf, err);
    if let Some(c) = &r.context {
        let _ = writeln!(
            err,
            "note: the error being handled when the cleanup panicked: {}",
            render_error_for_report(c)
        );
    }
    for s in &r.secondaries {
        match s {
            Secondary::CleanupError(c) => {
                let _ = writeln!(
                    err,
                    "note: a cleanup run while unwinding failed: {}",
                    render_error_for_report(c)
                );
            }
            Secondary::Panic(p) => {
                render_located(
                    "note: a cleanup run while unwinding panicked",
                    p,
                    source_map,
                    sf,
                    err,
                );
            }
        }
    }
    if r.omitted > 0 {
        let _ = writeln!(
            err,
            "note: {} further cleanup failure(s) not shown",
            r.omitted
        );
    }
    if let Some(t) = &r.terminated_by {
        render_located("error: unwinding stopped", t, source_map, sf, err);
    }
}

/// Renders one failure as `<prefix>: <failure>`, adding the source location **only** when the source map provides one
/// — never fabricating a location.
fn render_located(
    prefix: &str,
    e: &VmError,
    source_map: &SourceMap,
    sf: &SourceFile,
    err: &mut dyn Write,
) {
    if let Some((func, pc)) = error_location(e) {
        if let Some(span) = source_map.span(FuncIdx(func), pc as usize) {
            let lc = sf.line_col(span.lo);
            let line_text = sf.line_text(span.lo);
            let caret = format!(
                "{}{}",
                " ".repeat(lc.col.saturating_sub(1) as usize),
                "^".repeat(span.len().max(1) as usize)
            );
            let _ = writeln!(
                err,
                "{prefix}: {e}\n  --> {}:{}:{}\n   | {line_text}\n   | {caret}",
                sf.name, lc.line, lc.col
            );
            return;
        }
    }
    // No source location available (e.g. a resource limit, or no mapping) — do not fabricate one.
    let _ = writeln!(err, "{prefix}: {e}");
}
