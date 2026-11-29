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
use pura_compile::{evaluate_consts, lower_module, SourceMap};
use pura_diagnostics::Diagnostics;
use pura_parser::parse_source;
use pura_sema::analyze;
use pura_span::SourceFile;
use pura_vm::{run, Limits, NativeHost, VmError};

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

/// Compiles and runs `src` (named `name` for diagnostics), writing program output to `out` and
/// diagnostics to `err`. Returns the process exit code. This is the full pipeline + VM; the caller
/// provides the streams so it is deterministically testable.
pub fn run_source(name: &str, src: &str, out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    let sf = SourceFile::new(name, src);

    // Lexer + Parser.
    let (_, parsed) = parse_source(name, src);
    if parsed.diagnostics.has_errors() {
        render_compile_diagnostics(&parsed.diagnostics, &sf, err);
        return exit::COMPILE_ERROR;
    }

    // Semantic analysis.
    let analysis = analyze(&parsed.program);
    let Some(model) = analysis.model else {
        render_compile_diagnostics(&analysis.diagnostics, &sf, err);
        return exit::COMPILE_ERROR;
    };

    // Constant evaluation.
    let consts = evaluate_consts(&parsed.program, &model);
    if consts.diagnostics.has_errors() {
        render_compile_diagnostics(&consts.diagnostics, &sf, err);
        return exit::COMPILE_ERROR;
    }

    // Lowering → bytecode (+ source map).
    let low = lower_module(&parsed.program, &model, &consts, name);
    if low.diagnostics.has_errors() {
        render_compile_diagnostics(&low.diagnostics, &sf, err);
        return exit::COMPILE_ERROR;
    }

    // Verification + execution. The host is the single source of native contracts.
    let host = NativeHost::with_print();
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
            // Output finalization (R13): the CLI owns the final flush of program output. A detectable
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
        | E::NotYetImplemented { func, pc, .. } => Some((func, pc)),
        // Frame/aggregate/depth/budget/entry/registry errors are not tied to one instruction span.
        _ => None,
    }
}

/// Renders a runtime error, adding the source location **only** when the source map provides one —
/// never fabricating a location.
fn render_runtime_error(e: &VmError, source_map: &SourceMap, sf: &SourceFile, err: &mut dyn Write) {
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
                "error: {e}\n  --> {}:{}:{}\n   | {line_text}\n   | {caret}",
                sf.name, lc.line, lc.col
            );
            return;
        }
    }
    // No source location available (e.g. a resource limit, or no mapping) — do not fabricate one.
    let _ = writeln!(err, "error: {e}");
}
