//! Integration tests for the compilation-wide diagnostic budget (A1.0-F08 / BC-06).
//!
//! These exercise the **actual compiler pipeline** (`compile_diagnostics` runs lexer → parser →
//! semantic analysis → constant evaluation → lowering, feeding one budgeted collector), not synthetic
//! inserts into a bare collector. They prove the aggregate budget bounds real diagnostics produced by
//! real stages, that the single terminal marker appears, and that an under-budget program is unaffected.

use pura_cli::{compile_diagnostics, exit, run_source};
use pura_compile::evaluate_consts_with_budget;
use pura_diagnostics::{Diagnostics, BUDGET_EXHAUSTED_CODE, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_parser::parse_source_with_budget;
use pura_sema::analyze_with_budget;

/// Builds a program with `n` functions that each have one unreachable statement after `return` (one
/// `E0019` warning per function — nonfatal diagnostics), plus a `main` that would print if it ran.
fn program_with_unreachable_warnings(n: usize) -> String {
    let mut s = String::new();
    for i in 0..n {
        s.push_str(&format!("fn noise_{i}() {{ return\n  print(0) }}\n"));
    }
    s.push_str("fn main() { print(12345) }\n");
    s
}

/// Builds a `main` whose body references `n` distinct undefined names — each is a real semantic
/// (name-resolution) error produced by the semantic-analysis stage.
fn program_with_undefined_names(n: usize) -> String {
    let mut s = String::from("fn main() {\n");
    for i in 0..n {
        s.push_str(&format!("  print(undefined_name_{i})\n"));
    }
    s.push_str("}\n");
    s
}

#[test]
fn real_pipeline_bounds_diagnostics_at_the_aggregate_budget() {
    // Far more errors than the budget, produced by an actual pipeline stage.
    let src = program_with_undefined_names(DEFAULT_DIAGNOSTIC_BUDGET + 50);
    let diags = compile_diagnostics("budget_test.pr", &src);

    assert!(
        diags.budget_exhausted(),
        "the real pipeline must mark the compilation incomplete once the budget is exhausted"
    );
    assert_eq!(
        diags.count(),
        DEFAULT_DIAGNOSTIC_BUDGET - 1,
        "ordinary diagnostics are capped at budget - 1 (the terminal takes the last slot)"
    );
    assert_eq!(
        diags.len(),
        DEFAULT_DIAGNOSTIC_BUDGET,
        "total stored never exceeds the budget, INCLUDING the one terminal marker"
    );
    let terminals = diags
        .items()
        .iter()
        .filter(|d| d.code == BUDGET_EXHAUSTED_CODE)
        .count();
    assert_eq!(
        terminals, 1,
        "exactly one terminal marker across the whole compilation"
    );
    assert!(diags.has_errors());
}

#[test]
fn real_pipeline_under_budget_is_unaffected() {
    // A handful of real errors, well under the budget: no terminal marker, not incomplete.
    let src = program_with_undefined_names(5);
    let diags = compile_diagnostics("under_budget.pr", &src);

    assert!(
        !diags.budget_exhausted(),
        "under-budget compilation is complete"
    );
    assert!(
        !diags
            .items()
            .iter()
            .any(|d| d.code == BUDGET_EXHAUSTED_CODE),
        "no terminal marker under budget"
    );
    assert_eq!(diags.count(), 5);
    assert!(
        diags.has_errors(),
        "the five undefined names are real errors"
    );
}

#[test]
fn budget_exhaustion_blocks_execution_and_produces_no_output() {
    // A compilation whose aggregate diagnostic budget is exhausted is INCOMPLETE and must not run: budget
    // exhaustion never yields successful execution or program output. Only errors exhaust the budget (warnings are
    // presentation, counted when not shown; see `warning_budget.rs`), so the flood here is one of errors in a
    // program whose `main` would otherwise print. Through the pipeline, those errors already stop compilation before
    // the explicit incompleteness gate of `run_compiled` is reached; that gate is tested directly in the driver's own
    // unit tests (`incompleteness_gate_tests`).
    let mut src = String::from("fn main() {\n  print(1)\n}\n");
    for i in 0..DEFAULT_DIAGNOSTIC_BUDGET + 50 {
        src.push_str(&format!("fn g{i}() {{\n  print(undefined_name_{i})\n}}\n"));
    }
    // Sanity: the compile-stage view confirms the budget is exhausted.
    let diags = compile_diagnostics("error_flood.pr", &src);
    assert!(
        diags.budget_exhausted(),
        "many errors exhaust the aggregate budget"
    );

    let mut out: Vec<u8> = Vec::new();
    let mut err: Vec<u8> = Vec::new();
    let code = run_source("error_flood.pr", &src, &mut out, &mut err);
    assert_eq!(
        code,
        exit::COMPILE_ERROR,
        "an incomplete compilation does not execute"
    );
    assert!(
        out.is_empty(),
        "no program output is produced: {:?}",
        String::from_utf8_lossy(&out)
    );
    assert!(
        String::from_utf8_lossy(&err).contains(BUDGET_EXHAUSTED_CODE),
        "the terminal incomplete-compilation diagnostic is reported"
    );
}

#[test]
fn under_budget_warnings_still_allow_execution_and_output() {
    // Ordinary under-budget warnings keep their semantics: the program still runs and prints.
    let src = program_with_unreachable_warnings(3); // 3 nonfatal warnings, well under budget
    let mut out: Vec<u8> = Vec::new();
    let mut err: Vec<u8> = Vec::new();
    let code = run_source("few_warns.pr", &src, &mut out, &mut err);
    assert_eq!(
        code,
        exit::SUCCESS,
        "under-budget warnings do not block execution"
    );
    assert_eq!(
        String::from_utf8_lossy(&out),
        "12345\n",
        "main runs and prints"
    );
}

#[test]
fn real_pipeline_clean_program_has_no_diagnostics() {
    let diags = compile_diagnostics(
        "ok.pr",
        "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() {}",
    );
    assert_eq!(diags.count(), 0);
    assert!(!diags.has_errors());
    assert!(!diags.budget_exhausted());
}

/// Builds a program that produces diagnostics in TWO different stages:
/// `warns` functions with unreachable code (one `E0019` semantic WARNING each, non-fatal so the pipeline
/// continues) followed by `bad_consts` constants that divide by zero (one `E0024` const-evaluation ERROR
/// each, produced by the later const-evaluation stage). Plus a `main`.
fn program_with_warnings_then_const_errors(warns: usize, bad_consts: usize) -> String {
    let mut s = String::new();
    for i in 0..warns {
        s.push_str(&format!("fn noise_{i}() {{ return\n  print(0) }}\n"));
    }
    for i in 0..bad_consts {
        s.push_str(&format!("const BAD_{i}: Int = 1 / 0\n"));
    }
    s.push_str("fn main() {}\n");
    s
}

/// Mirror of the private `pura_cli::remaining_budget`: the slots the compilation-wide budget has left.
fn remaining(aggregate: &Diagnostics) -> usize {
    if aggregate.budget_exhausted() {
        0
    } else {
        DEFAULT_DIAGNOSTIC_BUDGET.saturating_sub(aggregate.count())
    }
}

#[test]
fn shared_production_budget_bounds_total_across_stages() {
    // The compilation-wide budget governs PRODUCTION across the whole compilation, not one budget
    // per stage. This drives the REAL stage functions exactly as the pipeline composes them (sema warnings
    // then const-evaluation errors), threading the remaining shared budget, and proves that a later stage
    // cannot produce more than the compilation has left.
    const WARNS: usize = 60;
    let src = program_with_warnings_then_const_errors(WARNS, DEFAULT_DIAGNOSTIC_BUDGET + 50);

    // Stage 1: lex + parse (full budget). Clean.
    let (_, parsed) = parse_source_with_budget("shared.pr", &src, DEFAULT_DIAGNOSTIC_BUDGET);
    assert!(!parsed.diagnostics.has_errors(), "the program parses");
    let mut agg = Diagnostics::new();
    agg.absorb(&parsed.diagnostics);

    // Stage 2: semantic analysis, bounded by the remaining shared budget. Produces the warnings, no errors.
    let analysis = analyze_with_budget(&parsed.program, remaining(&agg));
    let sema_produced = analysis.diagnostics.count();
    assert!(
        sema_produced > 0,
        "sema produces the unreachable-code warnings"
    );
    assert!(
        !analysis.diagnostics.has_errors(),
        "warnings are non-fatal; the pipeline continues to later stages"
    );
    agg.absorb(&analysis.diagnostics);
    let model = analysis.model.expect("no sema errors => a model");

    let rem_for_consts = remaining(&agg);

    // Stage 3 WITH sharing: const-eval, bounded by what the compilation has left.
    let consts_shared = evaluate_consts_with_budget(&parsed.program, &model, rem_for_consts);
    // Stage 3 WITHOUT sharing (control): a fresh full per-stage budget.
    let consts_unshared =
        evaluate_consts_with_budget(&parsed.program, &model, DEFAULT_DIAGNOSTIC_BUDGET);

    // The later stage's production is bounded by the remaining shared budget ...
    assert!(
        consts_shared.diagnostics.count() <= rem_for_consts,
        "const-eval cannot produce more than the compilation-wide budget has left"
    );
    // ... strictly less than it would produce with a fresh per-stage budget (sharing did real work).
    assert!(
        consts_shared.diagnostics.count() < consts_unshared.diagnostics.count(),
        "the shared budget reduced later-stage production ({} shared vs {} unshared)",
        consts_shared.diagnostics.count(),
        consts_unshared.diagnostics.count()
    );
    // Without sharing, total PRODUCTION would exceed the compilation-wide budget ...
    assert!(
        sema_produced + consts_unshared.diagnostics.count() > DEFAULT_DIAGNOSTIC_BUDGET,
        "per-stage budgets would let production exceed the compilation-wide budget"
    );
    // ... but with sharing the total produced across all stages is bounded by one budget.
    let total_shared =
        parsed.diagnostics.count() + sema_produced + consts_shared.diagnostics.count();
    assert!(
        total_shared <= DEFAULT_DIAGNOSTIC_BUDGET,
        "total diagnostics produced across all stages ({total_shared}) must be <= the budget"
    );
}

#[test]
fn real_pipeline_cross_stage_flood_is_bounded_and_incomplete() {
    // The full real pipeline (`compile_diagnostics`) on a program whose diagnostics span two stages:
    // the aggregate stays bounded by the compilation-wide budget, carries exactly one terminal marker,
    // and is marked incomplete — with both a warning (sema) and errors (const-eval) present.
    let src = program_with_warnings_then_const_errors(60, DEFAULT_DIAGNOSTIC_BUDGET + 50);
    let diags = compile_diagnostics("cross_stage.pr", &src);

    assert!(diags.budget_exhausted(), "the compilation is incomplete");
    assert!(
        diags.len() <= DEFAULT_DIAGNOSTIC_BUDGET,
        "total stored never exceeds the compilation-wide budget (incl. the terminal)"
    );
    assert!(diags.count() < DEFAULT_DIAGNOSTIC_BUDGET);
    assert_eq!(
        diags
            .items()
            .iter()
            .filter(|d| d.code == BUDGET_EXHAUSTED_CODE)
            .count(),
        1,
        "exactly one terminal marker across the whole compilation"
    );
    assert!(
        diags.has_warnings() && diags.has_errors(),
        "diagnostics genuinely span two stages (sema warnings + const-eval errors)"
    );
}
