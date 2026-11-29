# ADR-0021 — Hand-written lexer (zero deps) for M0.1

- **Status:** Accepted — 2026-11-27. An implementation decision (M0.1), Reuse First (ADR-0019).

## Context

M0.1 needs a lexer that preserves **byte spans**, produces **structured lexical diagnostics**, and introduces no
unnecessary dependencies. Candidates evaluated: **`logos`** (a proc-macro lexer generator, fast) vs a **manual
lexer** (std only).

## Decision

A **hand-written lexer**, zero external deps, in the `pura-lexer` crate.

## Rationale (Reuse First)

- **Full control** over byte offsets and the shape of diagnostics (category/code/span) — a central M0
  requirement.
- **Zero deps/proc-macros** → faster compilation, a smaller supply-chain surface, trivial licensing.
- The M0 lexicon is **small and stable**; a generator brings no proportional gain now.
- Reuse First does **not** require adopting a crate when the cost/benefit is not justified ("popularity is not
  enough"); and this is **not** reimplementing a complex algorithm (a scanner is standard in compilers that
  prioritize diagnostics).

## Consequences

- `pura-lexer` depends only on `pura-span` and `pura-diagnostics`.
- **`logos` remains reserved** as an evolution if a benchmark-proven performance need arises (OF). Switching
  would be internal (the `lex()` API preserved).
- Documented M0.1 limitation: **ASCII identifiers** (Unicode is a future evolution).

## Alternatives rejected

- `logos` now: a dep/proc-macro without proportional gain in M0; less fine control of spans/diagnostics.
