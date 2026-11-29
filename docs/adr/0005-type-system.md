# ADR-0005 — Types and nullability: gradual + local inference + sound null safety

- **Status:** Accepted (directional) — 2026-11-27. **Compare with static-typing-by-inference before definitive
  RFC approval** (a maintainer condition).
- **Origin:** fundamentals decision round, approved by the maintainer.

## Context

Research: Dart's sound null safety; TS/Kotlin gradual/ergonomic typing; RAD-style productivity. Gradual typing
is to be investigated; nullability explicit.

## Decision

**Gradual typing** with **local inference** and **sound null safety** by default (non-null by default; nullable
explicit).

## Conditions (approved — mandatory)

1. **Inference without redundant annotations.**
2. **Explicitly define** the boundaries between dynamic and statically-typed code, **runtime checks, coercions,
   conversions, generics**, and safety guarantees.
3. Evaluate **bytecode specialization based on known types** (ties to ADR-0002).
4. **Avoid ambiguous implicit coercions.**
5. **Compare with static-typing-by-inference** before definitive RFC approval.

## Consequences

- A smooth ramp (dynamic→typed) + good tooling (autocomplete/goto-def).
- A poorly-defined dynamic/static boundary is a risk → requires a formal specification (condition 2).
- Sound null safety gives a real guarantee (not a false sense of safety).

## Alternatives rejected / under comparison

Pure dynamic typing (weak tooling/refactoring); static-by-inference kept **under comparison** until the RFC
(condition 5).

## Dependencies

Affects the grammar/parser, semantic analysis, the LSP, ADR-0002 (specialization), and error handling.
**Requires the type-system RFC before implementation.**
