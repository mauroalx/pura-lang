# Pura-Lang principles and identity

> Maintainer directions (2026-11-27, general design observations). These are **guiding
> principles** — they do not replace RFCs, but they guide every one of them. Directional.

## Identity

Pura-Lang is to have its **own identity** and to prioritize, in this order of emphasis:
**desktop development productivity**, **safety**, **predictability**, **performance**,
and **simplicity of distribution**.

## Design non-goals (what we are NOT)

- **Not** reproducing **Rust** in an interpreted language.
- **Not** fully copying **Python, JavaScript, Delphi, or C#**.
- **Not** fully reproducing the OOP model of **Java, C++, or Delphi** (ADR-0015).

## Encapsulate complexity

Complex concepts (memory, concurrency, FFI, distribution) are to be **encapsulated by the
runtime and the official libraries** whenever possible **without compromising safety or
predictability**.

## Scope discipline

- **Do not** implement features merely because other languages have them.
- Every added complexity must have **technical motivation, acceptance criteria, and
  demonstrable benefits**.
- The early design-round decisions are **architectural directions**; the **detailed
  semantics** are formalized in the **RFCs**, accounting for the dependencies among the
  type system, memory, concurrency, objects, and the bytecode VM.
- **Preserve the Zero Code scope** until the blocking specifications are approved.

## Relationship to the decisions

These principles frame ADR-0001..0017 and all future RFCs. Where a proposal conflicts with
these principles, the proposal must be re-justified or rejected.
