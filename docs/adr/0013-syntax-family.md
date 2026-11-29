# ADR-0013 — Syntax: C-like (braces) + declarative blocks

- **Status:** Accepted (directional) — 2026-11-27. `Blocking`. Details in the grammar RFC.

## Decision

**C-like** syntax with **explicit braces `{}`** and support for **declarative blocks** (UI), with **a single
language** (conventional code and the Desktop SDK in the same syntax).

## Conditions (approved — grammar-RFC scope)

1. **Consistency** between conventional code and graphical interfaces.
2. Evaluate: **optional semicolons**, multi-line expressions, **operator precedence**, **trailing commas**,
   **syntactic error recovery**.
3. **Avoid** grammatical ambiguities, excessive syntactic sugar, and the creation of a **second independent
   language** for the Desktop SDK.
4. All syntax must have a **formal grammar** and **conformance examples**.

## Dependencies

Lexer/parser, the whole grammar, the Desktop SDK. **Requires the grammar RFC.**
