# Diagnostics

**Status:** IMPLEMENTED. Crate: `pura-diagnostics`. Spec: `MILESTONE_0.md` §10 (T-H/T-Q).

## Objective

A single structured representation for every compiler message, with a **stable identity** that the
implementation-independent conformance suites compare instead of the (evolvable) message text.

## Model

```
Diagnostic { severity, category, code: &'static str, message: String, span: Span }
```

- **`Category`**: `Lexical` ("lexical"), `Syntax` ("syntax"), `Semantic` ("semantic").
- **`Severity`**: `Error`, `Warning`.
- **`code`**: a stable, per-category identifier (`L0001`, `S0004`, `E0019`, …).
- **`semantic_id()`** → `"<category>:<code>"` (e.g. `semantic:E0018`): the **stable identity**.
- **`span`**: byte-offset location (for rendering / future source mapping).

`Diagnostics` is an ordered collection with `has_errors()`, `has_warnings()`, `semantic_ids()` (all
ids, emission order), and `render(&SourceFile)` for a `file:line:column` message with a caret.

## Stable codes are severity-independent

A code identifies the **kind** of diagnostic; severity is a separate axis. `E0019` (unreachable
code) is emitted as a **warning** yet keeps its identity `semantic:E0019` (decision D2). This lets a
diagnostic's blocking behavior change without changing its stable code.

## Blocking semantics (NORMATIVE)

- `has_errors()` (any `Error`) gates later phases: lex/syntax errors stop sema; semantic errors will
  stop bytecode generation (the `SemanticModel` is produced only when there are no errors).
- **Warnings never gate.** There is no warnings-as-errors policy in M0.

## No unnecessary cascades

The frontend poisons a failed subexpression (`Ty::Error`) so a single root error yields a single
diagnostic rather than a cascade (tested by `primary_error_does_not_cascade`).

## Code ranges (current)

| Category | Range | Phase |
|----------|-------|-------|
| `lexical:` | `L0001`–`L0009` (`L0005` retired: no longer produced, never reused) | lexer |
| `syntax:` | `S0001`–`S0008` | parser |
| `semantic:` | `E0001`–`E0022` | sema |
| `semantic:` | `E0023`–`E0025`, `E0065` | constant evaluation (`pura-compile`; `E0065`: a shift count outside `0..=63`) |
| `semantic:` | `E0026` | lowering guard — a valid program never silently yields an incomplete module, and bytecode representation limits enforced while lowering (call-argument count; a program's total instructions, 4,194,304) (`pura-compile`) |

The authoritative list lives in code: `pura_sema::codes` (documented constants) and the lexer/parser
sources. Conformance fixtures reference `category:code` only.

## Security

Diagnostics must not carry secrets or sensitive data (MILESTONE_0 §14). Redaction of sensitive data
in diagnostics is a future contract (`KL`-tracked), not yet implemented.

## Invariants

- Every diagnostic has a category, a stable code, a message, and a span.
- The conformance identity (`category:code`) is stable across message-text changes.

## Testing

`pura-diagnostics` unit tests (identity, rendering, warning-does-not-trigger-`has_errors`); the
frontend conformance suites assert `category:code` presence.

## References

`MILESTONE_0.md` §10/§14, [compilation-pipeline.md](compilation-pipeline.md),
[lexer-and-parser.md](lexer-and-parser.md), [type-system.md](type-system.md).
