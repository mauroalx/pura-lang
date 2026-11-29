# RFC-0001 — Grammar and base syntax of Pura-Lang

- **Identifier:** RFC-0001
- **Status:** Draft · **M0 subset Accepted (granular, 2026-11-27)** — the normative source for M0 is
  `docs/architecture/MILESTONE_0.md`; the rest of the RFC remains Draft.
- **Author(s):** Pura-Lang maintainers (proposal); pending maintainer approval.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0013 (C-like syntax), ADR-0014 (mutability), ADR-0005 (gradual types),
  ADR-0006 (errors), ADR-0015 (objects), ADR-0002 (bytecode)
- **Prerequisites (RFCs):** — (foundational)

## Maintainer review (2026-11-27) — direction approved, kept Draft

The direction is approved, **conditional on the normative grammar**. Incorporated guidelines (categories:
**C** = contract, **EI** = initial strategy, **OF** = future optimization):

- **(EI)** Formalism: **EBNF** for documentation; **recursive descent + Pratt parser** as the
  implementation strategy — to be compared with PEG (diagnostics / recovery / maintenance / performance).
- **(C)** `;` is **optional**, with **deterministic** termination/continuation rules; it must **not**
  reproduce the ambiguities of JavaScript's ASI.
- **(C)** `let` (immutable binding), `var` (mutable), `const` (compile-time constant).
- **(C/EI)** String interpolation `${expression}` (conditional on grammatical validation).
- **(C)** UTF-8, Unicode identifiers, reserved words, numeric literals, escapes, comments,
  **doc-comments**, precedence and associativity.
- **(C)** Declarative UI blocks use the **same language**, preferably as **sugar with a formal lowering**
  onto the core; **no GTK dependency in the frontend**.
- **(OF)** Lossless CST (formatter/LSP) — not required in the first stage.
- **(C)** Syntactic depth limits, error recovery, and protection against excessive resource consumption.
- **(C)** Editions: prepare the architecture; **without requiring multiple editions for Beta**.
- **Status: Draft** until the grammar and the conformance cases are formalized.

## Summary

Defines Pura-Lang's base syntax and formal-grammar strategy: a C-like family with braces, **a single
language** for conventional code and declarative UI blocks, immutable by default, with null safety and
error handling via result + `?`.

## Motivation

The whole toolchain (lexer, parser, formatter, LSP, disassembler) depends on a formal, unambiguous, and
stable grammar. ADR-0013 fixed the direction; this RFC formalizes it.

## Problem

We need a grammar that is: (a) familiar (reduces friction); (b) consistent between logic and UI;
(c) unambiguous; (d) capable of high-quality error recovery; (e) compatible with gradual typing and a
register-based bytecode.

## Goals

- A formal grammar (EBNF/PEG — see Open questions) with conformance examples.
- A single syntax for code and the Desktop SDK (no second language).
- Clear rules for: declarations (immutable/mutable), functions, types, modules, errors, declarative
  blocks, comments/doc-comments.

## Non-goals

- Defining the complete semantics of types/memory/concurrency (left to their own RFCs).
- Metaprogramming/macros (deferrable/experimental).
- Excessive syntactic sugar (ADR-0013) or multiple ways to express the same operation.

## Specification

> **Proposal (Draft).** Examples are **conceptual**, not implementation.

**Declarations (ADR-0014 — immutable by default):**
```
let title = "Pura"           // immutable binding
var counter = 0              // mutable binding
const MAX: Int = 100         // compile-time constant (to be decided vs let)
```

**Functions and errors (ADR-0006 — result + `?`):**
```
fn load(path: String) -> Result<Text, IoError> {
    let data = fs.read(path)?      // propagates a recoverable error
    return Ok(data)
}
```

**Types / null safety (ADR-0005 — sound):**
```
let name: String = "ok"      // non-null by default
let middle: String? = nil    // explicitly nullable
```

**Objects (ADR-0015 — hybrid, composition over inheritance):**
```
interface Drawable { fn draw() }
class Button : Drawable { fn draw() { ... } }   // limited single inheritance
```

**Declarative UI blocks (same language):**
```
window {
    title: "Pura Desktop"
    state message = "Hello"
    column {
        text(message)
        button("Ok") { on click { message = "clicked" } }
    }
}
```

**Items to formalize in the grammar:** tokens/lexemes; operator precedence and associativity; optional
`;` plus the statement termination/insertion rule; multi-line expressions; trailing commas; literals
(numbers, strings, interpolation); comments and **doc-comments** (feeding the documentation generator);
declarative blocks as sugar over expressions.

## Examples

Valid and **invalid** examples (with the expected diagnostic) will be part of the conformance suite
(ADR-0016). Invalid example:
```
let x =            // error: expression expected after '='  (recovery: synchronize at end of line)
```

## Alternatives considered

- Significant indentation (rejected in ADR-0013: whitespace-sensitive).
- Pascal/VB `begin/end` (rejected: verbose, less familiar).
- A separate DSL for UI (rejected per ADR-0013: avoid a second language).

## Dependencies

Foundational. Enables the VM RFC (0002), the type-system RFC, the object-model RFC, and the toolchain.

## Architectural impact

Defines the lexer↔parser↔AST boundary; the declarative blocks require an AST that unifies UI and logic
without an isolated grammatical branch.

## Security impact

An unambiguous grammar plus robust error recovery reduce the attack surface of malicious parsing
(parser fuzzing in ADR-0016).

## Performance impact

The choice of PEG vs LL(k)/LALR affects parse speed and error quality — to be measured. The optional `;`
must not require expensive backtracking.

## Compatibility

First version of the grammar; versioned by **edition** (ADR-0017). Post-1.0 syntactic changes follow the
edition policy.

## Testing strategy

Golden AST tests; a conformance corpus (valid/invalid) bound to this RFC; lexer/parser **fuzzing**;
error-recovery tests; property-based round-trip parse→print→parse.

## Acceptance criteria

- A complete, unambiguous formal grammar published.
- A conformance corpus (valid + invalid with diagnostics) defined.
- Reference examples covering all constructs.
- Explicit maintainer approval.

## Open questions

1. Formalism: **PEG** vs **LL(k)/LALR**? (affects tooling and error messages)
2. Optional `;`: the exact termination rule (ASI-like? newline-sensitive?).
3. `const` vs `let` (is a distinct compile-time constant needed?).
4. String interpolation syntax.
5. Reserved keywords (`let/var/fn/class/interface/...`) — the canonical list.
6. Declarative blocks: pure sugar or a first-class construct?

## References

ADR-0013/0014/0005/0006/0015; developer-familiarity and language-precedent research; the conceptual
example from the project foundation document.
