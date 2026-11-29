# RFC-0003 — Type system, inference, and null safety

- **Identifier:** RFC-0003
- **Status:** Draft · **M0 subset Accepted (granular, 2026-11-27)** — the normative source for M0 is
  `docs/architecture/MILESTONE_0.md`; the rest of the RFC remains Draft.
- **Author(s):** Pura-Lang maintainers (proposal); pending maintainer approval.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0005 (gradual + sound null safety), ADR-0014 (immutable by default), ADR-0002
  (bytecode specialization), ADR-0006 (typed errors), ADR-0007 (cross-worker), ADR-0015 (objects/generics)
- **Prerequisites (RFCs):** RFC-0001 (grammar)

## Maintainer review (2026-11-27) — direction approved, kept Draft

Gradual + local inference + sound null safety approved, **conditional on formalizing the guarantees**.
Guidelines (**C**/**EI**/**OF**):

- **(C)** **`Dynamic` is an explicit type**; the absence of an annotation does **not** make a value dynamic.
  Inferred variables **preserve** their type, unless explicitly `Dynamic`.
- **(C)** Formalize the dynamic↔static boundary, **blame**, diagnostics, conversions, assignments,
  parameters, returns, generics, mutable objects, aliases, and FFI.
- **(C)** Checks **preserve the static guarantees after** the boundary (not only the initial value).
  (Invariant I7.)
- **(C)** **Flow typing** that accounts for mutability, aliases, closures, and invalidation of refinements.
- **(EI)** Generics are **invariant** initially for mutable structures; variance only when formalized (**OF**).
- **(C)** **Nominal** typing predominates.
- **(C)** Distinguish immutable binding / immutable object / transitive immutability. **`let` is NOT a
  guarantee of safe sharing between workers** (I4; consistent with RFC-0004).
- **(C)** Formalize numerics: integer width, overflow, division, NaN, infinity, rounding, conversions.
  **Prohibit silent precision loss in financial operations**; define the semantics of **Decimal**.
- **(C)** Bytecode specialization **preserves exactly** the generic semantics (including errors/overflow) —
  I8.
- **(C)** A comparison with static-typing-by-inference is a **requirement** before finalization. **Do not**
  require an excessively complex type system in the first implementation. **Status: Draft.**

## Summary

Defines **gradual** typing with **local inference** and **sound null safety**, **immutable-by-default**
mutability, the boundaries between dynamic and static code, generics, coercions, and the contract with
bytecode specialization.

## Motivation

ADR-0005/0014 fixed the direction; this RFC formalizes the guarantees and boundaries — the point of greatest
risk of being "neither dynamic nor static" if poorly specified.

## Problem

Reconcile productivity (a dynamic on-ramp) with safety/tooling (static) and **sound null safety**, without
ambiguous implicit coercions, and define what holds at the dynamic↔static boundaries and across FFI.

## Goals

- Gradual typing: dynamic and static coexist with an **explicit, verified** boundary.
- **Local inference** without redundant annotations.
- **Sound null safety**: non-null by default; `T?` explicitly nullable; flow typing.
- **Immutability** (ADR-0014): distinguish binding / object / transitive.
- Justifiable generics; **explicit** coercions; conversions without silent loss (monetary precision,
  ADR-0011).

## Non-goals

- Full Hindley-Milner global inference (deferrable; inference is **local**).
- Type metaprogramming / dependent types.
- Reproducing Rust's type system (we are not an "interpreted Rust").

## Specification (Draft)

```
let n = 10            // inferred: Int (immutable — ADR-0014)
var s = "x"           // inferred: String (mutable)
let m: Int? = nil     // explicitly nullable; use requires a check
fn f(x: Int) -> Int { x * 2 }
dyn anything = get()  // explicit dynamic region (keyword to be defined)
```

- **Gradual boundary:** values crossing dynamic→static pass a **runtime check** (contract); violations
  produce a typed error (ADR-0006), not corruption.
- **Null safety:** access to `T?` requires unwrapping (flow typing / safe operator).
- **Transitive immutability:** specify when `let` freezes the graph vs only the binding.
- **Bytecode specialization:** known types allow specialized opcodes (contract with RFC-0002), with a
  *fallback* to the generic/dynamic path.

## Examples

Valid and invalid (with diagnostics) in the conformance corpus (ADR-0016). Invalid example:
```
let m: Int? = nil
let y = m + 1      // error: 'Int?' may be nil; unwrap it first
```

## Alternatives considered

- **Static-by-inference** (no dynamic): more guarantees, a higher initial barrier — **to be compared
  formally** (ADR-0005, condition 5) before finalization.
- **Pure dynamic:** rejected (weak tooling/refactoring).

## Dependencies

RFC-0001; enables RFC-0005 (objects/generics), RFC-0002 (specialization), RFC-0004 (immutability/
cross-worker), RFC-error-model.

## Architectural impact

Defines the semantic checker and the gradual boundary; the specialization contract affects the VM design
(RFC-0002).

## Security impact

Sound null safety + explicit coercions eliminate whole classes of bugs; the gradual boundary must **fail
safe** (an error, not UB). FFI is an untrusted boundary.

## Performance impact

Boundary checks have a cost; type specialization mitigates it. Measure the overhead of runtime checks.

## Compatibility

Versioned by edition (ADR-0017). Hardening gradual→static must be evolutionary.

## Testing strategy

Conformance (valid/invalid), property-based (null-safety soundness), gradual-boundary and FFI tests, golden
inference tests.

## Acceptance criteria

- Formal rules for inference, the gradual boundary, and null safety published.
- A documented comparison with static-typing-by-inference (ADR-0005, condition 5).
- The specialization contract with RFC-0002 defined.
- Explicit maintainer approval.

## Open questions

1. **Blame**/error semantics at the gradual boundary (gradual guarantee?).
2. **Variance** of generics (covariance/contravariance) and constraints.
3. **Structural vs nominal** typing (or hybrid).
4. The keyword/mechanism for explicit dynamic regions.
5. Transitive immutability: depth and opt-out.
6. Allowed vs prohibited numeric coercions (the exact rule, monetary precision).

## References

ADR-0005/0014/0002/0006/0007/0015; developer-familiarity research; Dart/Kotlin null-safety research.
