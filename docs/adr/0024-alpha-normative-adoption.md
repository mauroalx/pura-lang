# ADR-0024 — Alpha normative adoption

- **Status:** Accepted — 2026-11-29. Maintainer ratification of the Alpha architecture direction. This ADR records
  **architectural adoption only**; it authorizes **no implementation**, dependency, release, or feature work.
- **Scope:** records the normative **adoption** of the Alpha architecture into the existing normative owners
  (RFCs, grammar, invariants, roadmap, feature matrix) and establishes the **decision precedence** and the
  **maturity taxonomy** used across the Alpha specifications. It is a decision record, not a specification: it
  **references** the owning contracts and does **not** duplicate them.
- **Numbering note:** the public ADR sequence intentionally skips 0022 (a reserved gap); this ADR is 0024, the next
  available number after ADR-0023.
- **Language:** English (canonical engineering language).

## Context

Milestone 0 (M0) established the implemented core (lexer, parser, register-based bytecode VM, constant evaluation,
verifier, resource limits) under a restricted scope. M0 is **Accepted / frozen / HISTORICAL** and is not changed by
this ADR. The Alpha architecture extends the language toward composite types, generics, a defined memory model,
error handling, and resource lifecycle — specified ahead of implementation.

## Decision

### 1. Decision precedence (effective Alpha architecture)

Later ratified resolutions supersede conflicting earlier proposals **only within their explicitly defined scope**;
historical documents remain historically accurate. Precedence, highest last:

1. Previously ratified invariants (`docs/architecture/INVARIANTS.md`) and architectural direction.
2. Ratified Alpha architectural decisions (this adoption).
3. The Alpha normative contracts recorded in the owning RFCs' "Alpha subset" sections.

**Historical M0 acceptance is preserved and is NOT rewritten** to match the Alpha architecture.

### 2. Maturity taxonomy (orthogonal dimensions)

Status is tracked on **independent dimensions**, not as one mutually exclusive label — a feature may hold a value on
each at once (e.g. a feature can be *Ratified* **and** *Implemented* **and** *Partially conformant* **and** subject to
a *Known limitation* simultaneously):

- **Specification status:** Proposed · Ratified · Adopted · Superseded.
- **Implementation status:** Not started · Partial · Implemented.
- **Conformance status:** Not evaluated · Partially conformant · Conformant.
- **Stability / maturity:** per existing project conventions (e.g. EXPERIMENTAL · PREVIEW · STABLE).
- **Planning disposition:** Required · Deferred · Out of scope.
- **Annotations (may coexist with any of the above):** Historical applicability · Known limitation.

A **ratified/adopted** specification is **not** evidence of implementation or conformance. **Nothing in the Alpha
architecture is implemented or conformant yet; A1 implementation has not begun.** The historical M0 C13 disposition
(a known limitation of the implemented M0 bytecode contract) is an example of coexisting dimensions and is preserved
unchanged.

### 3. Normative ownership (one authoritative owner per contract)

| Area | Owner |
|------|-------|
| Grammar (records, enums, generics, `match`) | **RFC-0001** (§ *Alpha subset*) |
| Type system, generics, equality & hashing | **RFC-0003** (§ *Alpha subset*) |
| Memory model, reference counting, weak references, cycles | **RFC-0004** (§ *Alpha subset*) |
| Bytecode, verifier, call-boundary validation, native handles | **RFC-0002** (§ *Alpha subset*) + **ADR-0023** (historical) |
| Resource lifecycle, `using`/`defer`, native resources | **RFC-0011** (§ *Alpha subset*) |
| Errors, `Result`/`Option`, `?` | **RFC-0013** (§ *Alpha subset*) |
| Alpha baseline index | `docs/architecture/ALPHA_NORMATIVE_BASELINE.md` |

The complete applicable Alpha contract is present in these authoritative public documents; this ADR does not point to
any external or inaccessible source. Historical proposals that the Alpha contract supersedes are preserved in place
and explicitly marked, so an implementation never faces two contradictory applicable contracts.

### 4. Implementation sequence (adopted; none authorized to start)

Alpha batches **A1..A8** are specified but **not** authorized. A1 is **composite types & the generic machinery only**
(records, enums + pattern matching, generics including **direct generic function declarations, calls, and execution**),
with the mandatory safety foundations (identity, memory/weak-ref + cascade-safe drop, diagnostic/robustness limits,
verifier scaffolding) landing in sub-checkpoint A1.0. First-class function **values**, indirect calls, and closures
are **A2**; errors/`?`/`using` cleanup execution is **A3**; user-facing `List`/`Map`/`Set` implementation is **A5**.

## Consequences

- The owning RFCs carry an "Alpha subset — ratified and adopted" section but **remain Draft overall** — adopting a
  subset does not make a whole RFC Accepted.
- A1 implementation requires separate explicit authorization after the applicable governance and publication reviews.
- M0 (`docs/architecture/MILESTONE_0.md`), ADR-0023, and the M0 conformance results remain unchanged and authoritative
  for historical behavior.
