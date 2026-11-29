# ADR-0014 — Mutability: immutable by default, explicit mutable

- **Status:** Accepted (directional) — 2026-11-27. `Blocking`.

## Decision

**Immutability by default**; **explicit** mutability (e.g. `let`/`var`).

## Conditions (approved — RFC scope)

1. Formally distinguish **binding immutability**, **object immutability**, and **transitive immutability**.
2. Define the behavior of **properties, collections, references, aliases, and function parameters**.
3. **Integrate with the cross-worker model** (ADR-0007).
4. Evaluate copy-avoiding mechanisms: **ownership transfer** and **structural sharing**, where justified.

## Dependencies

Semantics, ADR-0005 (types), ADR-0007 (cross-worker), ADR-0003 (memory/RC). **Requires the type-system +
memory-model RFCs.**
