# ADR-0007 — Cross-worker safety: lightweight model (immutable + move + handles)

- **Status:** Accepted (directional) — 2026-11-27. Resolves the remaining decision from ADR-0003. Details in the
  memory-model / concurrency RFCs.
- **Origin:** subsystems decision round, approved by the maintainer.

## Context

The deep RC+isolation research confirmed RC+isolation is viable and surfaced the trade-off: full Pony-style
capabilities (maximum static guarantees, complex) vs a lightweight model.

## Decision

**A lightweight model:** **immutability by default** + **move/consume** for transfer + **opaque handles**. Full
capabilities (Pony-style) remain a **possible evolution**, not the base — to preserve simplicity/gradualism
(ADR-0005). **No global GIL.**

## Conditions (approved — RFC scope)

1. **Zero-copy transfer** for eligible buffers and objects; avoid unnecessary serialization/copies.
2. Guarantees against **use-after-move, aliases, transitive mutability, circular references, and invalid
   handles**.
3. Shared immutable values with a **safe lifetime**.
4. Guarantees that hold at the **gradual-typing and FFI boundaries**.

## Dependencies

**Coupled with ADR-0003 (RC+isolation) and ADR-0004 (concurrency); ties to ADR-0005 (types) and ADR-0006
(boundary errors).** Requires the memory-model + concurrency RFCs.
