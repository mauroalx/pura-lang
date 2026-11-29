# ADR-0019 — "Reuse First" policy (reuse of mature implementations)

- **Status:** Accepted (directional) — 2026-11-27. A project engineering policy.
- **Origin:** the "Reuse First" directive; details in `docs/architecture/REUSE_FIRST.md`.

## Context

Pura-Lang depends on many consolidated subsystems (regex, JSON, TLS, SQLite, dates, compression…).
Reimplementing from scratch wastes engineering effort and increases security risk.

## Decision

**Prioritize reuse** of mature implementations from the Rust ecosystem / native libraries, properly evaluated
and **encapsulated** (a public API independent of the crates). Implement from scratch **only with a technical
justification + an ADR + evidence**. Research is mandatory before implementing (Rust std → crates → native
libraries → comparison → justification).

## Consequences

- Effort concentrated on the **differentiators** (the language, reactivity, desktop distribution).
- Reinforces RFC-0009 (encapsulation) and the supply-chain/dependency-inventory policy.
- Requires a reusable **native-integration infrastructure** (→ RFC-0019).
- No dependency is approved automatically; selection by criteria + Apache-2.0 compatibility (ADR-0012).

## Alternatives rejected

Implement everything in-house (absolute control) — rejected (cost/risk; "personal preference is not enough").
Dependencies without evaluation — rejected (security/license/abandonment).

## Dependencies

Informs **all** module RFCs (0008/0010/0014/0015/… and future). Interacts with ADR-0012 (license), RFC-0009
(architecture), the supply chain. No crate installed during Zero Code.
