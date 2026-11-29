# ADR-0018 — Reactivity: hybrid model (official primitives + sugar), preliminary

- **Status:** **Accepted (directional)** — 2026-11-27. **Confirmed by the maintainer** (alternative C — hybrid
  reactivity). Details in RFC-0012.
- **Origin:** reactivity comparative research.

## Context

Three alternatives were considered: (A) native reactivity in the language; (B) stdlib-only; (C) **hybrid**
(official observability primitives + sugar integrated with the compiler and Desktop SDK, a simple VM, usable
outside the GUI). Research shows signals (SolidJS/Svelte) and per-property observation (SwiftUI) support model C.

## Decision (preliminary)

**Alternative C — hybrid.** Official observability primitives (`state`/`computed`/`effect` — names to be
decided) + compiler/SDK syntactic sugar, keeping the **VM simple** and allowing reactivity **outside the
graphical context**.

## Consequences

- The VM needs no reactivity opcodes (coherent with RFC-0002 / the minimal core).
- **Explicit** reactivity (not auto-reactive) → no mandatory overhead.
- Integrates with GTK via `notify`/GBinding **in the SDK**, without exposing GTK (ADR-0009).
- Subscription lifecycle is the central risk → depends on RFC-0011/RFC-0004.

## Alternatives rejected (preliminarily)

- (A) Native: complicates the VM unnecessarily (against the minimal core).
- (B) stdlib-only: loses integrated declarative sugar (desktop productivity).

## Dependencies

RFC-0012 (reactive), RFC-0001 (`state`/`computed`/`effect` syntax), RFC-0003/0004/0005 (types/memory/objects),
RFC-0006 (UI thread), RFC-0011 (subscriptions/cleanup), the Desktop SDK. **Requires RFC-0012 + maintainer
confirmation.**
