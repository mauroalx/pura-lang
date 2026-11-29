# ADR-0004 — Concurrency: hybrid (UI event loop + workers + channels)

- **Status:** Accepted (directional) — 2026-11-27. **Coupled with ADR-0003**; details in the concurrency RFC.
  async-vs-M:N is resolved in the RFC after ADR-0003.
- **Origin:** fundamentals decision round, approved by the maintainer.

## Context

Research: a UI thread-affine toolkit (gtk-rs `!Send/!Sync`); async = function coloring; M:N complicates
compilation (a Rust lesson). Real parallelism is required without blocking the UI.

## Decision

**A hybrid model:** an event loop integrated with the graphics thread + **asynchronous I/O** + **native
workers** for CPU-bound work, with communication via **channels / message passing** and safe worker→UI
marshalling.

## Conditions (approved — mandatory)

1. Prioritize **channels, message passing, structured concurrency, cooperative cancellation, backpressure, and
   error propagation**.
2. Guarantee **real cross-core parallelism**; **do not block the UI**.
3. **Do not require a custom M:N scheduler for Beta**.
4. **Define jointly with the memory model** (ADR-0003).

## Consequences

- A preference for **message passing** over shared mutable memory (fits RC+isolation, ADR-0003).
- Structured concurrency needs dedicated research.

## Alternatives rejected (as the Beta target architecture)

Pure async/await (pervasive coloring); a custom M:N green-thread scheduler (compilation/scheduler complexity, not
required for Beta).

## Dependencies

**Coupled with ADR-0003.** Affects the Desktop SDK, async `std.db`. **Requires the concurrency RFC before
implementation.**
