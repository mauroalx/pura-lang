# RFC-0011 — Resource lifecycle and deterministic cleanup (cross-cutting)

- **Identifier:** RFC-0011
- **Status:** Draft
- **Date:** 2026-11-27
- **Related:** Invariant **I11**; security; maintainer suggestion (2026-11-27)
- **Prerequisites:** RFC-0004 (memory), RFC-0006 (concurrency); informs RFC-0008/0010 and the Desktop SDK

## Maintainer review (2026-11-27) — direction approved, Draft

**Mechanism and order**
- **(C)** Separate **memory management** from **external-resource management** (a valid reference ≠ an open/
  operational resource). Explicit closure + scope-based deterministic cleanup.
- **(EI)** Prefer **`using`** as the scope mechanism; `defer` as a **complement** for generic cleanup. Final
  syntax in RFC-0001. Do **not** require both in the minimal core.
- **(C)** **LIFO** order; formalize dependent resources, nested scopes, cleanup of concurrent tasks.
  **Register cleanup only after a successful acquisition**; define responsibility under partial acquisition /
  multiple resources.

**Exit paths and panic**
- **(C)** Cleanup on: normal exit, early return, break/continue, errors, `?`, cooperative cancellation,
  **panic with unwinding**, ordered shutdown.
- **(C)** Do **not promise universal cleanup** under any panic/shutdown. Distinguish **panic-unwind × abort ×
  fatal failure × OS kill × power loss × corruption**. **Explicitly document** the cases without a guarantee.
  OS release ≠ successful completion (flush/commit/durability).

**Errors and states**
- **(C)** **Error aggregation:** preserve the primary error; record secondary cleanup errors; do not overwrite
  the cause; propagate a relevant cleanup failure if there is no primary; continue other actions when safe.
  Define **panic during the unwinding of another panic** (no unbounded recursion). Reconcile with
  RFC-error-model.
- **(C)** **States:** Open/Closing/Closed/Failed/Invalid (resources may have more). Post-close/invalidation/
  failure operations defined; **never** access an invalid native handle. **Idempotent close** where possible
  (distinct from repeating commit/rollback/send). **Aliases:** closure observed by all references.

**Ownership, workers, concurrency**
- **(C)** **Ownership and closure responsibility** (owned × borrowed × managed by another). Transfer on escaping
  a scope: do **not** return/transfer with incompatible cleanup still registered. Closures that capture
  resources + use after shutdown. **No free transfer between workers** (affinity/marshalling/opaque handles,
  RFC-0004/0006). **Cleanup in the authorized context** (SQLite/GUI/FFI thread affinity).
- **(C)** **Sync × async** cleanup (do not block the UI); interaction with **structured concurrency** (the
  parent scope coordinates cancellation/completion before releasing in-use resources). Limits on blocking
  cleanup/deadlines/ordered shutdown — do **not** promise to safely close an indefinitely-blocked native
  resource. Cancellation policy **during** cleanup (no inconsistent state).

**RC/finalizers and specific contracts**
- **(C)** Do **not** rely only on RC/finalizers/cycles. Finalizers = a complementary safety net, **with no**
  timing guarantee; **never** for commit/business-completion/durability. **Closing ≠ completing an operation.**
- **(C)** Per-resource contracts: **Files** (close/flush/durability); **Streams** (shutdown/pending data);
  **Sockets** (close/shutdown); **Transactions** (commit/rollback); **Cursors** (release statements/
  connections); **Processes** (wait/detach/terminate); **Workers** (completion/join/cancel); **GUI**
  (destruction in the authorized context); **FFI** (safe handle invalidation).
- **(EI)** Diagnostics for unreleased resources in dev/test/profiling. Incremental: handle lifecycle → explicit
  close → scope-based sync cleanup → error propagation/aggregation → panic → cancellation → async cleanup →
  structured concurrency → diagnostics. **No** full OOP/public-FFI/concurrency for the first contracts.
  **Status: Draft.**

## Summary

Defines **common contracts** for managing native resources to **avoid incompatible decisions** across
filesystem, sockets, SQLite, and the Desktop SDK. **Deterministic cleanup** — not relying exclusively on
RC/cycle collection.

## Motivation

Critical resources (connections, transactions, files, GUI handles) require **predictable** release. RC/cycles
(RFC-0004) are for memory, **not** a sufficient guarantee for resources with external effects (I11).

## Goals (to formalize)

- **(C)** Common contracts for: **files, streams, sockets, connections, statements, cursors, transactions,
  processes, workers, native handles, Desktop SDK resources**.
- **(C)** Mechanisms: **explicit close**, **scope-based cleanup**, early return, **error propagation**,
  cancellation, **panic**, and **application shutdown**.
- **(C)** **Do not rely only on RC/cycles** to release critical resources.
- **(C)** **Closing a resource ≠ successfully completing an operation** — transactions, buffers, and streams
  have their own contracts (e.g. closing without `commit` = rollback).
- **(C)** Native resources are **not** freely transferred between workers (affinity; RFC-0004/0008).

## Non-goals

- Does not replace the memory model (RFC-0004) — complements it for external resources.
- No generic public FFI in the initial scope (safe internal integration first).

## Specification (Draft)

- **(EI)** A scope mechanism (`with`/`defer`/`using`-style — syntax to be decided in RFC-0001) that guarantees
  cleanup on scope exit, including on error/panic.
- **(C)** Deterministic cleanup order; cleanup errors propagated/aggregated.
- **(C)** On **panic**/shutdown: critical resources released; behavior documented.

## Dependencies

Reconcile with **RFC-0004** (lifetime/ownership), **RFC-0006** (cancellation/cleanup in tasks), and
**RFC-0008** (connections/transactions/cursors). Informs RFC-0010 (streams) and the Desktop SDK.

## Impact / security

Avoids **resource leaks**; guarantees release under error/cancellation/panic. The basis for coherent
fs/sockets/db/GUI.

## Testing strategy · Acceptance criteria

Cleanup tests under early return, error, cancellation, and panic; leak detection; unfinished transaction →
rollback. Accepted when the contracts cover the listed resources and are compatible with 0004/0006/0008.
**Explicit approval required.**

## Open questions

1. The scope-mechanism syntax (`with`/`defer`/`using`) — to be decided in RFC-0001.
2. Aggregation of multiple cleanup errors.
3. Guarantees under **panic** (which resources, in what order).

## References

I11 (INVARIANTS); RFC-0004/0006/0008; security; stdlib-coverage research.

## Alpha subset — ratified and adopted (2026-11-29; ADR-0024) — AUTHORITATIVE

> **Authoritative and self-contained.** Normative Alpha contract for deterministic cleanup and native-resource
> ownership. **Ratified/adopted ≠ implemented ≠ conformant.** The whole RFC remains Draft; cleanup/`?` **execution**
> is owned by a later batch (A3).

**`using`/`defer` cleanup — LIFO + aggregation.** Cleanup runs in **LIFO** order at scope exit (normal exit,
`return`, `break`/`continue`, `?` early-return, and controlled panic). Cleanup failures **preserve the primary error**
and **aggregate ordered secondary failures**: write ok + close fails → the close error; write fails + close ok → the
write error; both fail → the write error as primary with the close error aggregated as an ordered secondary.

**Ordinary capture does not transfer native-resource ownership.** An ordinary closure capture of a value backed by a
`using`-owned native resource does **not** transfer ownership and does **not** extend the resource's lifetime beyond
its owning `using` scope. If such a closure **escapes** that scope (returned, stored, or registered beyond it), that
escape is a **compile-time diagnostic** (rejected), never a silent lifetime extension. Moving a native resource to a
longer-lived owner is possible only through an **explicit ownership-transfer construct** (a later-batch surface).

**Infallible function with a fallible cleanup → diagnostic.** When a function's signature cannot propagate an error
(it is infallible) yet it owns a `using`/`defer` whose cleanup is fallible, the program is **rejected at compile time**
unless the author handles the cleanup failure in-function or makes the function fallible. There is **no implicit
durability-panic** and no silent drop; an author-chosen close-as-panic is an explicit per-resource property, never the
implicit fallback.

**Boundaries.** A cleanup-only failure surfaces as a recoverable error by default. Deterministic cleanup is guaranteed
**only** within controlled execution boundaries — **not** after abort, external kill, power loss, or a fatal native
fault. **Close does not imply cancel.** Native-resource lifecycle is **independent of memory reclamation** (RFC-0004).
