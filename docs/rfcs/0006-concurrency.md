# RFC-0006 — Concurrency and parallelism

- **Identifier:** RFC-0006
- **Status:** Draft
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0004 (hybrid concurrency), ADR-0003/0007 (memory/cross-worker)
- **Prerequisites (RFCs):** RFC-0004 (memory — **coupled**), RFC-0002 (VM)
- **Invariants:** I6 (isolation), I7 (boundaries), I9 (error propagation)

## Maintainer review (2026-11-27) — direction approved, Draft

Normative contracts (**C**), initial strategies (**EI**), future optimizations (**OF**):

- **(C)** **async/await + explicit workers are complementary.** async/await = suspension/resumption of
  asynchronous operations; workers = CPU-bound parallelism and isolation of blocking work. **Distinguish truly
  asynchronous I/O from blocking I/O on a worker**; do **not** require one native thread per async operation.
- **(EI)** Evaluate mature Rust runtimes/libraries before building our own infrastructure; integrate with the
  GTK/GLib event loop **without exposing** those backends in the public API.
- **(C)** **Bounded channels by default** (configurable capacity + backpressure); unbounded is **explicit**
  and evaluated for memory.
- **(C)** Formalize channels: ordering; MPMC; blocking and async send; full; closing; draining; cancellation;
  timeout; receiver shutdown; send failure; **ownership of move-sent values when a send fails**.
- **(C)** **Structured concurrency:** child tasks do not outlive the parent scope; formalize error
  propagation, cancellation, completion, cleanup, and multi-task failure. **Distinguish** scope-bound tasks
  from **background services** with an application lifecycle (which may outlive a window/callback).
- **(C)** **Cooperative cancellation** (no arbitrary thread kill); define cancellation points, the behavior of
  blocking natives, and cleanup guarantees.
- **(C)** Formalize **continuations**: on which thread/context a task resumes after `await`. **UI updates only
  on the authorized UI context.**
- **(C)** Rules for **closure capture** when closures are sent to workers: move/val/tag, transitive
  immutability, aliases, dynamic/FFI boundaries (RFC-0004).
- **(C)** Evaluate worker/queue limits, fairness, starvation, deadlocks, nested tasks, and **pool saturation**
  (avoid a worker deadlock waiting on a task in the same saturated pool).
- **(C)** **No global GIL**; specific internal locks are acceptable if they do **not** globally serialize the
  execution of independent bytecode.
- **(C)** **Do not claim absolute absence of data races** from isolation alone — validate the runtime, shared
  internal structures, and FFI boundaries (I6, revised).
- **(OF)** A custom **M:N scheduler**, work-stealing — outside the minimal core, with evidence.
- **(EI) Incremental implementation:** isolated workers → bounded channels → lifecycle/errors →
  cancellation/structured concurrency → async I/O → UI integration → optimizations. **Do not require
  concurrency for the first bytecode execution** (record partial status, §28). Final syntax reconciled with
  RFC-0001/0003/0004/error-model. **Status: Draft.**

## Summary

A hybrid model: **an event loop on the UI thread** + **native workers** for CPU-bound work +
**channels/message passing** + **structured concurrency** + **cooperative cancellation** + **backpressure** +
error propagation. **No GIL.** Compatible with the memory model (move/val/tag, RFC-0004).

## Motivation

ADR-0004 fixed the direction; the RFC-0004 revision requires reconciliation here. Long operations must not
block the UI.

## Problem

Real multicore parallelism + async I/O, respecting the GUI's **thread affinity** and memory isolation
(RFC-0004), without the pain of a GIL or the complexity of a custom M:N scheduler for Beta.

## Goals

- **(C)** An event loop integrated with the UI; UI updates **only** via marshalling to the UI thread.
- **(C)** Native workers for CPU-bound work; communication by **messages** (move/val/tag).
- **(C)** Structured concurrency (scopes with a defined lifetime), cooperative cancellation, backpressure,
  error propagation (I9).
- **(C)** Real cross-core parallelism; no global GIL.

## Non-goals

- **(scope)** A custom **M:N scheduler** for Beta (ADR-0004).
- Shared mutable memory between workers (prohibited by RFC-0004).
- Concurrency required for the **first bytecode execution** (minimal core — INVARIANTS).

## Specification (Draft)

- **(EI)** Workers = native threads managed by a simple **pool** initially (not M:N).
- **(C)** Channels: send by **move** (transfers ownership) or **val** (shared immutable); **defined behavior**
  on a closed channel, cancellation, send failure, and receiver shutdown (aligned with RFC-0004).
- **(C)** Structured concurrency: child tasks do not outlive the parent scope; error/cancellation propagates.
- **(C)** UI: a single UI thread; `on click async` (conceptual example) schedules a worker and returns the
  result via marshalling.
- **(OF)** Work-stealing / advanced scheduler — future, with a benchmark.

## Examples (conceptual)

```
button("Query") { on click async {
    let r = await worker { http.get(url) }   // CPU/IO on a worker
    message = r.body                          // marshalling to the UI thread
}}
```

## Alternatives considered

- **Pure async** (function coloring) and **M:N green threads** (complexity/compilation) — ADR-0004; hybrid
  preferred. async-vs-workers at the surface: see Open questions.

## Dependencies

Coupled with RFC-0004 (memory). Enables the Desktop SDK, async `std.db` (RFC-0008), streaming serialization.

## Architectural impact

Defines the scheduler, workers, channels, and the UI marshalling contract. Interacts strongly with the memory
model (ownership/isolation).

## Security impact

Isolation prevents data races by construction (I6); cancellation/shutdown must not leak resources (coordinate
with RFC-0004 OOM/finalization).

## Performance impact

Worker creation, message passing, contention — benchmarks; **no** promised numbers before measuring.

## Compatibility

Internal; versioned by edition (ADR-0017).

## Testing strategy

Concurrency, cancellation, deadlock, backpressure tests, **Loom** (interleavings), channel fuzzing, stress;
data-race detection.

## Acceptance criteria

- A formal model (workers, channels, structured concurrency, cancellation, UI marshalling).
- Reconciliation with RFC-0004 (ownership/isolation) demonstrated.
- Explicit maintainer approval.

## Open questions

1. Surface: explicit **async/await** vs a worker API (or both)?
2. Channels: bounded/unbounded; exact close/cancel semantics (with RFC-0004).
3. Structured concurrency: scope syntax; cooperative cancellation (yield points).
4. Integration of the UI event loop with the worker pool.

## References

Concurrency-model research, thread-affinity research, cross-worker research, ADR-0004/0007.
