# RFC-0004 — Memory model: RC + cycles + worker isolation

- **Identifier:** RFC-0004
- **Status:** Draft · **M0 subset Accepted (granular, 2026-11-27)** — the normative source for M0 is
  `docs/architecture/MILESTONE_0.md`; the rest of the RFC remains Draft.
- **Author(s):** Pura-Lang maintainers (proposal); pending maintainer approval.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0003 (RC + isolation, preliminary), ADR-0007 (lightweight cross-worker), ADR-0014
  (immutability), ADR-0001 (Rust), ADR-0002 (VM), ADR-0006 (errors)
- **Prerequisites (RFCs):** RFC-0002 (VM), RFC-0003 (types); coupled with RFC-concurrency

## Maintainer review (2026-11-27) — direction approved, **substantial revision**, Draft

The direction (RC + worker isolation, **no GIL**) is approved, but with a **substantial revision before
finalization**. Corrections and reclassifications (**C**/**EI**/**OF**):

- **(EI, not a contract)** **Do NOT fix a concurrent Bacon–Rajan collector as mandatory.** Compare
  **incremental local collection at safepoints**, **trial deletion**, and concurrent variants (each worker
  has an **isolated** mutable heap).
- **(EI)** **Progressive implementation:** local RC → weak refs → cycles → latency control → cross-worker. Do
  not require advanced optimizations in the first implementation.
- **(C)** Distinguish **non-atomic local RC** from the lifetime of **shared immutable objects**; evaluate
  **atomic RC restricted** to shared objects (or a formally safe alternative).
- **(OF/goals — not promises)** The absolute guarantees are **withdrawn**: do **not** promise wait-free
  reads, bounded latency, absolute absence of leaks, or universal zero-copy without specification + evidence.
- **(evidence)** Revisit the "~30% RC-vs-tracing throughput" claim: contextualize it by methodology,
  implementation, hardware, and workloads (do not treat it as a fact).
- **(C)** Formalize: transitive immutability, **safe publication**, **happens-before**, exclusive ownership,
  aliases, graph transfer, weak references.
- **(C)** **use-after-move = hybrid:** compile-time where possible + runtime at the dynamic/FFI boundary;
  invalidation covers **aliases, indirect references, closures, weak refs, and graphs**; **zero-copy requires
  proven exclusivity** (otherwise reject or require explicit copy/freeze); define behavior on a **closed
  channel, cancellation, send failure, and receiver-worker shutdown**. **No complete borrow checker for
  Beta** — a limited, safe, simple model.
- **(C)** Define the deallocation budget, memory pressure, queues/backpressure, cycle recovery, worker
  finalization, and behavior under **OOM**.
- **(C)** **FFI:** formalize the lifecycle of wrappers, callbacks, native objects, and references that cross
  the boundary. **`pinned` distinguishes worker affinity from physical address stability.**
- **(C)** **Opaque handles do not allow direct access to another worker's mutable state**; operations respect
  the owning context.
- **Status: Draft** until the safety/lifetime/concurrency invariants are formalized and RFC-concurrency is
  reconciled. Related invariants: I4, I5, I6, I7.

## Summary

Specifies memory management by **reference counting (RC)** with a **cycle collector**, **deferred RC** to
bound deallocation latency, and **worker isolation** with a lightweight cross-worker safety model (immutable
+ move + handles), **without a GIL**.

> Note: the mechanism choices in this summary (concurrent collector, deferred RC) are **tempered by the
> maintainer review above** — the collector variant is **not** fixed, the absolute guarantees are withdrawn,
> and these are **goals to validate**, not committed contracts.

## Motivation

ADR-0003/0007 fixed the direction (research confirmed feasibility). This RFC formalizes the guarantees the
maintainer required (no structural leaks, tractable latency, gradual/FFI boundaries).

## Problem

RC gives predictable latency (good for UI) but: (a) does not collect cycles; (b) recursive freeing of large
graphs can stall; (c) atomic counters contend under real parallelism. These three must be solved without a
GIL.

## Goals

- RC + a **cycle collector** + **weak refs** → no structural leaks.
- **Deferred/lazy RC** → bounded, predictable (de)allocation latency.
- **Worker isolation** (no shared mutable object); lightweight cross-worker: **immutable/val** +
  **move/consume (iso)** + **opaque handle (tag)**; **zero-copy** for buffers; **use-after-move** prohibited.
- **FFI/natives** pinned to the owning worker, outside the shared graph.
- A **formal memory model** + memory ordering.

## Non-goals

- Tracing GC as the primary mechanism (kept as a compared alternative, ADR-0003).
- Full Pony-style capabilities (ADR-0007: future evolution, not the base).
- A global GIL.

## Specification (Draft)

- **Counting:** per object; increments/decrements; **weak refs** do not count.
- **Cycles:** a local collector (trial deletion), without a global scan; designed to guarantee reclamation.
- **Latency:** recursive decrements **deferred/batched**; amortized deallocation.
- **Workers:** each worker has its own heap/scope; communication by **move** (transfers ownership,
  invalidates the source) or **immutable sharing** (val, no copy; lock-free reads — *a goal, not a
  "wait-free" guarantee without evidence*) or an **opaque handle** (tag).
- **Zero-copy:** eligible buffers transferred by move without serialization (ADR-0007).
- **FFI:** native objects (SQLite/GTK) **pinned** to the worker; they do not enter shared RC or the cycle
  collector.

## Examples (conceptual)

```
let buf = createBuffer()       // iso/unique
worker.send(move buf)          // transfers ownership; 'buf' is invalid here
let cfg = freeze(data)         // immutable val
worker.send(cfg)               // shared without a copy
```

## Alternatives considered

- **Tracing GC** (desktop/ERP/games): compared in the research — higher throughput, but pauses and less
  predictability for UI. Kept as an alternative.
- **Optimized RC without isolation:** refcount contention under parallelism.

## Dependencies

RFC-0002 (value representation/VM), RFC-0003 (immutability/move in typing), **RFC-concurrency** (coupled —
scheduler/workers), RFC-std-db (pinned FFI).

## Architectural impact

The runtime core; defines value representation, the VM↔memory↔scheduler interface, and the cross-worker
contract. A structural decision (ADR-0003).

## Security impact

Use-after-move and invalid handles must be **impossible or detected** (compile-time via RFC-0003 and/or
runtime). No data races by construction (isolation). Threat model: memory must not corrupt under adversarial
input/concurrency.

## Performance impact

RC may have lower throughput than tracing (the "~30%" figure is **indicative, to be contextualized** by
methodology/hardware/workload — not a fact). Mitigations (deferred RC, zero-copy) are **goals to validate**.
Measure deallocation latency, contention, and cross-worker transfer before asserting gains.

## Compatibility

Internal to the runtime; changes affect the ABI/bytecode (version them, ADR-0017).

## Testing strategy

Cycle/weak-ref tests, fuzzing, **Miri/sanitizers/Loom**, use-after-move tests, deallocation latency, worker
stress, data-race detection.

## Acceptance criteria

- A formal model (counting, cycles, deferred, memory ordering) published.
- The cross-worker mechanism (move/val/tag, zero-copy, use-after-move) specified.
- A documented comparison with tracing GC.
- Explicit maintainer approval.

## Open questions

1. The exact cycle-collector variant and its cost.
2. The **deferred RC** strategy (ulterior/lazy) and parameters.
3. Use-after-move: **compile-time** (types, RFC-0003) vs runtime vs both.
4. **Structural-sharing** data structures offered by the standard library.
5. The **memory ordering** guaranteed to the developer.
6. Value representation (NaN-boxing/tagged) — interacts with RFC-0002/0003.

## References

Execution/memory research (RC, cycles, deferred, Pony, Go/Unity GC); ADR-0003/0007/0014; Bacon–Rajan
(ECOOP 2001); Ulterior RC (OOPSLA 2003).
