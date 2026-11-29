# ADR-0003 — Memory × parallelism: RC + worker isolation (preliminary)

- **Status:** **Proposed / preliminary direction** — 2026-11-27. **Definitive approval is BLOCKED** pending the
  completion of the deep RC+isolation research (an explicit maintainer requirement).
- **Origin:** fundamentals decision round (coupled with ADR-0004), approved as a direction.

## Context

Research: RC pays an atomic counter update per pointer write; under real parallelism → **refcount contention**
(the pain of removing Python's GIL). A structural runtime decision, inseparable from concurrency (ADR-0004).

## Decision (preliminary)

Direction: **reference counting with worker isolation** (no shared mutable objects between threads), **no global
GIL**. Definitive confirmation only after the deep research.

## Conditions (approved — mandatory before finalization)

1. **Complete the deep RC+isolation research** before definitive approval.
2. **Specify** handling of: circular references, **weak references**, closures, callbacks, **ownership transfer
   between workers**, **immutable sharing**, **native objects via FFI**, and **deallocation latency**.
3. **Compare with a tracing GC** considering **desktop, ERP, and game** workloads.
4. **Do not accept structural leaks** as a normal consequence of the model.

## Consequences

- Predictable latency (good for UI), but RC does not collect cycles → requires an explicit strategy
  (cycles/weak refs).
- Worker isolation simplifies concurrent memory but restricts sharing → it defines the communication model
  (ADR-0004: message passing).

## Alternatives under evaluation (not discarded until the research concludes)

Tracing GC + parallelism; optimized RC (deferred/biased/immortal) + parallelism; ownership-style without GC.

## Deep research — result (2026-11-27)

The deep research concluded. **Feasibility confirmed — no fatal impediment.** For finalization, the
memory-model RFC should include: (1) a **cycle collector** + **weak refs** → no structural leaks; (2)
**deferred/lazy RC** to bound **deallocation latency**; (3) a cross-worker mechanism (move/`iso` + immutable/
`val` + opaque handle/`tag`); (4) **FFI/natives pinned to the owning worker**, outside the shared graph.

**Remaining decision:** the strength of the cross-worker mechanism — **RESOLVED by ADR-0007 (2026-11-27): a
lightweight model** (immutable-by-default + move/consume + opaque handles; zero-copy for buffers; no global GIL).

**Maintainer review (2026-11-27):** a **concurrent** cycle collector (Bacon–Rajan) is **not** mandatory — it is
a **strategy to compare** (incremental local collection at safepoints / trial deletion / variants). Progressive
implementation; absolute promises (wait-free, universal zero-copy, total absence of leaks) are **goals to
validate**, not contracts. Details in RFC-0004 (revised) and `docs/architecture/INVARIANTS.md`.

## Dependencies

**Coupled with ADR-0004** (decided together). Affects FFI, the formal memory model, and responsiveness.
**Requires the memory-model RFC before implementation.**
