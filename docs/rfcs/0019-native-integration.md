# RFC-0019 — Native integration infrastructure (VM ↔ Rust)

- **Identifier:** RFC-0019
- **Status:** Draft · **M0 subset Accepted (granular, 2026-11-27)** — the normative source for M0 is
  `docs/architecture/MILESTONE_0.md`; the rest of the RFC remains Draft.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0019 (Reuse First); the Reuse-First policy; distinct from the future public FFI.
- **Prerequisites:** RFC-0002 (VM/values), RFC-0003 (types), RFC-0013 (errors); informs RFC-0004/0006/0011
  and all standard-library modules.
- **Invariants:** I5/I11 (lifetime/cleanup), I7 (boundaries), I9 (errors)
- **Critical path:** the **minimal subset is part of the first milestone** (with RFC-0001/0002/0003\*/0004\*).

## Summary

A **reusable internal** infrastructure for integrating native (Rust) functions into the VM — registration,
argument/return conversion, typed errors, and (progressively) handles, cleanup, cancellation, async, and
limits. It is the mechanism the **standard library** uses internally (so each module does not reinvent it),
**distinct from the future public FFI**. In its minimal subset it does not block the first milestone.

## Goals (to formalize — C/EI/OF)

- **(C)** **Native-function registry** (signature, arity, expected types).
- **(C)** **Argument conversion/validation** and **return-value conversion** between the VM representation
  (RFC-0002) and native types; **typed errors** (RFC-0013) at the boundary; no silent conversion (I8).
- **(C)** **Ownership/lifetime** and native **handle management**; **deterministic cleanup** (I11/RFC-0011);
  **context isolation/affinity** (I15) and **cancellation** (TC-1); **panic containment** (no unwinding
  across an incompatible boundary, RFC-0013); **resource limits**.
- **(C)** **Synchronous and asynchronous** operations (async coordinated with RFC-0006).
- **(C)** **Do not expose** the internal infrastructure as a **stable public extension API**; community
  extensions will depend on the (future) public FFI.
- **(C)** The **standard library does not depend** on the public FFI being ready (Reuse First).

## MINIMAL subset (first milestone)

Only: **(1) native-function registration; (2) argument/return conversion for primitive types; (3) a typed
error at the boundary.** **No** handles, async, concurrency, cancellation, or advanced limits — these arrive
**progressively** (Alpha/Beta). Sufficient to connect basic native operations to the VM and execute the
minimal core.

## Non-goals

- **(X)** A generic public FFI; loading third-party native code; a stable extension ABI (post-Beta). Do not
  anticipate handles/async/concurrency in the minimal subset.

## Dependencies · tests · acceptance

RFC-0002/0003/0013; progressive with 0004/0006/0011. Tests: type conversion (including invalid/overflow
cases), typed errors, handle cleanup, cancellation, contained panic, worker isolation; negative cases.
Accepted (minimal) when registration + conversion + error are formalized. **Explicit approval required.**

## Open questions

1. Representation of the registry (native-function table) and its relation to the VM (RFC-0002).
2. The model for (opaque) **handles** and their lifecycle (coordinated with RFC-0011) — Alpha+.
3. The native sync↔async boundary (coordinated with RFC-0006) — Beta.
4. The **resource-limit** policy per native call.

## References

ADR-0019; the Reuse-First policy; RFC-0002/0003/0004/0006/0011/0013; I11/I15/TC-1.
