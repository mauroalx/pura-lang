# RFC-0009 — Standard Library architecture

- **Identifier:** RFC-0009
- **Status:** Draft
- **Date:** 2026-11-27
- **Related:** stdlib scope; curated batteries-included philosophy; transparency; serialization
- **Prerequisites:** RFC-0001/0002/0003/0004; informs RFC-0010 (io) and RFC-0011 (resources)
- **Base:** standard-library coverage research (v2)

## Maintainer review (2026-11-27) — direction approved, Draft

Contracts (**C**) / initial strategy (**EI**) / future optimization (**OF**):

- **(C)** **Four levels:** Language Core (semantics/types) · VM/Runtime (physical representation/execution) ·
  Standard Library (operations/services) · Desktop SDK & ecosystem. **A fundamental type ≠ a VM
  representation** (a type can be recognized without a dedicated opcode/inline form).
- **(C)** Candidate fundamental types/constructs (coordinate with RFC-0003): Int, Float, Bool, String,
  **Bytes**, Array, Map, Functions, nullable/nil, **Result**, **Decimal**, Dynamic. Distinguish primitives /
  composites / semantic constructs / official stdlib types. **Not all in the first milestone.**
- **(C)** Operations on strings/collections/numbers live in the **stdlib/official methods** when they do not
  require the VM; bytecode specialization **preserves the semantics** and is justified by a benchmark.
- **(C)** **Hierarchical namespaces** `std.domain[.subdomain]` (e.g. `std.io`, `std.net.tcp`,
  `std.encoding.base64`); avoid depth/duplication/inconsistency. **`std` reserved** (no silent shadowing). A
  logical namespace ≠ physical organization (crates). Naming conventions coordinate with RFC-0001/0007.
- **(C)** Inter-module dependency policy: no cycles; **the Core does not couple to the Desktop SDK**.
- **(EI)** The stdlib may be implemented in **Rust, Pura-Lang, or both**; **no self-hosting for Beta**. The
  official distribution = the milestone's runtime + stdlib; **(OF)** optional components / selective
  distribution without tree-shaking in the minimal core. **Official availability ≠ physical inclusion** in
  every artifact.
- **(C)** **Process global state per category (I12):** CLI = immutable snapshot; env = immutable snapshot /
  explicit config; CWD = explicit context; locale = per context; stdin/out/err = controlled services;
  **shutdown = explicit authority/policy** (distinguish worker end × task cancellation × process end). A
  **snapshot is not a universal solution** for resources with external effects. Define atomicity/ordering/
  interleaving of stdout/stderr under concurrency and the stdin policy across workers. Avoid implicit global
  changes that affect other workers.
- **(C)** Do **not** require duplicated sync+async APIs in every module — per the nature of the operation.
  Internal Rust libraries are substitutable (evaluate security/license/maintenance/deps/compat/size). Common
  contracts for errors/null-safety/resources/cancellation/timeout/limits/docs/versioning/conformance.
- **(C)** Each module is bound to the coverage matrix + RFCs + acceptance criteria + the **feature matrix**.
  Curated batteries-included. **Status: Draft.**

## Summary

Defines the stdlib's **architecture and conventions**: boundaries, module identity, common contracts
(errors/async/resources/isolation), Rust-dependency policy, and licensing. It is the normative umbrella for the
other modules.

## Goals (to formalize)

- **(C)** The **Language Core ↔ Standard Library ↔ Desktop SDK ↔ external ecosystem** boundary.
- **(C)** **Naming** conventions; module organization and **identity**.
- **(C)** Distinguish **fundamental types** (String, Array, Map, numerics) from stdlib **operations** — not
  every operation must be in the VM.
- **(C)** Complementary **synchronous and asynchronous** APIs; error handling; **null safety**;
  **ownership/lifetime**; **deterministic resource management** (I11, RFC-0011); **worker isolation**; thread
  safety; **cancellation/timeout**; **backpressure**; **resource limits**.
- **(C)** Cross-platform compatibility; **security** (per-domain risk analysis); documentation; versioning
  (ADR-0017); **conformance tests**.
- **(C)** A **Rust-dependency policy** and **licensing** (Apache-2.0-compatible, ADR-0012; internal libraries
  **substitutable**, not exposed in the public API).

## Non-goals / scope

- **(X)** Do not require every String/Array/Map/numeric operation to be in the VM.
- **(OF)** **Selective distribution** of components (size/security/reproducibility) — **without** requiring
  tree-shaking / selective linking in the minimal core.
- A complete stdlib is **not** required for the first bytecode execution.

## Specification (Draft) — common conventions

- **Errors:** all modules use the result + panic model (RFC-error-model); per-domain categories.
- **Async:** synchronous APIs (CLI/workers) + asynchronous (desktop) coherent with RFC-0006; never implicitly
  block the event loop.
- **Resources:** every native resource follows RFC-0011 (deterministic closure).
- **Isolation:** process global state (env/CWD/CLI/std streams/locale/exit) handled via **immutable snapshots**
  / explicit config; no implicit global effects between workers.

## Dependencies

Informs all stdlib modules. Depends on the contracts of types (RFC-0003), memory (RFC-0004), concurrency
(RFC-0006), io (RFC-0010), resources (RFC-0011).

## Testing strategy · Acceptance criteria

Per-module conformance bound to this RFC; an auditable dependency policy. Accepted when the conventions cover
the coverage-matrix domains and the core↔stdlib boundary is formalized. **Explicit maintainer approval.**

## Open questions

1. What is a **fundamental type** (in the language/VM) vs a stdlib operation — the exact list.
2. The **selective-distribution** mechanism (core vs optional) without premature complexity.
3. The module naming convention (`std.x`, `std.x.y`).

## References

Standard-library coverage research (v2); ADR-0012.
