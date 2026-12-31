# Pura-Lang Internals

Engineering documentation of **how the language works** — for contributors, researchers, and
engineers, not for application developers (that is the Language/Standard-Library reference).

> **No documentation, no done.** A public feature is not `DONE` while its required documentation is
> incomplete. These documents are the canonical, English-first
> record of the implementation and evolve **incrementally with each milestone**.

## Status taxonomy

Every Internals document states, per subsystem, where each claim sits:

- **PLANNED** — approved architecture, not yet implemented (RFC/ADR only).
- **NORMATIVE** — an approved, binding contract (RFC / `docs/architecture/MILESTONE_0.md`).
- **IMPLEMENTED** — present in the code and tested.
- **PARTIAL** — a subset is implemented; the rest is a known limitation.
- **EXPERIMENTAL** — implemented but unstable / subject to change.
- **LIMITATION** — a known gap (`docs/known-limitations.md`, `KL-xxxx`).
- **FUTURE OPTIMIZATION** — deliberately deferred `[OF]`.

Rules: never document a planned component as implemented; never present a performance hypothesis as
a proven result; never publish private or operational data or credentials.

## Coverage (current milestone: M0, frontend)

Documents exist only for **implemented** components. Everything else is listed as PLANNED with its
RFC/ADR, and will be written as it is implemented (no anticipation).

| Component | Status | Document | Source | Spec |
|-----------|--------|----------|--------|------|
| Architecture Overview | IMPLEMENTED (frontend) | [architecture-overview.md](architecture-overview.md) | workspace | MILESTONE_0 |
| Compilation Pipeline | IMPLEMENTED, EXPERIMENTAL (lex → parse → sema → lower → verify → run) | [compilation-pipeline.md](compilation-pipeline.md) | crates/ | MILESTONE_0 §6/§12 |
| Lexer and Parser | IMPLEMENTED (M0 subset) | [lexer-and-parser.md](lexer-and-parser.md) | `pura-lexer`, `pura-parser` | RFC-0001, ADR-0021 |
| AST and Semantic Model | IMPLEMENTED (M0 subset) | [ast-and-semantic-model.md](ast-and-semantic-model.md) | `pura-ast`, `pura-sema` | MILESTONE_0 §12 |
| Type System Internals | PARTIAL (local inference) | [type-system.md](type-system.md) | `pura-sema` | RFC-0003, MILESTONE_0 §2/§3 |
| Constant Evaluation | IMPLEMENTED (M0.3 step 3) | [constant-evaluation.md](constant-evaluation.md) | `pura-compile`, `pura-bytecode::ops` | MILESTONE_0 §3/§5 |
| Diagnostics | IMPLEMENTED | [diagnostics.md](diagnostics.md) | `pura-diagnostics` | MILESTONE_0 §10 |
| Bytecode Instruction Set | IMPLEMENTED (model/ISA, format v13 — the v12 instructions (core, composite, generic, function-value, cleanup, collection, upvalue, collection key, map match and typed map index write) plus `IntBits`) | [bytecode-instruction-set.md](bytecode-instruction-set.md) | `pura-bytecode` | MILESTONE_0 §7, RFC-0002 |
| Bytecode Encoding and Decoding | IMPLEMENTED (format v13 only: v12 plus the native and catalog-type imports section, the opaque value leaf and record type kind 3) | [bytecode-encoding.md](bytecode-encoding.md) | `pura-bytecode` (`encode`) | MILESTONE_0 §7/§11 |
| Bytecode Verification | IMPLEMENTED (M0.3 step 7) | [bytecode-verification.md](bytecode-verification.md) | `pura-bytecode` (`verify`) | MILESTONE_0 §7/§11, RFC-0002 |
| Source Mapping | IMPLEMENTED (M0.3 step 8) | [source-mapping.md](source-mapping.md) | `pura-compile` (`source_map`) | MILESTONE_0 §6, RFC-0002 |
| Modules: Resolution and Name Binding | IMPLEMENTED (A4; resolution, analysis and lowering; run by `pura run`) | [modules.md](modules.md) | `pura-modules`, `pura-sema` (`modules`) | RFC-0007 (modules) |
| Linux Source Provider | IMPLEMENTED (A4; reads every source of `pura run` on Linux x86-64/aarch64) | [source-provider.md](source-provider.md) | `pura-source-linux` | RFC-0007 (modules) |
| Virtual Machine / Instruction Dispatch | IMPLEMENTED (register VM: compact per-run instruction stream, fused forms, homogeneous regions, an extension tier for collection operations, integrated and verified call paths, a self-call switch window, metered and unmetered modes) | [vm-runtime.md](vm-runtime.md), [vm-type-safety.md](vm-type-safety.md) | `pura-vm`, `pura-cli` | MILESTONE_0 §7/§9/§10, RFC-0002 |
| Lowering and Register Allocation | IMPLEMENTED (M0.3 steps 4–5: expr/stmt, control flow, calls; evaluated inlining, EXPERIMENTAL) | [lowering-and-registers.md](lowering-and-registers.md) | `pura-compile` | MILESTONE_0 §7 |
| Register Allocation and Call Frames | IMPLEMENTED (compiler regalloc + calling convention) | [lowering-and-registers.md](lowering-and-registers.md) | `pura-compile` | MILESTONE_0 §7 |
| Value Representation | IMPLEMENTED (16-byte tagged values; heap values reached through validated handles) | [vm-type-safety.md](vm-type-safety.md), [vm-runtime.md](vm-runtime.md) | `pura-vm` | MILESTONE_0 §2/§7 |
| Memory Management / Reference Counting | IMPLEMENTED (per-run heap with validated generational handles and non-atomic reference counting for strings, composites with heap payloads, cells, closures, errors and collections; non-owning weak references to collections) | [vm-runtime.md](vm-runtime.md) | `pura-vm` | MILESTONE_0 §8, RFC-0004 |
| Built-in Collections (`List`, `Map`, `Set`, `Weak`) | IMPLEMENTED, EXPERIMENTAL subset (bytecode format v8: collection instructions, hidden iteration state, weak references, generic natives) | [bytecode-instruction-set.md](bytecode-instruction-set.md), [bytecode-verification.md](bytecode-verification.md), [vm-runtime.md](vm-runtime.md), [lowering-and-registers.md](lowering-and-registers.md) | `pura-sema` (`collections`), `pura-compile`, `pura-bytecode`, `pura-vm` (`collections`, `coll_ops`) | RFC-0001, RFC-0003, RFC-0009 |
| Ownership / Lifetime / Resource Management | PARTIAL (implemented: a reference-counted per-run heap with validated handles and deterministic release on overwrite, frame end and teardown; `defer`/`using` cleanups run last-first on every exit, including unwinding; validated native resource handles. Planned: the public weak-reference API, the cycle and context-shutdown policy, and the full resource-lifecycle protocol) | [vm-runtime.md](vm-runtime.md) | `pura-vm` | RFC-0004, RFC-0011 |
| Threading / Worker Isolation / Shared Immutable Data | PLANNED | — | — | RFC-0004, RFC-0006 |
| Async Runtime / Scheduling / Cancellation | PLANNED | — | — | RFC-0006 |
| Native Integration and FFI | PARTIAL (built-in natives declared in one catalog, with typed boundaries, `print`, generic collection natives with parametric signatures, leaf natives, native resource handles, kernels implemented outside the VM and injected by the host through a sealed kernel interface (typed arguments, opaque values of declared representation, arguments checked before the kernel runs), and scoped admission of input-sized results; no async, no public FFI, no platform service) | [vm-runtime.md](vm-runtime.md), ast-and-semantic-model / type-system | `pura-natives`, `pura-sema`, `pura-vm`, `pura-std-kernels` | RFC-0019, MILESTONE_0 §9 |
| Module Resolution and Initialization | IMPLEMENTED (multi-file units, `import`/`from … import`, `pub` visibility, deterministic initialization order) | [modules.md](modules.md), [source-provider.md](source-provider.md) | `pura-modules`, `pura-sema` (`modules`) | RFC-0007 |
| Standard Library Architecture | PLANNED | — | — | RFC-0009 |
| Reactive Engine | PLANNED | — | — | RFC-0012 |
| Desktop SDK and Backend | PLANNED | — | — | RFC-0016 |
| Error Propagation and Unwinding | IMPLEMENTED, EXPERIMENTAL subset (`Option`/`Result`/`Error`, the `?` operator, `defer`/`using` cleanups run on every exit including unwinding) | [vm-runtime.md](vm-runtime.md), [lowering-and-registers.md](lowering-and-registers.md) | `pura-sema`, `pura-compile`, `pura-vm` | RFC-0013 |
| Security Model and Runtime Invariants | PLANNED | — | — | `docs/architecture/INVARIANTS.md` |
| Performance Engineering / Profiling | PLANNED | — | — | — |
| Build, Packaging and Distribution | PLANNED | — | — | RFC-0017, RFC-0018 |

## Conventions

- **Language:** American English (en-US), canonical.
- **Versioning:** each document tracks the same commit as the code it describes; architectural
  changes update the affected documents, diagrams, invariants, and `TRACEABILITY.md`.
- **References:** link to the RFCs (`docs/rfcs/`), ADRs (`docs/adr/`), the normative
  `docs/architecture/MILESTONE_0.md`, and the relevant crate.
- **Diagrams:** ASCII diagrams inline (kept legible without external tooling).
