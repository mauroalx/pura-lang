# Milestones

This is the reference for the milestone identifiers used across the repository (`M0`, `A1` … `A8`, Alpha, Beta).
Each entry gives the milestone's objective, its scope, its current status and the capabilities it delivered.
The [feature matrix](feature-matrix.md) is the single source of truth for the exact status of each feature, and the
[roadmap](roadmap.md) describes direction by capability.

## Milestones are development stages, not releases

A milestone is a planned stage of development with a defined scope. It is **not** a version or a release:

- No version of Pura has been released. Changes are recorded under `[Unreleased]` in the [changelog](CHANGELOG.md),
  and its section headings name the milestone in which each change was made.
- Everything implemented is **EXPERIMENTAL**: syntax, semantics, the bytecode format and the library surface may
  still change between milestones.
- Versioning and the release process are decided separately
  ([ADR-0017](adr/0017-versioning.md)). They begin with the first release, not with a milestone.

## Stages

| Stage | Meaning | Status |
|---|---|---|
| **Milestone 0 (M0)** | A minimal, correct language core | Implemented (EXPERIMENTAL) |
| **Alpha** | Language-core maturation, in the milestones A1 to A8 adopted by [ADR-0024](adr/0024-alpha-normative-adoption.md) and [the Alpha normative baseline](architecture/ALPHA_NORMATIVE_BASELINE.md) | In development |
| **Beta** | Building real desktop applications (Desktop SDK, reactive state, concurrency, persistence) | Planned; see the [roadmap](roadmap.md) |

## Milestone 0

**Objective:** a correct, testable core that compiles to verified bytecode and runs on a register virtual machine
through `pura run`. M0.1 to M0.5 were its internal steps: lexer and parser, semantic analysis, lowering with the
bytecode format and verifier, the virtual machine and command line, and conformance.

**Delivered:** integers and floats, `let`/`var`/`const`, functions and recursion, `if`/`while`, short-circuit logic,
`print`, the bytecode verifier and the register VM.

**References:** [architecture/MILESTONE_0.md](architecture/MILESTONE_0.md), [ADR-0023](adr/0023-m0-bytecode-type-contract-clarification.md).

## Alpha milestones

The Alpha sequence is defined by [ADR-0024](adr/0024-alpha-normative-adoption.md) §4 and
[the Alpha normative baseline](architecture/ALPHA_NORMATIVE_BASELINE.md). The owning RFCs carry an "Alpha subset"
section; adopting a subset does not make the whole RFC accepted, and adopted is not implemented.

| Milestone | Objective and scope | Status (feature matrix gives each feature) | Delivered (implemented, EXPERIMENTAL) | References |
|---|---|---|---|---|
| **A1** | Composite types and the generic machinery. Checkpoints: A1.0 foundations, A1.1 records, A1.2 enums and pattern matching, A1.3 generics, A1.4 integration | Implemented subset | Function signatures in the bytecode format and call-boundary type checks; records; enums; `match` with exhaustiveness checking; structural equality; generic records, enums and functions with capability bounds and explicit or inferred type arguments. A1.4 (integration) has no separate changelog entry; the cross-feature behavior of A1.1–A1.3 is covered by the integration conformance cases (`conformance/runtime/integration_*`, `generic_cross_feature*`) | [RFC-0003](rfcs/0003-type-system.md), [ADR-0025](adr/0025-bytecode-v2-function-signatures.md) |
| **A2** | First-class function values, indirect calls and closures | Implemented subset | Structural function types, values of top-level and generic functions, indirect calls, closures with captures, cells | [RFC-0003](rfcs/0003-type-system.md) |
| **A3** | Errors, `?` and resource lifecycle | Implemented subset | `Option`/`Result` in the prelude, `?` propagation, `defer` and `using` with ordered cleanup on every exit, unwinding | [RFC-0013](rfcs/0013-error-model.md), [RFC-0011](rfcs/0011-resource-lifecycle.md) |
| **A4** | Modules, imports and visibility | Implemented subset | Multi-file programs, imports with aliases, visibility, stable nominal identity across modules | [RFC-0007](rfcs/0007-modules.md), [ADR-0026](adr/0026-alpha-module-system.md) |
| **A5** | User-facing collections (`List`, `Map`, `Set`) and the public weak-reference API | Implemented (EXPERIMENTAL); validation in progress | Prelude `List<T>`, `Map<K, V>`, `Set<T>` and `Weak<C>`; list and map literals and `Set::of`; index reads and writes; members and associated functions; `for` loops with `enumerate`/`keys`/`values`/`entries` and `break`/`continue`; non-owning weak references with `upgrade`; bytecode format v8. Limitations: KL-A5-01 to KL-A5-05 | [RFC-0009](rfcs/0009-stdlib-architecture.md), [RFC-0004](rfcs/0004-memory-model.md), [language-reference.md](language-reference.md) §17 |
| **A6** | The fundamental standard library | Planned | — | [RFC-0009](rfcs/0009-stdlib-architecture.md) |
| **A7** | Diagnostics hardening | Planned | — | [ADR-0024](adr/0024-alpha-normative-adoption.md) |
| **A8** | Execution performance, resource limits and execution policy; Alpha homologation, including the mandatory cycle-policy reevaluation | **Execution work completed** (EXPERIMENTAL); **homologation and cycle-policy obligations continue until final Alpha validation** | Completed: a compact register-VM runtime (per-run compact instruction stream, fused forms, homogeneous instruction regions, integrated and verified call paths), execution policy (unmetered by default; an optional step budget) and resource limits (frames, registers, call depth, heap objects and bytes, decoded data). Continuing: the cycle-policy reevaluation and final Alpha homologation | [vm-runtime.md](internals/vm-runtime.md), [ADR-0024](adr/0024-alpha-normative-adoption.md) |

**Execution order.** The milestones were adopted as A1 to A8. A8's execution and resource-limit work was carried out
after A4. The remaining sequence is **A5 → A6 → A7**, followed by final Alpha validation.

## What a milestone identifier means in other documents

- **[Changelog](CHANGELOG.md):** a heading such as "Added (A4 modules)" records the milestone in which a change was
  made.
- **[Known limitations](known-limitations.md):** identifiers such as `KL-A8-01` embed the milestone in which the
  limitation was recorded.
- **ADRs and RFCs:** refer to milestones by these identifiers in their decision context. They are historical records
  and keep their wording.
- **Internals:** describe the architecture as it is today and do not depend on milestone identifiers.
