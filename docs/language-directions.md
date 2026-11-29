# Language Directions & Architecture

> This document explains **where Pura-Lang is going** and how its pieces fit together. It carefully
> separates four things: **approved strategic directions**, **draft contracts (RFCs)**, **unresolved
> decisions**, and **unimplemented functionality**. A direction being approved does **not** mean its
> detailed contract is finalized or implemented. Project maturity is **EXPERIMENTAL**.

## Positioning

Pura-Lang is **desktop-first, not desktop-only**: an interpreted, bytecode-executed language aimed at
productive, predictable, resource-efficient desktop applications, with Linux as the first target.
Guiding policies: **English First**, **Reuse First** (prefer mature, audited libraries over
reinvention), and a coherence policy that adopts ideas selectively rather than accumulating features.

## Architecture (layers)

- **Language Core** — grammar, semantics, types, scope. (RFC-0001, RFC-0003, RFC-0005)
- **Runtime** — a **register-based bytecode VM**, value representation, memory management, concurrency.
  The VM runs only **verified** bytecode. (RFC-0002, RFC-0004, RFC-0006)
- **Standard Library** — batteries-included-but-curated; internal Rust libraries stay internal and
  substitutable (not exposed in the public API). (RFC-0009, RFC-0010)
- **Desktop SDK** — GTK4 as the **initial** backend, behind the language's own abstraction; a consumer
  of the reactive layer. (RFC-0016)
- **Toolchain & Ecosystem** — CLI, tests, distribution; a future package ecosystem. (RFC-0017, RFC-0018)

Crate dependencies form a DAG with no cycles; the VM does not depend on the compiler frontend.

## Approved strategic directions

These directions are approved; their exact contracts are still being specified (see "Unresolved").

- **Fallible-value core** (direction): a public `Result`, sound optionals, and deterministic resource
  cleanup, designed as one coherent unit. Public `Result` is **folded into Alpha** (it is not a separate
  "M0.5" milestone).
- **Minimal, coherent generics** are an **Alpha requirement**, with a uniform representation as the
  preferred initial strategy and monomorphization as a possible future, evidence-driven optimization.
- **One closure model** shared by the standard library, reactivity, and (later) desktop callbacks.
- **Binding mutability is distinct from object mutability**; mutable collections have reference
  semantics; records keep value semantics.
- **Backend-independent `std.reactive`** with hybrid ergonomics, lowered onto shared reactive
  infrastructure — **no dedicated bytecode instructions solely for syntactic convenience**. The Desktop
  SDK consumes this layer; reactivity is usable outside the GUI.
- **Structured concurrency** with cooperative cancellation and worker isolation.
- **Decimal** as a base-10 numeric type distinct from `Float`; essential hashing and a CSPRNG for Beta;
  advanced cryptography deferred (reuse-first, **no custom cryptography**).
- **Explicitly rejected:** exceptions-as-control-flow, implicit truthiness, silent numeric coercion.

## Draft contracts (RFCs)

All RFCs are **Draft**. For Milestone 0, an **accepted subset** of RFC-0001/0002/0003/0013/0019 is the
normative source for what is implemented today (see `architecture/MILESTONE_0`). An accepted subset does
**not** promote the whole RFC. See the [RFC index](rfcs/README.md) and [ADR index](adr/README.md).

## Unresolved decisions (not approved)

The following are **open** and must be settled before the dependent implementation work; they are **not**
to be read as approved contracts: the exact generics representation, instantiation, and cross-module type
identity; the memory-model/cycle-handling mechanism; the detailed mutability/aliasing rules; the
fallible-value syntax and grammar; the bytecode-evolution strategy (the M0 format is not changed); full
per-API contracts; the final reactive namespace name; and the detailed diagnostic resource policy.

## Milestone boundaries

- **M0 (now):** minimal executable core (implemented; EXPERIMENTAL).
- **Alpha:** language-core maturation — generics subset, composite types (records/enums), modules,
  fallible-value core, collections, essential standard library.
- **Beta:** desktop applications — Desktop SDK, reactivity, concurrency, SQLite, serialization,
  distribution; defined by the ability of an external developer to build and distribute a real desktop
  app, not by feature count.
- **Post-Beta:** package ecosystem, advanced cryptography, JIT/AOT, additional platforms.

Initial public source publication is **independent** of later milestones and is not gated on Alpha
completion. "Standard library" details and the planned distinction between `std` and official `@pura`
packages are specified progressively in the RFCs.
