# Roadmap

> A community-facing, **capability-oriented** roadmap. It is **not** a dated commitment and **not** the
> internal development backlog. Items are organized by capability and maturity, not by percentage.
> Project maturity today is **EXPERIMENTAL**.

## Status legend

**Available** (implemented, EXPERIMENTAL) · **In development** · **Planned** · **Deferred** ·
**Unsupported** (not a goal now).

## Milestone 0 — Minimal language core · **Available (EXPERIMENTAL)**

A correct, testable core that compiles to verified bytecode and runs on a register VM via `pura run`:
integers and floats, `let`/`var`/`const`, functions and recursion, `if`/`while`, short-circuit
operators, and `print`. Accepted and frozen as the foundation — not stable, not production-ready.

## Alpha — Language-core maturation · **In development**

> The Alpha architecture is ratified (ADR-0024; see
> [architecture/ALPHA_NORMATIVE_BASELINE.md](architecture/ALPHA_NORMATIVE_BASELINE.md)). Implemented capabilities are
> EXPERIMENTAL; the [feature matrix](feature-matrix.md) gives the exact status of each.

- **Available (EXPERIMENTAL):** records and enums with pattern matching; a minimal, coherent generics subset (with
  direct generic function execution); first-class functions and closures.
- **In development:** the fallible-value core — public `Result`/`Option`, `?`, deterministic cleanup (`using`/`defer`).
- **Planned:** modules and stable type identity; collections and iterator adapters; essential standard library
  (strings, math, files, streams, env, CLI, time).

## Beta — Real desktop applications · **Planned**

Defined by an external developer being able to **build and distribute a real desktop application**:

- Desktop SDK over GTK4; declarative and imperative UI.
- Backend-independent reactivity (`std.reactive`).
- Structured concurrency and background workers.
- Local persistence with embedded SQLite.
- Serialization (JSON/TOML/CSV) and common encodings; Decimal; essential hashing and CSPRNG.
- Self-contained distribution for Linux.

## Post-Beta · **Deferred**

- Package ecosystem and official `@pura` packages.
- Advanced cryptography (reuse-first; no custom cryptography).
- JIT/AOT compilation (evidence-driven).
- Additional platforms (Windows, macOS) and architectures.

## Not current goals

Being the fastest language in every category; a complete sandbox for untrusted code; reinventing a GUI
engine or a database engine. Performance advantages, when claimed, will be backed by reproducible
evidence (see [benchmarking-methodology.md](benchmarking-methodology.md)), never asserted from the
choice of implementation technology.
