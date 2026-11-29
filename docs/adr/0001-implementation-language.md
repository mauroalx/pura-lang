# ADR-0001 — Implementation language: Rust

- **Status:** Accepted (directional) — 2026-11-27. An internal architecture decision; FFI/build details are
  validated in the corresponding RFCs.
- **Origin:** fundamentals decision round, approved by the maintainer.

## Context

The whole stack (lexer → parser → VM → stdlib → FFI → Desktop SDK) grows from this choice. Research: GTK/gtk-rs
`!Send/!Sync`; C FFI, native binaries, the cgo tension; absence of data races in safe Rust.

## Decision

Implement the Pura-Lang runtime in **Rust**.

## Conditions (approved — mandatory)

1. **Stable Rust** (not nightly) as the base.
2. **Incremental builds** in the development flow (full recompilation is a bottleneck) — configured to speed up
   the cycle.
3. **Minimize `unsafe`**; each `unsafe` block requires **justification, documentation, and specific tests**.
4. **The language core is decoupled** from the graphics toolkit and platform-specific dependencies.

## Consequences

- First-class C FFI for GTK and SQLite; `gtk-rs` helps model thread affinity in the type system itself.
- A learning curve and compilation times (mitigated by incremental builds).
- Parts of the runtime (RC/GC, FFI) will use controlled `unsafe` (condition 3).

## Alternatives rejected

C, C++, Zig — less memory safety by default (C/C++) or a less mature ecosystem for the goals.

## Dependencies

Enables ADR-0002 (execution), ADR-0003 (memory), FFI, and the build strategy.
