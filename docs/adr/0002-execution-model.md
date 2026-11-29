# ADR-0002 — Execution model: register-based bytecode VM

- **Status:** Accepted (directional) — 2026-11-27. **Definitive validation in the VM RFC**, with technical
  evidence (a maintainer condition).
- **Origin:** fundamentals decision round, approved by the maintainer.

## Context

Research: AST interpreters are competitive and use less memory in small apps — bytecode is **not** faster by
itself. Lua (a small, portable register VM) is a reference. The project foundation recommends bytecode and not
presuming tree-walking.

## Decision

Adopt a **bytecode VM**, with a **register-based** architecture as the preference. Rationale: **portability,
bytecode caching, tooling (disassembler), a stable distribution format, and a path to JIT/AOT** — **not** raw
speed.

## Conditions (approved — mandatory)

1. **Validate in the RFC** with evidence: *dispatch overhead*, bytecode density, memory use, and performance
   (register vs stack).
2. Plan for **bytecode caching, profiling, source mapping, constant folding**, and future **JIT/AOT**
   possibilities — without requiring their implementation for Beta.

## Consequences

- Higher memory use in small apps vs an AST → **measure**.
- An AST→bytecode compilation step; disassembler and cache as tools.

## Alternatives rejected

AST tree-walking (no clear path to JIT, a less stable distribution format); a pure hybrid is kept as an
implementation detail, not the target architecture.

## Dependencies

Depends on ADR-0001. Affects module caching, the toolchain, and ADR-0005 (type-based bytecode specialization).
**Requires the VM RFC before implementation.**
