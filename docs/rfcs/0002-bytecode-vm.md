# RFC-0002 — Bytecode virtual machine (register-based)

- **Identifier:** RFC-0002
- **Status:** Draft · **M0 subset Accepted (granular, 2026-11-27)** — the normative source for M0 is
  `docs/architecture/MILESTONE_0.md`; the rest of the RFC remains Draft.
- **Author(s):** Pura-Lang maintainers (proposal); pending maintainer approval.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0002 (register-based bytecode), ADR-0001 (Rust), ADR-0003 (RC + isolation),
  ADR-0007 (cross-worker), ADR-0017 (bytecode versioning)
- **Prerequisites (RFCs):** RFC-0001 (grammar/AST)

## Maintainer review (2026-11-27) — direction approved, kept Draft

Register-based is approved as the **target architecture**. Guidelines (**C**/**EI**/**OF**):

- **(C → validation)** The comparison with a stack-based design is an **empirical validation** (hypothesis +
  benchmark), **not** the development of a second complete VM.
- **(EI)** Dispatch: a **`match` in stable Rust** first. **No** computed goto, assembly, or `unsafe` for
  optimization **without evidence of a bottleneck** (**OF**).
- **(EI)** Value representation: an initial **tagged union**; **NaN-boxing (OF)** only later, with a benchmark
  (portability/precision/pointers/FFI/safety).
- **(C)** Primitives **avoid allocation and reference counting** where possible. **Separate the physical
  representation from the semantics** (RFC-0003/0005). (Invariants I1/I8.)
- **(C)** Formalize frames, calling convention, returns, closures, stack limits, error propagation,
  unwinding, and the interaction with memory.
- **(C)** A register **MOVE is not a semantic ownership transfer** between workers — distinguish the two
  (see RFC-0004).
- **(C)** Bytecode verifier: encoding, operands, limits, control flow, initialized registers, indices,
  compatibility, safety invariants. **Valid bytecode is not trusted/sandboxed.**
- **(C)** Cache keyed by: source, dependencies, compiler version, bytecode format, configuration.
- **(EI)** 32-bit widths / register limits: evaluate with workloads; **do not fix arbitrarily**.
- **(C)** JIT/AOT are out of scope for Beta; **do not promise** stable bytecode compatibility prematurely.
  **Status: Draft.**

## Summary

Specifies Pura-Lang's **register-based** bytecode VM, the bytecode format, the opcode set, the execution
model, and the hooks for caching, profiling, source mapping, and future evolution toward JIT/AOT.

## Motivation

ADR-0002 fixed register-based bytecode **for portability, caching, tooling, and a path to JIT** (not for raw
speed). This RFC formalizes the design and requires the **empirical validation** the maintainer made a
condition.

## Problem

We need a bytecode format and a VM that: (a) start fast; (b) have competitive density and memory use
(bytecode costs more memory in small apps — to be measured); (c) support RC + worker isolation
(ADR-0003/0007); (d) are versionable (ADR-0017); (e) enable tools (disassembler, profiler).

## Goals

- Specify per-call frames/registers (Lua-like model), the call stack, and the calling convention.
- Define the opcode set and the encoding (width, operands).
- Define the bytecode file format + **caching** and **source mapping**.
- Hooks for constant folding, profiling, and future type-based specialization (ADR-0005).

## Non-goals

- Implementing **JIT/AOT** (out of scope for Beta, ADR-0002) — only leave the path open.
- Defining the GC/RC in detail (RFC-memory-model) — here only the VM↔memory interface.
- Bytecode stability before formal validation (ADR-0017).

## Specification

> **Proposal (Draft).** Numeric decisions depend on benchmarks (see Acceptance criteria).

- **Model:** register-based; registers relative to a per-frame base (Lua-like).
- **Execution:** an interpreter with a **dispatch** technique to be decided (switch, direct/indirect
  threading, computed goto) — to be measured (Open questions).
- **Memory:** values via RC (ADR-0003); cross-worker objects follow the lightweight model (ADR-0007:
  immutable/move/handle). Native/FFI pinned to the worker.
- **Bytecode format:** a header with the **format version** (ADR-0017), a constant pool, a symbol table, a
  **source map**; designed for on-disk caching.
- **Tools:** disassembler and trace as part of the toolchain.

## Examples (conceptual)

```
// source:  let z = a + b
// bytecode (illustrative, register-based):
ADD   r3, r1, r2      ; r3 = r1 + r2
MOVE  rZ, r3
```

## Alternatives considered

- **Stack-based VM:** simpler to generate, but more instructions / lower density. Register vs stack to be
  decided with evidence (ADR-0002, condition 1).
- **AST tree-walking:** rejected as the target architecture (ADR-0002); no stable distribution format and no
  path to JIT.

## Dependencies

RFC-0001 (input AST). Interacts with RFC-memory-model, RFC-type-system (specialization), RFC-versioning
(format), RFC-concurrency (workers).

## Architectural impact

Defines the AST→bytecode→execution contract and the VM↔memory↔scheduler interface. It is the runtime core;
decisions here bound future performance.

## Security impact

Bytecode verification (untrusted input): check register limits, jumps, constant pool; **bytecode fuzzing**
(ADR-0016). Loaded bytecode must be verified before execution.

## Performance impact

Dispatch, density, and value layout are the main factors. **Requirement (ADR-0002):** measure dispatch
overhead, density, memory, and performance — register vs stack — with reproducible baselines.

## Compatibility

The bytecode format is **versioned separately** (ADR-0017); no stability promise before formal validation.
The cache is invalidated by format/edition version.

## Testing strategy

Execution conformance tests (golden result/trace); bytecode fuzzing; verification tests (malformed bytecode
must be rejected); benchmarks with regression limits; debug vs release (ADR-0016).

## Acceptance criteria

- The format + opcodes + calling-convention specification published.
- **Empirical evidence** (dispatch/density/memory/perf; register vs stack) attached.
- The bytecode verifier specified.
- Explicit maintainer approval.

## Open questions

1. **Register vs stack** — decide with a benchmark (ADR-0002 recommends register).
2. **Dispatch** technique (switch vs threading vs computed goto in stable Rust).
3. Instruction width (fixed 32-bit, Lua 5.3-style?) and the max number of registers/frame.
4. Value representation (NaN-boxing? tagged union?) — interacts with RC and types.
5. **Caching** and invalidation strategy (interacts with RFC-modules).

## References

ADR-0002/0001/0003/0007/0017; Lua register-VM research; execution/memory research; module-cache research.
