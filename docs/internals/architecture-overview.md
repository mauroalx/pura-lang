# Architecture Overview

**Status:** IMPLEMENTED (M0 — frontend, bytecode model/encoder/verifier, lowering, and the register VM;
M0.1–M0.4). Features beyond the M0 subset (objects, modules, concurrency, reactivity, the Desktop SDK,
etc.) are PLANNED. See the [status taxonomy](README.md#status-taxonomy).

## Purpose

Pura-Lang is an interpreted language whose reference implementation is a Rust workspace. The core
is a pipeline of small, decoupled phases: text → tokens → AST → semantic model → bytecode
→ register virtual machine. This document gives the whole-system map; each phase has its own
Internals document.

## Design principles (NORMATIVE)

- **Minimal core first** (`docs/architecture/INVARIANTS.md`): the first working bytecode execution
  needs no OOP, concurrency, FFI, or GUI. Complexity is *designed* in the RFCs and *implemented*
  progressively.
- **Phase separation (MILESTONE_0 §12):** frontend → sema → bytecode → VM → native → CLI, with **no
  circular crate dependencies**.
- **Reuse First (ADR-0019):** prefer the Rust standard library and mature crates; the M0 frontend
  uses only `std`.
- **`unsafe_code = "forbid"`** across the workspace (MILESTONE_0 §17).
- **Byte-offset spans everywhere (T-N):** every token, AST node, and diagnostic carries a UTF-8
  byte range; identity and location are distinct axes (M0.3 `NodeId` vs `Span`).

## Workspace map

```
crates/
  pura-span         Spans + source mapping (byte offsets, line/col in Unicode scalars)
  pura-diagnostics  Structured diagnostics (category + stable code + message + span)
  pura-ast          AST for the M0 subset + NodeId + deterministic to_sexpr
  pura-lexer        Hand-written lexer (ADR-0021)             [frontend]
  pura-parser       Recursive descent + Pratt parser          [frontend]
  pura-sema         Name resolution + local type inference + SemanticModel  [frontend]
  pura-bytecode     Bytecode model + ISA + const pool + ops + encode/decode + verifier (step 7)
  pura-compile      Constant evaluation; lowering → bytecode; source mapping (step 8, in-memory)
  pura-vm           Register VM + reference counting + native binding (M0.4)
  pura-cli          CLI driver / `pura` binary (M0.4)
conformance/
  parser/   sema/   Implementation-independent golden + negative fixtures
```

Dependency direction (no cycles): `span → diagnostics → ast → lexer → parser → sema → compile →
bytecode`; `bytecode → vm` (the VM does **not** depend on the frontend).

## Data flow

```
source text (UTF-8)
   │  pura-lexer           tokens + lexical diagnostics (L0001..L0008)
   ▼
tokens
   │  pura-parser          AST (with NodeId) + syntax diagnostics (S0001..S0007)
   ▼
AST  ──(if no lex/parse errors: phase gating)──►
   │  pura-sema            diagnostics (semantic:E0001..E0022) + SemanticModel
   ▼
Analysis { diagnostics, model: Option<SemanticModel> }
   │  (model present only when there are no errors)
   ▼
pura-compile → bytecode (encode/verify) → pura-vm → result / runtime error
```

## What exists vs. what is planned

- **IMPLEMENTED (M0):** lexer, parser, AST, diagnostics, local semantic analysis + inference and the
  resolved **SemanticModel** (M0.1–M0.3 step 1); the bytecode model, constant pool, ISA, encoder/decoder
  and verifier; constant evaluation, lowering + register allocation and source mapping (M0.3); and the
  register VM + reference counting + native binding + runtime errors, with the `pura` CLI driver (M0.4).
- **PLANNED (beyond M0):** features specified in the RFCs but outside the M0 subset — objects, modules,
  concurrency, reactivity, the standard library, the Desktop SDK, serialization, regex, package
  management, and distribution. These are **not** implemented and are **not** documented here as if they
  were.

## References

- `docs/architecture/MILESTONE_0.md` (normative M0), `docs/architecture/INVARIANTS.md`
- RFC-0001 (grammar), RFC-0002 (bytecode VM), RFC-0003 (types), RFC-0004 (memory), RFC-0019 (native)
- ADR-0019 (Reuse First), ADR-0021 (hand-written lexer)

## For contributors

Start here, then read [compilation-pipeline.md](compilation-pipeline.md). Each crate has unit tests
next to the code and an implementation-independent suite under `conformance/`. Run `cargo test
--all` (and `--release`); keep `cargo fmt --all --check` and `cargo clippy --all-targets -D warnings`
clean. New language features require an approved RFC first (see `../../GOVERNANCE.md`).
