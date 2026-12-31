# Architecture Overview

**Status:** IMPLEMENTED, EXPERIMENTAL (Alpha). The frontend (lexer, parser, AST, whole-program semantic
analysis with modules), constant evaluation, lowering to bytecode format v13, the bytecode verifier and the
register VM are implemented and run end to end by `pura run`. Concurrency, reactivity, the standard library
beyond the built-in natives, the Desktop SDK, a public FFI and packaging are PLANNED. See the
[status taxonomy](README.md#status-taxonomy) and [feature-matrix.md](../feature-matrix.md).

## Purpose

Pura-Lang is an interpreted language whose reference implementation is a Rust workspace. The core is a
pipeline of small, decoupled phases: source text → tokens → AST → module graph → semantic model → constant
values → bytecode → verified bytecode → register virtual machine. This document is the whole-system map;
each phase has its own Internals document (see [README.md](README.md)).

## Design principles

- **Minimal core first** (`docs/architecture/INVARIANTS.md`): complexity is designed in the RFCs and
  implemented progressively; nothing is documented as implemented before it is.
- **Phase separation (`docs/architecture/MILESTONE_0.md` §12):** each phase consumes the contract the previous
  phase established and does not re-infer it; there are no circular crate dependencies.
- **Core sovereignty and Reuse First (ADR-0019):** the language core (lexer, parser, AST, semantic analysis,
  compiler, bytecode, verifier, VM, module resolver) uses only the Rust standard library. The single external
  dependency of the workspace is `rustix` (pinned `=1.1.6`), used only by the Linux source provider
  (`crates/pura-source-linux/Cargo.toml`) and compiled only on 64-bit x86 and ARM Linux.
- **`unsafe_code = "forbid"`** across the workspace (`Cargo.toml` `[workspace.lints.rust]`).
- **Byte-offset spans everywhere:** every token, AST node and diagnostic carries a UTF-8 byte range; identity
  (`NodeId`, symbol and type ids) and location (`Span`) are separate axes.
- **Bounded work:** each phase charges its work against explicit limits before doing it (diagnostic budget,
  parser depth, resolution and binding budgets, decode and verify limits, VM limits). See
  [vm-runtime.md](vm-runtime.md#resource-limits-layer-4) and [bytecode-verification.md](bytecode-verification.md).

## Workspace map

```
crates/
  pura-span          Spans and source files (byte offsets; line/column in Unicode scalars)
  pura-diagnostics   Structured diagnostics (category + stable code + message + span) and the diagnostic budget
  pura-ast           AST + NodeId + deterministic S-expression printing
  pura-lexer         Hand-written lexer (ADR-0021)                              [frontend]
  pura-parser        Recursive descent + Pratt expression parser                [frontend]
  pura-modules       Platform-independent module resolution: logical paths, discovery, import graph, budgets
  pura-source-linux  Linux source provider: descriptor-relative, confined, bounded reads (the only external dep)
  pura-sema          Whole-program name binding, type checking and inference, SemanticModel   [frontend]
  pura-compile       Constant evaluation; lowering to bytecode; source map
  pura-natives       Declarative native catalog: every native's key, class, name, signature and index (no dependencies)
  pura-bytecode      Bytecode model (format v13), instruction set, constant pool, encoder/decoder, verifier
  pura-vm            Register VM: compact runtime, per-run heap, frames, natives, errors, resource limits
  pura-std-kernels   Native kernels implemented outside the VM, injected by the driver (today one test-only kernel)
  pura-cli           `pura` driver: assembles the pipeline and the VM, renders diagnostics and runtime errors
conformance/         Implementation-independent fixtures (parser, sema, modules, pipeline, runtime, resources)
fuzz/                Development-only fuzzing harness (not part of the distributed product)
```

Production dependency edges (from each crate's `[dependencies]`; no cycles):

| Crate | Depends on |
|---|---|
| `pura-span`, `pura-natives` | nothing |
| `pura-bytecode` | `pura-natives` |
| `pura-diagnostics`, `pura-ast` | `pura-span` |
| `pura-lexer` | `pura-span`, `pura-diagnostics` |
| `pura-parser` | `pura-span`, `pura-diagnostics`, `pura-ast`, `pura-lexer` |
| `pura-modules`, `pura-sema` | `pura-span`, `pura-diagnostics`, `pura-ast`, `pura-parser` (each independently; `pura-sema` does not depend on `pura-modules`); `pura-sema` also `pura-natives` |
| `pura-source-linux` | `pura-modules` (+ `rustix` on supported Linux targets) |
| `pura-compile` | `pura-span`, `pura-diagnostics`, `pura-ast`, `pura-sema`, `pura-bytecode`, `pura-natives` |
| `pura-vm` | `pura-bytecode`, `pura-natives` |
| `pura-std-kernels` | `pura-vm` (its kernel interface), `pura-natives` |
| `pura-cli` | `pura-span`, `pura-diagnostics`, `pura-parser`, `pura-sema`, `pura-compile`, `pura-bytecode`, `pura-vm`, `pura-natives`, `pura-modules`, `pura-source-linux`, `pura-std-kernels` |

The VM's production dependencies are `pura-bytecode` and `pura-natives` (`crates/pura-vm/Cargo.toml`); the frontend
crates are development dependencies used to compile test programs. Kernel crates sit above the VM: `pura-std-kernels`
depends on the VM's kernel interface, the driver injects it, and no crate of the language core depends on it (checked by
`scripts/check-deps.sh`: a core crate reaches no workspace crate outside the core). The bytecode crate depends only on the native
catalog, which has no dependency at all, so the verifier cannot rely on frontend facts.

## Data flow

```
entry file + package roots (pura run)          in-memory source (run_source_with, tests)
        │  pura-source-linux: confined reads          │
        ▼                                             ▼
   pura-modules::resolve ── per module: lex (L…) + parse (S…) ──► ModuleGraph (canonical order)  [M… codes]
        │   stop if any lexical, syntax or module error
        ▼
   pura-sema::analyze_modules ──► SemanticModel (only when there are no semantic errors)        [E… codes]
        ▼
   pura-compile::evaluate_program_consts_with_budget ──► constant values (errors stop here)
        ▼
   pura-compile::lower_program_with_budget ──► BytecodeModule (format v13) + SourceMap
        │   stop if the shared diagnostic budget was exhausted anywhere
        ▼
   pura-bytecode::verify(&module, &registry) ──► Verified<'_> witness (or a VerifyError, exit 2)
        ▼
   pura-vm::run(&verified, &host, out, &limits) ──► Ok / VmError (rendered with the source map, exit 1)
```

`pura run` verifies the in-memory module directly; it does not encode and decode it. The encoder/decoder
([bytecode-encoding.md](bytecode-encoding.md)) is the serialized form used by tools and tests
(`pura_cli::compile_path_to_bytecode`, which also checks that the result loads under the default
`DecodeLimits`). Details of each stage and of the gating between them are in
[compilation-pipeline.md](compilation-pipeline.md).

## What exists vs. what is planned

- **IMPLEMENTED (EXPERIMENTAL):** the language subset described in `docs/language-reference.md` and tracked in
  `docs/feature-matrix.md` — functions, first-class function values and closures with captures, records and
  enums with nominal identity, `match`, generics with capability bounds, `Option`/`Result` and `?`, the `Error`
  type, `defer`/`using` with deterministic cleanup and unwinding, modules and packages, the built-in collections
  (`List`, `Map`, `Set` and `Weak` references, with literals, indexing, members and `for` loops), checked
  arithmetic, and the built-in natives (`print`, the `Error` natives and the generic collection natives). Native resource types with handles exist only in the
  test-only conformance catalog (`NativeHost::conformance`), not in the language catalog used by `pura run`.
- **PLANNED:** features specified in RFCs but not implemented — concurrency and workers, async, reactivity, the
  standard library, the Desktop SDK, a public FFI, serialization, regular expressions, package management and
  distribution. They are not documented here as if they existed.

## References

- `docs/architecture/MILESTONE_0.md`, `docs/architecture/INVARIANTS.md`, `docs/architecture/ALPHA_NORMATIVE_BASELINE.md`
- RFC-0001 (grammar), RFC-0002 (bytecode VM), RFC-0003 (types), RFC-0004 (memory), RFC-0007 (modules),
  RFC-0013 (errors), RFC-0019 (native integration)
- ADR-0019 (Reuse First), ADR-0021 (hand-written lexer)

## For contributors

Start here, then read [compilation-pipeline.md](compilation-pipeline.md). Each crate has unit tests next to the
code and an implementation-independent suite under `conformance/`. Run `cargo test --all` (and `--release`);
keep `cargo fmt --all --check` and `cargo clippy --all-targets -D warnings` clean. New language features require
an approved RFC first (see `../../GOVERNANCE.md`).
