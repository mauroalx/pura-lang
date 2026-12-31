# Source Mapping

> **Format note.** References below to the "v1 binary format" date from M0. The source map is still
> **in-memory only** and is not serialized in the current format (version 13) either.

**Status:** IMPLEMENTED (M0.3 step 8). Crate: `pura-compile` (module `source_map`), produced by
lowering. It is **diagnostic metadata**, not part of the bytecode; execution is the VM (M0.4,
IMPLEMENTED). Spec: `MILESTONE_0.md` §6, RFC-0002.

## Objective

Preserve the association between each **bytecode instruction** and the **source position** it came
from, so the toolchain can produce precise diagnostics (e.g. *`error: integer division by zero` →
`calculator.pr:3:12`* with a caret under the offending expression), trace AST → lowering → bytecode,
and later build runtime diagnostics and stack traces. This step builds **only** that mapping
infrastructure — **no** debugger, IDE, profiler, or VM.

## Where it lives and why (boundary)

The source map is produced by **lowering** (`pura-compile`) and returned in
[`LowerResult::source_map`] next to the `BytecodeModule`. It is deliberately **outside**
`pura-bytecode`:

- **Optional, in-memory diagnostic metadata.** It is **not** a field of the bytecode model and is
  **not serialized** into the v1 binary format — the encoder/decoder are untouched. Its **absence
  cannot change program semantics** (MILESTONE_0 §6).
- **Not an execution authority (§7).** The verifier and the VM decide admissibility and
  execution from the **bytecode alone**. Keeping the map in the compiler, away from the execution
  core, enforces this structurally: `pura-bytecode` never sees diagnostic metadata.

## Structures

```
SourceMap     { source: String, functions: Vec<FunctionSpans> }   // one entry per module function
FunctionSpans { spans: Vec<Span>, origins: Vec<(u32, u32)> }      // spans[i] ↔ code[i]; origins empty or one per instruction
```

**Origin table (diagnostics only).** When the inlining pass
([lowering-and-registers.md](lowering-and-registers.md#evaluated-inlining-experimental)) rewrites a function, its
`FunctionSpans` also records, for every instruction, the `(function, instruction)` coordinate it had before inlining:
an instruction copied from a callee maps to the callee's coordinate, a caller instruction to its own former index. A
function the pass leaves unchanged has an empty table and `SourceMap::origin` returns the coordinate itself. The span of
an inlined instruction is the callee instruction's span (spans are global source offsets). The command-line driver
names the origin coordinate in a runtime-error header and looks the span up at the executed coordinate, so a report
reads exactly as without the pass (`pura-cli` `tests/origin_table.rs`). `SourceMap::validate` rejects a table whose
length differs from the instruction count or that names a missing function. The table never feeds execution.

- **Source identity** is the **logical name** the front end assigned (what was passed to the parser,
  e.g. `"calculator.pr"`), carried as a string — **never** a machine-absolute path as permanent
  identity. Line/column is resolved on demand against a `SourceFile`.
- **Units.** Spans are half-open **byte** ranges `[lo, hi)` into UTF-8 source (the `pura-span`
  contract). Byte offset, Unicode scalar, grapheme cluster, and visual column are **distinct**; the
  map stores **byte** spans and converts to 1-based (line, column in Unicode scalars) only via
  `SourceFile::line_col` — the two are never conflated.

## Flow (how spans are attached)

Lowering keeps a `spans: Vec<Span>` in **lockstep** with the instruction vector: every `emit(instr,
span)` pushes both, so each `code[i]` has exactly one `spans[i]`. When a function finishes, its spans
become a `FunctionSpans`, and the module-wide `SourceMap` collects one per lowered function (aligned
with `module.functions`).

### Span-attribution rules (initial granularity)

There is **no** one-to-one AST-node ↔ instruction correspondence; the rules are:

| Construct | Instruction(s) | Span |
|-----------|----------------|------|
| Literal / const use | `LoadConst` | the literal / name-use span |
| Unary / binary op | `NegInt`/`Not`/`IntArith`/`IntCmp`/… | the (unary/binary) expression span |
| `let`/`var` / assignment | `Move` into the binding | the statement span |
| `return` | `Return` | the `return` statement span |
| Call & arguments | `Call`/`CallNative`; arg `Move`s | the call-expression span; each arg `Move` → that argument's span |
| `if` / `while` (synthetic) | `JumpIfFalse`, skip-else `Jump`, back edge | the `if` / `while` statement span |
| `&&` / `\|\|` short-circuit (synthetic) | branch + result `Move`s | the logical-expression span |
| Implicit unit return (synthetic) | trailing `Return` | the function body span |

Synthetic control-flow instructions (no direct source text) always take the span of the **construct
they implement**, so every instruction — including synthetic ones — has a valid, in-bounds span.

## Guarantees

- **Completeness & validity.** Every instruction of every lowered function has exactly one span.
  `SourceMap::validate(module, source_len)` checks one `FunctionSpans` per function, one span per
  instruction, and every span well-formed (`lo ≤ hi`) and within `[0, source_len]`.
- **Determinism.** Identical input lowers to an identical map (`SourceMap: PartialEq`).
- **Independence.** The bytecode is identical regardless of the source name, and a module round-trips
  / verifies with no source map at all — the map never feeds execution.
- **UTF-8 correctness.** Spans are byte offsets; multi-byte text maps and resolves correctly.

## Contracts and responsibilities (step-9 review follow-ups)

- **Logical source identity — who prevents absolute-path leakage.** The map stores, verbatim, the
  name the **caller** passed to the front end; the library neither derives nor normalizes paths. Not
  leaking a machine-absolute path is therefore the **caller's** responsibility (a CLI/driver should
  pass a project-relative or display name). The library guarantees only that it adds nothing — it
  never fabricates a path, and nothing in this step hashes or embeds the file system.
- **Source correspondence — a `SourceFile` must be the *same bytes* used at compilation.** Spans are
  byte offsets into the exact source that was compiled. Resolving them against a different
  `SourceFile` yields wrong or meaningless positions **even if the name and length match** — equal
  name or length does **not** prove content identity. Keeping the right source paired with the map is
  the caller's contract; the map does not (and, per the step-9 scope, must not) add mandatory source
  hashing to enforce it.
- **VM independence.** Associating a runtime error with a source span is the job of an **outer
  coordination layer** (the driver/toolchain), which holds both the map and the source. The VM
  depends only on `pura-bytecode` and must **not** depend on `pura-compile` or on the source map; the
  map is diagnostic metadata beside execution, never inside it.

## Security & resource safety

- `validate` rejects out-of-bounds / inverted spans, function-count and per-function length
  mismatches, as a typed `SourceMapError` (`Display` + `Error`) — never a panic.
- The map is **O(instructions)** in size (one span per instruction). It carries only byte offsets and
  the logical source name, so it **does not** embed machine-absolute paths or other private data.
- A tampered or absent map is a **diagnostic** concern only: it is **never** treated as authority for
  the bytecode's semantics or execution. When the source is unavailable, diagnostics degrade (no
  line/column), but the program's meaning is unchanged.
- **Panic-free resolution ≠ accepting invalid metadata.** `SourceFile::line_col` is total: an
  out-of-range offset is clamped, and an offset that falls **inside** a multi-byte UTF-8 character (a
  tampered or corrupted span) is floored to the nearest character boundary before measuring — so
  resolving a bogus span can never panic during a lookup or diagnostic rendering (regression-tested at
  both the `pura-span` and `source_map` layers). This is **presentation tolerance only**: it does
  **not** make a tampered span *valid*. The authority on metadata validity remains
  `SourceMap::validate`, which still **rejects** an out-of-bounds or inverted span — the two concerns
  are deliberately distinct.

## Binary format and future persistence

The v1 binary format is **unchanged**; the source map is **in-memory only**. If persisting it is ever
wanted (e.g. shipping diagnostics with a compiled artifact), that requires a **separate, versioned**
optional metadata section proposed and authorized first (alternatives, impact, versioning) — it must
**not** silently alter the v1 format, and optional metadata must never change program semantics. This
is registered as backlog, not done here.

## Testing

`pura-compile` unit tests (`source_map`): span lookup, `validate` (consistent / function-count /
length / out-of-bounds), `line_col` resolution, error `Display`. Integration test
(`tests/source_map_real.rs`): on real programs, every instruction is mapped and the map validates;
arithmetic maps to the operator (`"1 + 2"`), a call maps to the call expression (`"g(42)"`), a nested
call argument maps to the inner expression (`"add(1, 2)"`), `if`/`while` synthetic jumps map within
their statements, short-circuit maps to the logical expression (`"true && false"`), the synthetic unit
return is mapped in bounds, a UTF-8 string literal maps by byte offsets and resolves line/column, the
map is deterministic, and the source identity is the logical name without leaking into the bytecode.
All earlier tests are preserved. Serialized-metadata tests are **not** added (no persistence contract
is authorized).

## References

`MILESTONE_0.md` §6, RFC-0002, [bytecode-encoding.md](bytecode-encoding.md),
[bytecode-verification.md](bytecode-verification.md), [lowering-and-registers.md](lowering-and-registers.md),
`pura-span`.
