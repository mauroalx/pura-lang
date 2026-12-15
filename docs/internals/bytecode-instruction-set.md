# Bytecode Instruction Set and Model

**Status:** IMPLEMENTED (M0; extended through bytecode **v4** — composite and generic opcodes, Alpha A1.1–A1.3
implementation candidate, EXPERIMENTAL) — the in-memory **model, instruction set, and constant pool**
(M0.3 step 2, crate `pura-bytecode`); **encoding/decoding** (step 6), the **verifier** (step 7),
**source mapping** (step 8), and **execution** (the register VM, M0.4) are all implemented.
Spec: `MILESTONE_0.md` §7, RFC-0002.

## Objective

Define *what a compiled module is*: a versioned format identity, a deduplicated constant pool, and a
register-based instruction set — independently of how modules are produced, encoded, verified, or
executed. The crate has **no frontend dependency** (only `std`), so the future `pura-vm` consumes it
without the lexer/parser/sema (MILESTONE_0 §12).

## Format identity (NORMATIVE)

- `MAGIC = b"PURb"`, `BYTECODE_FORMAT_VERSION` (`1` at M0; `6` currently — see
  [bytecode-encoding.md](bytecode-encoding.md)).
- The **format version** is distinct from the **language version**, the **edition**, and the
  **compiler version**. The same language version may emit different format versions over time; a
  verifier (step 7) rejects an incompatible format version.

## Register and frame model (NORMATIVE)

- Registers (`Reg`) are **frame-relative**. Register count per function (`num_registers`) is set by
  **register allocation in the compiler** (step 4), not by this model.
- Calling convention (`Call`/`CallNative`): arguments occupy consecutive registers
  `[base, base + argc)`; the result is written to `dst`.
- **Overlapping call windows (format v7).** For `Call` and `CallIndirect` the callee's register window begins at the
  caller's register `base`: the callee's parameter `i` *is* caller register `base + i` (arguments are passed in place,
  not copied). After the call returns, every caller register `r >= base` is **invalidated** — its value is gone — except
  the call's result register (`dst` for `Call`, `base` for `CallIndirect`), until `r` is written again. Registers
  below `base` are untouched. A read of an invalidated register is rejected by the verifier
  (`ReadAfterCallWindow`). `CallNative` pushes no frame and invalidates nothing. The result register may lie inside or
  below the window. Format v6 (where arguments were copied and the caller's window survived the call) is rejected
  (`UnsupportedVersion`), never reinterpreted.
- **`Move` is a copy, not an ownership transfer.** For a reference-counted value the runtime
  adjusts counts (M0.4); the source stays valid.

## Constant pool (NORMATIVE)

`ConstPool` interns `Const::{Int, Float, Str, Bool, Unit}` and deduplicates by **exact** equality:

- `Int` by value; `Str` by exact UTF-8 content (no normalization); `Bool`/`Unit` trivially.
- `Float` by **bit pattern** (`FloatBits(u64)`), **not** numeric value — so `+0.0` and `-0.0` are
  distinct constants and `NaN` bit patterns are preserved. This is the approved contract (using
  `f64` equality would wrongly merge `+0.0`/`-0.0` and never merge `NaN`).
- The pool holds the **serialized** constant form; the runtime value representation and its
  reference counting (String) are a separate concern (M0.4).

## Instruction set (INITIAL STRATEGY `[EI]`)

Operators that reduce to existing instructions get **no** dedicated opcode (e.g. `&&`/`||`
short-circuit lowers to `JumpIfFalse` + `Jump`). Integer and float arithmetic are **distinct**
because their semantics differ (checked overflow vs. IEEE-754), not for convenience. Each variant
documents its operands, register effects, preconditions, and possible failures.

| Instruction | Meaning | Notes |
|-------------|---------|-------|
| `LoadConst { dst, k }` | `dst := consts[k]` | any constant (incl. Bool/Unit) |
| `Move { dst, src }` | `dst := src` | copy, not ownership transfer |
| `IntArith { op, dst, a, b }` | `Int` `+ - * / %` | checked: overflow / `/0` → controlled panic |
| `FloatArith { op, dst, a, b }` | `Float` `+ - * / %` | IEEE-754 |
| `NegInt`/`NegFloat { dst, a }` | unary `-` | `NegInt` checked (`-i64::MIN`) |
| `Not { dst, a }` | `Bool` `!` | |
| `IntCmp`/`FloatCmp { op, dst, a, b }` | numeric `< <= > >= == !=` → Bool | NaN per IEEE-754 |
| `BoolEq`/`StrEq { ne, dst, a, b }` | `== / !=` on Bool / String | String by exact content |
| `Jump { target }` | unconditional | target = instruction index |
| `JumpIfFalse { cond, target }` | branch if `cond` false | lowers `if`/`while`/short-circuit |
| `Call { func, base, argc, dst, targs }` | call Pura function | calling convention above; `targs` are the callee's type arguments in the caller's scope (`0` for a non-generic callee) |
| `CallNative { native, base, argc, dst }` | generic native call (RFC-0019) | native resolved at runtime; no Rust pointers in bytecode |
| `Return { src }` | return value or `Unit` | |
| `NewRecord { dst, ty, field_regs }` | construct a record | `ty` is a `TypeRef`: `Instance(i)` (closed instance-table id) or `Open(e)` (entry of the function's open-type table, resolved in the activation's type environment) |
| `GetField { dst, src, field_idx }` / `SetField { target, field_idx, value }` | read / write a record field | `SetField` is copy-on-write (other bindings are unaffected) |
| `NewEnum { dst, ty, variant, arg_regs }` | construct an enum value | `ty` as for `NewRecord` |
| `GetTag { dst, src }` / `GetPayload { … }` / `MatchDispatch { … }` | enum variant tag, payload extraction, match dispatch | payload extraction from the wrong variant is rejected at run time |
| `CompositeEq { ne, dst, a, b }` | structural `==`/`!=` on records and enums | resource-bounded; same static type required |
| `ValueEq { ne, dst, a, b }` | value-polymorphic `==`/`!=` (type parameters, open applications) | structural, IEEE `NaN != NaN`; operand type must be Equatable |
| `ValueCmp { op, dst, a, b }` | value-polymorphic ordering | `Int` signed, `Float` IEEE (ordered comparisons with `NaN` are false), `String` by Unicode scalar; operand type must be Comparable |

### Functions and closures (format v5)

| Opcode | Instruction | Semantics |
|---|---|---|
| 26 | `MakeFunc dst, func, targs` | The plain function value of plain function `func` under the type arguments (resolved in the current environment). Identity: (`func`, canonical type arguments); type: the function's signature under them. |
| 27 | `MakeClosure dst, func, targs, caps` | A new closure instance of closure body `func`, capturing a copy of each `caps` register in slot order. Every execution allocates a distinct instance, also without captures; identity is that allocation. Costs `1 + n_caps + n_targs` steps, charged before the instance is built. Generic closure bodies are rejected in this build. |
| 28 | `CallIndirect base, argc, callee` | Calls the function value in `callee` with the arguments in `[base, base + argc)`; the result lands in `base`. |
| 29 | `GetCapture dst, idx` | A copy of value slot `idx` of the active closure instance (closure bodies only). |
| 30–32 | `CellNew dst, src, ty`, `CellGet dst, cell`, `CellSet cell, src` | Cells for captured mutable bindings: a new cell holding a copy of `src` (its element type `ty` must be function-free), a copy of a cell's content, a new content of exactly the element type. One step each. A cell is an internal reference: it may only be moved, read or written by these instructions, and captured by a cell slot; every other use is rejected (`CellMisuse`). Generic functions may not use cells yet. |
| 33 | `LoadSelf dst` | The active callee: in a plain function, its own plain function value; in a closure body, the closure instance that was called. It is held by the frame, never stored in a heap object. |

### Cleanup, errors and native resources (format v6)

Two value types are added. `Error` is an immutable error value (a message, stored secondary errors and a count of
omitted ones); it is `Printable` and nothing else. A **handle** `Handle(t)` is an opaque reference to a native
resource of the catalog's handle type `t` (a table slot and a generation); it has no capability and can only live
in registers. Each frame owns a stack of **cleanup entries**; an entry is either a closure instance (built inside
the entry, never in a register) or the disposal of a handle by its type's disposer native.

| Opcode | Instruction | Semantics |
|---|---|---|
| 34 | `CleanupPushClosure func, targs, caps` | Registers an entry holding a new closure instance of the zero-parameter closure body `func` (built exactly as by `MakeClosure`). The body returns `Unit` (infallible entry) or `Result<Unit, Error>` (fallible entry). The live-entry limit is checked before the instance is built. |
| 35 | `CleanupPushDispose handle, ty` | Registers an entry that disposes the handle in `handle` (which must be a `Handle(ty)`) through the disposer of handle type `ty`; the entry is fallible exactly when that disposer is. |
| 36 | `CleanupRun dst, ctx` | Removes the frame's most recent entry, then runs it; `dst` receives `Unit` or the entry's `Result<Unit, Error>`. `ctx`, when present, is an `Error` register recorded as context if the cleanup itself fails. |
| 37 | `ErrAppend dst, primary, secondary` | A new `Error`: `primary` with `secondary` appended as its next secondary. An append beyond the secondaries or weight limit is counted as omitted, never silently dropped. Costs `1 + s` steps (`s` = the secondaries copied), charged before the allocation. |

Type definitions may be marked as the intrinsic `Option` or `Result`: natives whose contract returns `Option`/`Result`
are resolved against the marked definitions of the module being verified.

## Module model

- `BytecodeModule { format_version, consts: ConstPool, type_defs, instances, functions: Vec<FunctionChunk> }` —
  `type_defs` are record/enum definitions (with type parameters and their capability bounds); `instances` is
  the closed canonical instance table.
- `FunctionChunk { name, arity, num_registers, generic_params, params_ty, ret_ty, type_exprs, code: Vec<Instr> }`
  — the signature is authoritative; `type_exprs` is the function's open-type table.

## Invariants

- The format identity is versioned and distinct from language/edition/compiler versions.
- Constant dedup is exact; `+0.0` ≠ `-0.0`; `NaN` bits preserved; strings are exact UTF-8.
- `Move` never transfers ownership; registers are frame-relative.
- No Rust pointers/addresses are stored for native functions.

## Downstream steps (implemented — see their own documents)

- **Encoding/decoding** (step 6): byte layout, endianness, section limits, validation **before**
  allocation; Rust structs/enums are **not** serialized directly — see
  [bytecode-encoding.md](bytecode-encoding.md).
- **Verifier** (step 7): rejects unknown opcodes, truncated instructions, out-of-range indices,
  invalid jumps, uninitialized registers, arity mismatch, invalid control flow, incompatible
  version; invalid bytecode never causes UB, an uncontrolled Rust panic, or uncontrolled
  allocation. A verified module is **not** a full sandbox — see
  [bytecode-verification.md](bytecode-verification.md).
- **Source mapping** (step 8): instruction → span; distinguishes synthetic (lowering-produced)
  instructions — see [source-mapping.md](source-mapping.md).
- **Execution** (M0.4): the register VM, value representation, reference counting, native binding —
  see [vm-runtime.md](vm-runtime.md).

## Testing

`pura-bytecode` unit tests: format identity, constant-pool dedup (ints, exact strings, floats by
bits including `+0.0`/`-0.0` and `NaN`), float-bits round-trip, module/function shape. Negative
tests and conformance fixtures are provided by the verifier and the conformance suite (steps 7/9).

## References

`MILESTONE_0.md` §7/§9, RFC-0002, RFC-0019, [compilation-pipeline.md](compilation-pipeline.md).
