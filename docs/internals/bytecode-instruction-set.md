# Bytecode Instruction Set and Model

**Status:** IMPLEMENTED (M0; extended through bytecode **v12**, unchanged in **v13** (which adds the imports section, `bytecode-encoding.md`) — composite and generic opcodes, function values,
cleanup and native resources, overlapping call windows, collections and weak references, open upvalues, register-operand
collection key operations, map match and the typed map index write; EXPERIMENTAL) — the in-memory **model, instruction set, and constant pool**
(M0.3 step 2, crate `pura-bytecode`); **encoding/decoding** (step 6), the **verifier** (step 7),
**source mapping** (step 8), and **execution** (the register VM, M0.4) are all implemented.
Spec: `MILESTONE_0.md` §7, RFC-0002.

## Objective

Define *what a compiled module is*: a versioned format identity, a deduplicated constant pool, and a
register-based instruction set — independently of how modules are produced, encoded, verified, or
executed. The crate has **no frontend dependency** (only `std` and the dependency-free native catalog
`pura-natives`), so `pura-vm` consumes it without the lexer/parser/sema (MILESTONE_0 §12).

## Format identity (NORMATIVE)

- `MAGIC = b"PURb"`, `BYTECODE_FORMAT_VERSION` (`1` at M0; `12` currently, the only version accepted: a module
  headed by any other version, 1–11 included, is refused with `UnsupportedVersion` — see
  [bytecode-encoding.md](bytecode-encoding.md)).
- The **format version** is distinct from the **language version**, the **edition**, and the
  **compiler version**. The same language version may emit different format versions over time; a
  verifier (step 7) rejects an incompatible format version.

## Register and frame model (NORMATIVE)

- Registers (`Reg`) are **frame-relative**. Register count per function (`num_registers`) is set by
  **register allocation in the compiler** (step 4), not by this model.
- Calling convention (`Call`/`CallNative`): arguments occupy consecutive registers
  `[base, base + argc)`; the result is written to `dst`.
- **Overlapping call windows (since format v7).** For `Call` and `CallIndirect` the callee's register window begins at the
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
| `IntBits { op, dst, a, b }` | `Int` `& \| ^ << >> >>>` (format 13) | shift count outside `0..=63` → controlled panic; `~a` lowers to `a ^ -1` |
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

### Collection key operation (format v10, EXPERIMENTAL)

Format 10 is format 9 plus one instruction. Each format from 9 to 12 adds instructions to the previous one and leaves
every existing encoding unchanged. Format 13 adds `IntBits` and the sections described in the encoding page; a decoder
accepts only the current format (13), never an earlier one.

| Opcode | Instruction | Semantics |
|---|---|---|
| 52 | `CollKey op, dst, coll, key` | `dst :=` the result of the collection member `op` (wire byte `0` `Map.contains_key`, `1` `Set.contains`, `2` `Set.insert`, `3` `Set.remove`, `4` `List.push` (since format 11); any other byte is a decode error) applied to the collection in `coll` with the key in `key` (for `List.push`, the pushed value), both read directly from their registers; the operand registers are left unchanged except when `dst` names one of them (see **Destination and aliasing** below: that operand is then replaced by the result write). The result is a `Bool`, or `Unit` for `List.push`. The operation is the catalog member's: the same key equality, hashing and ordering, the same key-work and table-work metering charged before the work, the same errors (and `Set.insert`/`Set.remove`/`List.push` the same mutation). One base step, as the `CallNativeT` it replaces, without the native call's argument-window steps. **Destination and aliasing:** when `dst` is neither `coll` nor `key`, its previous content is released before the member operation (`dst` is set to `false` first), the point where the generic form released it by copying the receiver into its window base, which is the register `dst` names; when `dst` is `coll` (as the compiler places a temporary receiver) or `key` (hand-written bytecode only; the compiler places the key in the register above `dst`), that operand is read by the operation and released by the result write after it. The result is written only when the operation succeeds. After a refusal `dst` holds `false` (or the operand it aliases), and no program code observes it: a resource-limit or integrity termination runs no further code, and a controlled panic (a key-work refusal) releases every register of the frame before any cleanup runs. |

The compiler emits `CollKey` only for a proven case: the receiver's static type is a closed `Map<Int, _>` or
`Set<Int>` with an `Int` key, or a closed `List<E>` whose element type `E` is the inline scalar `Int`, `Float` or `Bool`
with a pushed value of type `E`; and the key (or pushed value) is an expression made only of literals, names and
unary/binary operators (it can call nothing, so nothing can reassign the receiver between the key's evaluation and the
operation). Every other case keeps the generic `CallNativeT`. A local receiver is read in place; a temporary receiver
is placed in the result register, as the generic form places it.

### Map match (format v11, EXPERIMENTAL)

| Opcode | Instruction | Semantics |
|---|---|---|
| 53 | `MapMatch op, map, key, dst, val, none` | `match map.get(key)` (`op` wire byte `0`) or `match map.remove(key)` (`1`; any other byte is a decode error) with an `Option` scrutinee that is never built. The operation is the catalog member's (`Map.get` / `Map.remove`): the same key equality, hashing, key-work and table-work metering charged before the work, the same removal and errors; the admission of the `Option` object the member would allocate is still checked (the same refusals under the same limits), but no object is built. If the key is present, its value is written to `dst` (when present) and execution falls through; otherwise nothing is written and execution continues at `none`. `val` is the map's value type, an inline scalar (`Unit`, `Bool`, `Int` or `Float`; any other is a decode error). `map` and `key` are left unchanged; `dst` differs from both. |

The compiler emits `MapMatch` only for `match recv.get(key) { … }` / `match recv.remove(key) { … }` resolved to the
catalog members, where `recv` is a local register (not a capture, cell, constant or function value) whose static type
is a closed `Map<K, V>` with `V` an inline scalar, the key can call nothing and creates no heap temporary, and the match
has exactly a `Some(p)` arm (`p` a name or `_`) and a `None` arm (or `_` after the `Some` arm). Every other match keeps
the generic lowering.

### Typed map index write (format v12, EXPERIMENTAL)

| Opcode | Instruction | Semantics |
|---|---|---|
| 54 | `MapSetInt map, key, src, val` | `map[key] := src` on a `Map<Int, V>` whose value type is the inline scalar `val` (`Unit`, `Bool`, `Int` or `Float`; any other is a decode error): exactly the map case of `IndexSet` (the same key equality, hashing, key-work and table-work metering, insertion order, replacement in place, accounting and errors). No register is written. |

The compiler emits `MapSetInt` for an index assignment whose receiver's static type is a closed `Map<Int, V>` with `V`
an inline scalar; every other index assignment keeps `IndexSet`. The verifier requires `map` to hold exactly
`Map<Int, val>`, `key` an `Int` and `src` a `val`.

### Integer bit operation (format 13, EXPERIMENTAL)

| Opcode | Instruction | Semantics |
|---|---|---|
| 55 | `IntBits op, dst, a, b` | `dst := a op b` on `Int` (two's complement): `&`, `\|`, `^` never fail; `<<` discards the bits shifted out (no overflow check), `>>` replicates the sign bit, `>>>` shifts in zeros. A shift count `b` outside `0..=63` is a controlled panic (`VmError::ShiftCount`), never masked; `dst` is written only on success. One step. |

One opcode with a sub-operation byte (as `CollKey`), not six. The bitwise complement has no opcode: `~a` is lowered to
`IntBits Xor a, k` with `k` a register holding the constant `-1`. The semantics are `pura_bytecode::ops::int_bits`, the
function constant evaluation also uses, so a folded `const` and the executed instruction agree on every result and
refusal. The verifier requires `a` and `b` to be `Int` and types `dst` as `Int`. The VM runs it in its own arm of the
simple-instruction loop, like `IntArith` (`vm-runtime.md`); this is an internal execution choice, not part of the
format.

### Open upvalues (format v9, EXPERIMENTAL)

| Opcode | Instruction | Semantics |
|---|---|---|
| 48 | `UpvalOpen dst, src, ty` | `dst :=` the frame's upvalue (a cell-kind internal reference) for its register `src`, element type `ty` (function-free): the existing open one, else a new one. While open it designates the register itself: the declaring function keeps using `src` directly and the closures holding the upvalue read and write the same variable. One step. |
| 49 | `UpvalClose reg` | Closes the frame's open upvalue for `reg`, if any: its content becomes a copy of the register's value, detached from it (the end of one execution of the binding — emitted at a captured `var` declaration inside a loop). One step. |
| 50 | `GetUpval dst, idx` | `dst :=` a copy of the content of the upvalue in cell slot `idx` of the active closure (the declaring register while open). One step. |
| 51 | `SetUpval idx, src` | Replaces the content of the upvalue in cell slot `idx` with a copy of `src` (exactly the slot's element type). One step. |

A frame's open upvalues are closed before its registers are released, by every exit: the general return (a function
containing `UpvalOpen` never takes the integrated or lean return), the unwinding's frame release, and the run's
teardown. The compiler gives every captured `var` a dedicated register below every call window and emits the cell forms
(`CellNew`/`CellGet`/`CellSet`) no longer; they remain in the instruction set.

### Collections and weak references (format v8)

Three collection value kinds and a weak reference are added. `List<E>`, `Map<K, V>` and `Set<T>` are heap objects
(reference types: a `Move` shares the object); `Weak<C>` (`C` a list, map or set type) is a non-owning reference to
one. A collection type appears as a `TypeExpr::Coll` (open) or a closed-table collection entry; its constructor fixes
its argument count. Collection values carry **no runtime type identity**: every operand's exact type is established by
the verifier, and the VM reads only the object's kind. In metered execution each instruction charges its base step,
and the work it does beyond that is charged before it is done (see [vm-runtime.md](vm-runtime.md)).

| Opcode | Instruction | Semantics |
|---|---|---|
| 38 | `CollNew dst, ty, reserve` | `dst :=` a new, **empty** list, map or set of the type `ty` (a `TypeRef` naming a list, map or set type), whose storage for `reserve` entries is admitted and allocated before anything else. A literal is lowered as `CollNew` followed by its elements, so a construction that would exceed a limit is refused before any element expression runs. |
| 39 | `CollExtend coll, base, count` | Inserts the register window starting at `base` into the collection in `coll`. The window is `count` registers for a list or set and `2·count` for a map (key, value interleaved, key first); `count ≥ 1`. The entries are applied **in order, each as one independent insertion** with its own base step, work charges and key-work budget, so the outcome does not depend on how a literal is split into instructions. Within the capacity admitted by `CollNew` an entry never grows the storage (every entry of a literal was admitted by its `CollNew`). The verifier accepts any collection of the right type (also one that was read, iterated, shared or passed as an argument), so an entry past the admitted capacity (hand-written bytecode only) is an ordinary insertion — as `List.push` for a list, with growth or compaction for a map or set — never an integrity fault. A map keeps the first position of a repeated key and takes the later value; a set keeps the first of equal elements. An entry with a new key or element is a structural change (an iteration of the collection fails at its next `IterNext`); a repeated map key (its value replaced in place) and a repeated set element (nothing changes) are not, so an iteration continues. **The instruction is not atomic:** a refused entry leaves the collection as it was before that entry, the entries before it stay applied and the entries after it do not run. Nothing is rolled back or refunded: the steps, work units and key work charged for the earlier entries and for the refused one stay charged. A key-work refusal (map or set) is a controlled panic, so cleanups run by the unwinding can observe the entries already inserted, through a reference to the collection taken before the extension (compiled code never holds one for a literal under construction); every other refusal (step budget, heap bytes, allocator, element cap) is a resource-limit termination after which no program code runs. An insertion past the admitted capacity allocates no object. The window registers keep their values. |
| 40 | `IndexGet dst, coll, key` | `dst := coll[key]`: a list element (`key: Int`; outside `0 ≤ key < len` is the runtime error `IndexOutOfBounds`) or a map value (an absent key is `KeyNotFound`). Not defined for a set or weak reference. |
| 41 | `IndexSet coll, key, src` | `coll[key] := src`: replaces a list element in range (not structural; out of range is `IndexOutOfBounds`), or inserts or replaces a map entry (structural only when the key is new). Not defined for a set or weak reference. |
| 42 | `Len dst, coll` | `dst :=` the number of entries of a list, map or set, as an `Int`. |
| 43 | `IterInit state, coll, mode` | Starts an iteration over `coll` and writes the **hidden iteration state** — the three registers `[state, state + 3)`: a new reference to the collection, the position (with the mode), and a snapshot of the collection's structural generation. `mode` is `Elements` (list or set), `Enumerate` (list: index and element), `Keys`, `Values` or `Entries` (map: key and value). The state registers can be read only by `IterNext`. |
| 44 | `IterNext state, dst, dst2, exit` | Advances the iteration held in `state`. It has **two successor edges**: if an entry remains, it writes the yielded value into `dst` (and, for `Enumerate`/`Entries`, the second value into `dst2`, present exactly for those modes), updates the position and falls through; at the end it writes `Unit` over the three state registers — releasing the hidden reference — and jumps to `exit`. A structural change of the collection since `IterInit` is the runtime error `CollectionModifiedDuringIteration`. The destinations lie outside the state window and differ from each other. |
| 45 | `MakeWeak dst, src` | `dst :=` a weak reference to the list, map or set in `src`. It owns no reference count and keeps nothing alive. |
| 46 | `Upgrade dst, src, ty` | `dst := Some(c)` if the weak reference in `src` still names a live collection `c` (a new strong reference), else `None`. `ty` names the result type, which must be the module's intrinsic `Option` applied to the weak reference's target type. |
| 47 | `CallNativeT native, base, argc, dst, ret` | Calls a generic native whose return type depends on its argument types: as `CallNative` (arguments in `[base, base + argc)`, result in `dst`, no frame pushed, no caller register invalidated), with `ret` declaring the return type at this site. The declaration is checked by the verifier against the native's parametric signature, never trusted. A native with a parametric signature can be called only by `CallNativeT`. |

The collection members that are not instructions are **20 generic natives** appended to the native catalog after its
other entries, in this order: `List.push`, `List.remove`, `List.get`, `List.is_empty`, `List.clear`, `List.clone`,
`Map.get`, `Map.insert`, `Map.remove`, `Map.contains_key`, `Map.is_empty`, `Map.clear`, `Map.clone`, `Set.insert`,
`Set.remove`, `Set.contains`, `Set.from`, `Set.is_empty`, `Set.clear`, `Set.clone`. Each has a parametric signature and
is called through `CallNativeT`. `len` is the `Len` instruction, `upgrade` is `Upgrade`, and indexing is
`IndexGet`/`IndexSet`.

## Module model

- `BytecodeModule { format_version, consts: ConstPool, type_defs, instances, functions: Vec<FunctionChunk> }` —
  `type_defs` are record/enum definitions (with type parameters and their capability bounds); `instances` is
  the closed canonical type table: generic instances, function types and (format v8) collection and weak types.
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
  see [vm-runtime.md](vm-runtime.md). The VM's per-run instruction forms (the compact stream, fused sequences and
  extension entries) are built at load time from verified instructions and are **not** part of the bytecode
  format: they never change an opcode, its encoding or what the verifier accepts.

## Testing

`pura-bytecode` unit tests: format identity, constant-pool dedup (ints, exact strings, floats by
bits including `+0.0`/`-0.0` and `NaN`), float-bits round-trip, module/function shape. Negative
tests and conformance fixtures are provided by the verifier and the conformance suite (steps 7/9).

## References

`MILESTONE_0.md` §7/§9, RFC-0002, RFC-0019, [compilation-pipeline.md](compilation-pipeline.md).
