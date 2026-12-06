# Lowering and Register Allocation

**Status:** IMPLEMENTED (M0.3 steps 4–5, crate `pura-compile`, module `lower`): expression and
statement lowering with register allocation, **control flow (`if`/`while`), short-circuit
(`&&`/`||`), and function calls**; extended for composite types and minimal generics (bytecode v4, Alpha
A1.1–A1.3 implementation candidate, EXPERIMENTAL — see *Composite and generic lowering* below). Encoding (step 6) and the verifier (step 7) are separate; the VM
is M0.4. Spec: `MILESTONE_0.md` §7.

## Objective

Translate the resolved AST + semantic model + evaluated constants into the bytecode model,
allocating the registers each function uses. **Register allocation is the compiler's
responsibility**, not the semantic model's.

## What lowers now

- **Expressions:** literals (interned into the constant pool), name reads (parameter/local →
  register; constant → `LoadConst` of its evaluated value), unary (`NegInt`/`NegFloat`/`Not`),
  binary arithmetic (`IntArith`/`FloatArith`), comparisons (`IntCmp`/`FloatCmp`), equality
  (`IntCmp`/`FloatCmp`/`BoolEq`/`StrEq`). Opcodes are selected by the operand type from the semantic
  model — no re-inference.
- **Straight-line statements:** `let`/`var` (allocate a register, lower the initializer, `Move` into
  it), `const` (no register — a compile-time value loaded on use), assignment (`Move` into the
  variable's register), `return` (lower the value, `Return`), expression statements. A `Unit`
  function that falls off the end gets a trailing `Return { None }`.

## Composite and generic lowering (bytecode v4)

Lowering reads the resolved semantic model only; it never re-infers types.

- **Comparison opcodes** are chosen from the operand type: `IntCmp`/`FloatCmp` for numbers, `BoolEq`/`StrEq` for
  `Bool`/`String` equality, `ValueCmp` for `String` ordering and for ordering on a `Comparable` type parameter,
  `CompositeEq` for equality on a concrete record, enum or generic instance, and `ValueEq` for equality on a type
  parameter or an open application.
- **Type identities are deterministic.** Type definitions are emitted as non-generic records, non-generic enums,
  generic records, generic enums (each group in declaration order); generic definitions carry their capability
  bounds and open field/payload types. The instance table lists the trivial `App(d, [])` of every non-generic
  definition, then the semantic model's concrete generic instances in interning order (every argument refers to
  an earlier entry); the verifier's closure adds any other instance a program can reach. Functions are emitted
  non-generic first (in `FuncId` order), then each generic function exactly once.
- **Shared generic bodies.** A generic function is lowered once, with its bounds, its open signature and its own
  open-type table; there is no per-instantiation copy and no erasure. A generic call carries its resolved type
  arguments in the caller's scope.
- **Constructions** of a closed type use `TypeRef::Instance`; constructions of an open application inside a
  generic body use `TypeRef::Open` (an entry of the function's open-type table). Field access and mutation use
  `GetField`/`SetField` (copy-on-write).
- **`match`** lowers to `GetTag`, comparison/branch chains and `GetPayload`; on a concrete generic enum instance the
  payload types are substituted from the model. `match` on an open application is rejected earlier by semantic
  analysis.
- **Type-expression node budget.** The bytecode `TypeExpr` has no instance-reference form, so a closed type the
  semantic model shares as a DAG is serialized as a tree. Lowering computes each type's expanded node count
  (once per instance, memoized for open applications, saturating arithmetic) and charges it against the
  module's node budget (65,536, the decoder's unit) **before** building it; a program that would exceed it is
  rejected with one `semantic:E0031` instead of being materialized.
- Anything outside this subset fails closed with an internal-consistency diagnostic (`semantic:E0026`) rather
  than being lowered incorrectly. Determinism is checked by byte-identical recompilation of every pipeline
  fixture.

## Register allocation (strategy `[EI]`)

A naive, frame-relative allocator:

- Registers `[0, num_locals)` hold **parameters and live local bindings**. Parameters occupy
  `0..arity`; each `let`/`var` allocates the next register.
- **Temporaries** are allocated above the locals and **reset after each statement**, so they do not
  accumulate across statements. Within one statement they stack up to the expression's size (bounded
  by the syntax-depth limit).
- `num_registers` is the high-water mark — the register-window size the VM will reserve per frame.
- Liveness-based reuse / coloring is a **future optimization `[OF]`**; constants are deduplicated by
  the pool, not by the allocator.

A `Move` **copies** a value; it is **not** an ownership transfer (the runtime adjusts reference
counts for heap values — M0.4).

## Control flow and calls (step 5)

- **`if`/`while`** lower with `JumpIfFalse`/`Jump` and **backpatching**: a forward jump is emitted
  with a placeholder target and patched once the target index is known; a `while` emits a back edge
  to the loop head. All targets are instruction indices within the same function.
- **Short-circuit `&&`/`||`** lower with an **effective** conditional branch: the right operand is
  evaluated only on the path where it is needed, left to right. `a && b` = if `a` then `b` else
  `false`; `a || b` = if `a` then `true` else `b`.
- **Calls** use the **calling convention**: arguments are evaluated left to right into consecutive
  registers `[base, base + argc)` and the result is written to `base`. Argument evaluation (including
  a nested call) uses registers **above** the argument block, so an already-filled argument slot is
  never clobbered — nested calls preserve their outer arguments. The callee identity comes from the
  semantic model's `call_target` (**`Call`** for a Pura function via `FuncIdx`, **`CallNative`** for
  a native via `NativeIdx`); recursion and forward references resolve through the model with **no**
  re-resolution. Register scopes are per frame; blocks free their locals on exit.
- **No silent incomplete module.** Every valid M0 program lowers completely. A lowering failure
  (not expected for a semantically valid program) is reported explicitly as `semantic:E0026`, never
  by silently omitting a function.

Lowering is **deterministic**: identical source lowers to identical bytecode (same instructions and
register count).

## Data structures

- `lower_module(program, model, const_values) -> LowerResult { module: BytecodeModule, lowered_all }`.
- The lowerer holds `reg_of: SymbolId → Reg`, the locals/temp counters, the high-water mark, and the
  instruction buffer; it interns constants into the module's `ConstPool`.

## Invariants

- Opcodes are chosen from the semantic model's types; the compiler never re-resolves or re-infers.
- Parameters occupy the leading registers; `num_registers` covers all locals and temporaries.
- A `const` never occupies a register; it is loaded from the pool at each use.
- `Move` is a copy, not an ownership transfer.

## Testing

`pura-compile::lower` tests: arithmetic binding, parameters in leading registers + returned value,
global-const load from the pool, typed comparison/string/bool-equality opcode selection,
`var` reassignment `Move`s, register-window counts locals; `if`/`else` jump resolution, `while` back
edge, short-circuit conditional branch, Pura `Call` by `FuncIdx` (forward reference), native
`CallNative` distinguished from `Call`, recursive self-call, nested-call argument-slot preservation,
determinism, and a whole program (recursion + loop + calls) lowering with no diagnostics.

## Complementary review (2026-11-27)

A directed structural review (no auxiliary VM/interpreter) verified the control-flow and call
contracts. Findings:

- **Defect fixed:** an `if`/`else` whose then-branch ends in `return` used to emit a dead "skip
  else" `Jump` whose backpatched target could be **one-past-the-end** (an invalid target). The jump
  is now emitted only when the then-branch can fall through; when both branches return there is no
  dead jump and no out-of-range target. Regression: `if_else_both_return_has_no_dead_jump`,
  `all_jump_targets_are_in_range`.
- **Controlled limit added:** a call with more than `u16::MAX` arguments is rejected with a
  controlled diagnostic (`semantic:E0026`) instead of a silent `argc` truncation (`KL-0010`).
- **Structurally demonstrated (tests):** `num_registers` exceeds the largest register used;
  temporaries never clobber parameters and are reused across statements; argument blocks of nested
  calls are disjoint; `FuncIdx` matches the callee's position; direct and indirect recursion and
  forward references resolve; short-circuit right operands are guarded by a branch that skips them;
  all jump targets are in range; `if` with/without `else`, early returns, and the implicit `Unit`
  return; whole-module determinism (functions, constant pool, code, registers).
- **Depends on execution (M0.4) / the verifier (step 7)** — tracked as a pending work item: the actual
  non-execution of a short-circuited right operand, the absence of uninitialized-register reads on
  every path, the preservation of live values across branches/backedges, and the absence of invalid
  fallthrough. The review validated the generated **paths** structurally; runtime confirmation is
  future work.

## Closures

Each closure literal becomes a closure-body function, numbered after every top-level function in the order the
literals are met (an index is reserved before the literal's body, and the literals nested in it, are lowered). The
body is lowered by its own lowerer: its parameters take the first registers, each captured binding is read from its
capture slot (`GetCapture`) into a local on entry, and its own name, if any, is bound to the called instance
(`LoadSelf`). At the literal, `MakeClosure` copies the registers holding the captured bindings, in slot order.

## References

`MILESTONE_0.md` §7, [bytecode-instruction-set.md](bytecode-instruction-set.md),
[ast-and-semantic-model.md](ast-and-semantic-model.md),
[constant-evaluation.md](constant-evaluation.md).
