# Bytecode Verification

**Status:** IMPLEMENTED (M0.3 step 7; extended for bytecode format **v4** — authoritative signatures,
composite types and generics, Alpha A1.0–A1.3 implementation candidate, EXPERIMENTAL). Crate: `pura-bytecode`
(module `verify`). **Execution** is the VM (M0.4, IMPLEMENTED). Spec: `MILESTONE_0.md` §7/§11, RFC-0002.
The only accepted format is v13; v1–v12 are rejected by the decoder (`UnsupportedVersion`).

## Objective

Decide whether a [`BytecodeModule`](bytecode-instruction-set.md) is **structurally sound and safe to
hand to an executor**, **without running it**. The verifier operates on a `BytecodeModule` from **any
source** — the decoder, the compiler, or direct programmatic construction — and never assumes the
module came through [`decode`](bytecode-encoding.md). `pura-bytecode` stays `std`-only, with **no
frontend dependency** (MILESTONE_0 §12).

## Entry point

```
verify(module: &BytecodeModule, natives: &NativeRegistry) -> Result<Verified<'_>, VerifyError>
```

- `NativeRegistry` is **injected**: it maps each `NativeIdx` to a `NativeSig { arity, ret }`. The
  verifier validates `CallNative` against it **without** knowing any native's name or implementation
  (no per-name logic, no frontend coupling). `NativeArity` is `Fixed(n)` or `AtLeast(min)` so the
  variadic `print` (MILESTONE_0 §9.1) is expressible.
- On success it returns a **`Verified<'a>` witness** that borrows the module immutably (see
  *Execution boundary*), plus the list of `VmObligation`s the runtime must still discharge.
- On failure it returns a typed `VerifyError` (`Display` + `Error`); verification **never panics**.

## What is verified (four concerns)

### 1. Structural validity — every instruction, including unreachable ones
Constant / function / native indices in range (reusing the **shared** `const_in_range` /
`func_in_range` / `offset_in_range` predicates, so decoder and verifier never diverge); every register
operand within `[0, num_registers)`; call argument windows `[base, base + argc)` checked with
**64-bit arithmetic** so `base + argc` cannot wrap and must fit the frame; call **arity** against the
callee's `arity` (for `Call`) or the registry contract (for `CallNative`). These apply to *all*
instructions — an unreachable instruction with a bad index is still rejected.

### 2. Control-flow analysis
A minimal CFG per function: entry = instruction 0; successors are `Return` → none, `Jump` → target,
`JumpIfFalse` → {fallthrough, target}, everything else → fallthrough. BFS reachability marks live
instructions. A reachable, non-terminator instruction whose fallthrough would leave the code
(`successor == code_len`) is an **`InvalidFallthrough`** error. Jumps, joins, and **backedges/loops**
are represented; an **infinite-but-valid loop is accepted** — the verifier does **not** prove
termination and must not reject a program merely for not terminating.

### 3. Definite register initialization (the core safety guarantee)
A conservative, **fixpoint "must" dataflow**. The entry state initializes parameters `[0, arity)` with
the types declared in the function's signature (authoritative since format v2; in a generic function a
parameter may have an abstract type `Param(k)` or an open application) and leaves the rest uninitialized. The transfer
function marks an instruction's destination initialized with its result type. At control-flow joins
the states are combined by **intersection** (`meet`): a register is initialized only if initialized on
**every** incoming path. A parameter register is initialized on every path, so a join meets its values: the body's
last write on each path, or the declared type on a path that never wrote it. Backedges are handled by iterating a worklist to a fixpoint (monotone meet ⇒
convergence). After convergence, a final pass checks that every reachable instruction reads only
registers initialized on all paths reaching it; otherwise **`UseOfUninitializedRegister`**. An
uninitialized register is **not** `Unit`, `nil`, or any language value.

### 4. Static type safety
Each register carries an abstract type in the two-point lattice `Ty(ValTy) ⊐ Unknown` ("not yet
reached in the fixpoint" is the absence of a frame, not a type). `LoadConst` gives the constant's
exact type; the typed opcodes give their result types (`IntArith` and `IntBits` → `Int`, comparisons → `Bool`, …;
`IntBits`, format 13, requires both operands `Int` like `IntArith`);
`Move` propagates its source's type. For each typed operand the verifier:

- **rejects** a statically **known-wrong** type (`TypeMismatch`), e.g. `StrEq` on `Int` registers;
- treats an **`Unknown`** operand according to the instruction's own rule. With authoritative signatures, `Unknown`
  only arises from a control-flow join of two different types. Either type may be concrete or abstract (a type
  parameter or an open application). This includes a parameter register written with another type on one path. There
  are two outcomes:
  - **Run-time validation.** The instruction accepts the operand statically and records a VM obligation:
    `VmObligation::DynamicTypeCheck`, or `CallArgumentTypes` for a call argument. The VM **must** check the runtime
    type and fails in a controlled way on a mismatch. Examples:
    - arithmetic, printing, a return or a direct-call argument of a concrete type, in a non-generic function;
    - a native-call argument that is not a handle parameter. This holds in a generic function too: the native's
      required capability is then checked at run time instead of statically. An operand whose type is still a known
      abstract type, not a join, keeps its static capability check.
  - **Static rejection.** The instruction needs a statically known type, so the module is rejected. Examples:
    - equality and ordering;
    - composite operations;
    - creating or assigning a cell;
    - a closure capture;
    - error aggregation and the cleanup error context;
    - the callee of an indirect call;
    - a call argument for a callee parameter whose type is not concrete;
    - in a generic function body, typed reads such as arithmetic, a return or a direct-call argument.

  These are examples, not a complete list.

  Neither outcome applies to handles or cells. A join that mixes a handle-bearing value with another type is rejected
  on any read. A join that mixes a cell with a non-cell cannot be read as a value. See *Errors, cleanup and native
  resources*.

No gap is left to silent assumption: definite initialization is always enforced, and every
unprovable type check becomes an explicit VM obligation, so no value can be interpreted unsafely.

## Algorithm & complexity (resource safety)

The initialization frame is a **sparse map** of only the registers written in the function **body**;
parameters are an implicit baseline (`r < arity`), resolved on lookup. Crucially, **no structure is
sized to `num_registers` or to a register-index magnitude** — a module that declares a huge
`num_registers` (possible for a directly-constructed module) therefore cannot make the verifier
allocate a huge frame. Per function with `I` instructions and `W` body-written registers
(`W ≤ I`, and `W ≪ I` in practice): structural pass `O(I)`; CFG/reachability `O(I)` (successors ≤ 2);
the fixpoint works on **basic blocks** and keeps a state only at each block's entry (`B` blocks: at most `B × W` entries,
bounded by the state budget below), processes each block on one working state, and meets block exit
states into their successors; the read/type pass rebuilds the state before each instruction by replaying its block
from the block's entry state (no state is kept per instruction). Time is
`O(I)` per pass over straight-line code and `O(B·W)` per iteration over branching code, bounded by the work budget,
**independent of `num_registers` and of how large any register index is**. All structures are **proportional to the code** (already in
memory). Checked `base + argc` uses 64-bit arithmetic. This is the verifier's own **resource safety**,
a *separate* concern from decoder **load limits** (see *Limit layers*). An explicit **verifier budget**
(max instructions / fixpoint work / retained dataflow state, with a controlled `VerifyError` on exceed) is
**implemented** as a
configurable admissibility budget; its default thresholds are **ratified provisionally for M0**
(revisable per milestone), **not** hard-coded here. All three have a **supported ceiling equal to the default**
(`MAX_SUPPORTED_TOTAL_INSTRUCTIONS` = 4,194,304, `MAX_SUPPORTED_FIXPOINT_WORK` = 67,108,864,
`MAX_SUPPORTED_STATE_ENTRIES` = 4,194,304): a configuration may lower
them, but a value above the ceiling is `VerifyError::UnsupportedLimit` before any module is examined — never clamped.
The generic and metadata budgets L3, L5, L6, L7, L9 and L10 have supported ceilings equal to their defaults too
(`MAX_SUPPORTED_DISTINCT_INSTANTIATIONS`, `MAX_SUPPORTED_TYPE_EXPR_NODES`, `MAX_SUPPORTED_FUNCTION_INSTANTIATIONS`,
`MAX_SUPPORTED_SUBSTITUTION_WORK`, `MAX_SUPPORTED_CAPABILITY_DERIVATION_WORK`, `MAX_SUPPORTED_GENERIC_METADATA_BYTES`),
checked the same way. The VM's frame-register limit is a separate, run-time admission policy: the verifier does not
restrict module validity by it.
**Two dataflow budgets, each charged before what it pays for.**

- *Work* (`max_fixpoint_work`, module-wide) bounds time: one unit per block visit, per instruction transferred (in the
  fixpoint and in the read/type pass), per edge and per worklist insertion, plus every register entry a state operation
  copies, shifts, materializes, reallocates or compares. A join is charged before it starts for materializing both
  states and walking their merge twice (once to count and compare its result, once to build it), and each parameter
  register met with its declared type on one side costs one more unit, charged before the state is replaced.
- *State storage* (`max_state_entries`, per function) bounds the storage of the dataflow states and block tables, in a
  fixed accounting unit: one register entry (16 bytes on 64-bit targets), counted by **allocated capacity**, not by the
  number of registers present.
  - **Retained**, cumulatively: first the function's block tables (per instruction a state slot, three flags and a
    worklist position, 43 bytes on 64-bit targets, charged before any of them is allocated); then the storage a block's
    working state holds when its exit state is first adopted by a successor (later adoptions share it); then every state
    a join stores, with exactly its entries. A replaced state stays counted, so the retained count is an upper bound of
    the storage retained at any moment, not a measure of what is live.
  - **Temporary**, checked on top of the retained count before it is allocated, and not added to it: a block's working
    state (what it holds, plus what the next insertion allocates while it runs, including a grown buffer that coexists
    with the old one); and, for a join, the working state not yet adopted, both states materialized, and the result
    before it is allocated (counted first, then allocated with exactly its entries: no growth and no shrinking copy).

  So the retained count plus the temporaries of the operation in progress never exceed the budget. It is an accounting
  of the dataflow states and tables, not a limit on the process's memory: allocator overhead, the module itself and the
  verifier's other structures (proportional to the code and bounded by `max_total_instructions`) are not counted, and
  the work budget is not relied on to bound memory. Measured (64-bit Linux, glibc): for the stress shapes tried
  (straight-line code, writes in decreasing register order, joins of large states with empty intersections, hundreds of
  predecessors meeting one block), the verifier's live allocation peak stayed below 16 bytes per admitted unit.

**Admission limits that follow** (default budgets): a single function of more than about 1.56 million instructions is
refused by its block tables alone; a straight-line function needs its tables plus its working state (one entry per
register it writes, with up to half again of spare capacity), so a function writing a million distinct registers is
refused; branching code that keeps producing new large states at its joins is refused when its retained storage
reaches 4,194,304 units (64 MiB of entries); joins whose comparisons cost more than the work budget (for example
thousands of joins each over thousands of live registers) are refused by the work charged before each join. Compiled
programs use at most a few thousand registers per function, which keeps each state small; a long function whose
branches keep changing the types of many live registers can still reach the state budget before its tables do (for
example about a thousand live registers and a few thousand joins that each store a new state). Storage failures,
retained or temporary, are reported as `ResourceLimitExceeded { what: "retained dataflow state" }`.

The dataflow states are **persistent**: a state is a short chain of single-register changes over a sorted base,
flattened into a new base every 32 changes, and cloning one is a reference-count bump. A block entry state shares its
predecessor's exit state; a working state that no other state shares is updated in place (an insertion that would move
more than 32 entries is chained instead, so the cost does not depend on the order in which registers are first written).
A flattening frees the chain it replaces when no other state shares it, so a working state holds about one base, however
many flattenings it went through. Straight-line code therefore retains no state beyond its block entries and verifies in
linear time and memory (measured: 64,000 register writes in about 35 ms and a few megabytes). Branching code retains a state per block entry that a join
changes or a flattening rebuilds; flattenings along chains of short blocks over many live registers retain about one
base per 32 writes, all charged to the state budget. The states remain keyed by the registers
actually written, never by `num_registers`.

## Native-contract binding and the execution boundary

`verify(module, natives)` returns a **`Verified<'a>`** witness that borrows **both the module and the
native registry** immutably for `'a`. Consequences:

- **No forgery / no silent invalidation.** The struct's fields are private and it has no public
  constructor, so a `Verified` can only come from `verify`. Because it holds shared borrows, **neither
  the module nor the registry can be mutated or replaced** while the witness lives; obligations are
  exposed only as a shared slice, so a consumer cannot remove or alter them. Two `compile_fail`
  doctests pin this (a forged literal and a mutate-while-borrowed both fail to compile).
- **Single source of native contracts.** The witness carries the exact registry it was verified
  against (`Verified::natives`), and `NativeRegistry` is `PartialEq`/`Eq`. The VM must execute
  against a registry **equal** to that one — the same identity (qualified name and contract version), contract and
  handle types at every index — so the operations executed are the ones verified. The compiler, verifier, and VM thus
  share one registry contract (owned by `pura-bytecode`, injected by the caller).

### Native identity (format v13)

A native call carries the native's index in the host catalog. An index says *where* an operation is, not *which*
one: two catalogs may place different operations of the same signature at one index (`Map.get` and `Map.remove`
have equal contracts), so contracts alone cannot tell a module built for one catalog from a module built for another.
Every registry entry therefore has an identity (`ContractId`: qualified catalog name + contract version), and a module
lists the identities it was compiled against (`BytecodeModule::imports`).

- **Binding, before any module-dependent analysis.** Right after the registry's own catalog check (which also requires
  one identity per native and per handle type, no name repeated), the verifier binds the imports: both lists must be in
  strictly increasing order and no longer than the registry's; every native import must name the registry's identity
  at that index (`NativeIdentityMismatch`; an index the registry lacks is `NativeImportUnbound`); every handle import
  likewise (`HandleIdentityMismatch`, `HandleImportUnbound`); and every handle type that the contract of an imported
  native names must be imported (`HandleNotImported`).
- **Use requires import.** In the structural pass, a `CallNative`/`CallNativeT` whose index is not imported is refused
  at the instruction (`NativeNotImported`, after the range check), and so is a `CleanupPushDispose` of a handle type
  that is not imported.
- **Opaque value types.** A registry may declare opaque value types (`NativeRegistry::with_value_types`): per value-type
  id, its declared capabilities and its identity. The catalog check refuses lists of different lengths, a repeated
  identity, and any capability other than `Equatable` and `Printable` (the VM compares and prints opaque values but does
  not hash or order them, so a declaration of `Hashable` or `Comparable` is refused before any module is examined).
  Value-type imports are bound like handle imports (`ValueTypeIdentityMismatch`, `ValueTypeImportUnbound`, strictly
  increasing ids); every value type the contract of an imported native names must be imported, and — right after the
  structural pre-pass has bounded every type expression's depth, before any capability is derived — so must every value
  type that **any type position** of the module names (type definitions, closed entries, signatures, open tables, capture
  slots, call type arguments): `ValueTypeNotImported`. An opaque value type has exactly the registry's capabilities in
  every derivation (map keys, set elements, bounds, `ValueEq`, the capabilities of composites and collections over it);
  an id the registry does not declare has none. A native argument statically of an opaque value type that lacks the
  native's required capability (`print` needs `Printable`) is refused (`CapabilityNotAvailable`); a value whose type was
  not proven (a merged register) keeps the run-time check, where printing an opaque value of a type that does not
  declare `Printable` fails with `NotPrintable`. Like other concrete native arguments, an opaque argument of another
  type than the native's parameter is a run-time obligation (the native refuses it).
- **What is accepted.** A program that calls one operation rather than another of the same signature imports the one
  it calls and is accepted; what is refused is a module whose expected operation is not the one the registry binds at
  that index — another name, another contract version, or no native at all.
- **No execution cost.** The binding is positional: instruction operands stay catalog indices and nothing is looked up
  when a native is called. A catalog whose order changed is refused, not remapped.
- **Not authentication.** Identity of contract says which operation each index denotes; it does not authenticate the
  module, its origin or its integrity.

A successful verification means **structurally sound, control-flow valid, definitely-initialized, and
type-checked where statically possible** — it does **not** mean the module will terminate, nor that it
is safe to run without runtime resource controls. The verifier is **not** a sandbox. The VM’s mandatory
obligations (require a `Verified`, match the registry, discharge every obligation) are tracked as a
pending work item; **an undischarged obligation is not evidence of safe execution.**

## VM obligations

Each obligation names the function, instruction, and the operand/condition it concerns:

| Obligation | Identifies | The VM must |
|------------|-----------|-------------|
| `DynamicTypeCheck { func, pc, reg, expected }` | a typed operand / condition read of a statically-unknown-typed register | check `reg`'s runtime type is `expected` |
| `CallArgumentTypes { func, pc, base, argc }` | a call with a statically-unknown argument type, or a native call whose parameter types the registry does not pin down (e.g. variadic `print`) | check each argument against the callee's / native's runtime contract |
| `CallReturnType { func, pc }` | **reserved; not emitted** — call result types are known from the declared return types | — |

The VM additionally checks argument and return types at every call boundary, independently of these
obligations: a non-generic function's concrete signature is resolved once, by verification, in the frozen
universe and kept by the witness (`Verified::closed_signature`), so each boundary check is a constant-time
comparison with no per-call resolution; a generic function's types are resolved per activation under the
metered resolution budget.

## Limit layers (unchanged separation)

The four limit responsibilities from [bytecode-encoding.md](bytecode-encoding.md) remain distinct:
**(1) format representability** (encoder), **(2) decoder load limits** (enforced at decode time —
**not** moved onto the verifier), **(3) admissibility** (this verifier, with its own budget),
**(4) execution limits** (VM, M0.4). The verifier bounds its own memory/CPU but does **not** substitute
decoder load limits.

## Generic (v4) verification — implementation candidate

A generic module is verified in a fixed order; every step fails closed with a specific `VerifyError`:

1. **Structural pre-pass.** Type-parameter count per declaration (L1), the number of serialized instances
   that apply a generic definition (L3), non-empty code and signature/arity consistency per function, and every serialized type
   expression — parameter scope, base range, exact application arity, `App` nesting depth (L4) —
   validated **iteratively** before anything recurses over it. Call targets and type-argument counts,
   and construction `TypeRef`s (an open reference is barred in a non-generic function), are checked here.
   A non-generic function must have an empty open-type table (`OpenTableInNonGeneric`, also for modules
   built directly rather than decoded); this is checked before the table is traversed.
2. **Definitions.** The definition graph must be acyclic, counting bases nested inside application
   arguments (`Box<Node>` inside `Node` is recursion). Every type application in a field/payload slot
   must **entail** its base's declared bounds, using the definition's own parameter bounds. Before that, every
   composite has at most 65,535 members and a record's field visibility (format 13) must describe its own fields
   (`TypeDefMalformed` otherwise; a decoded module always satisfies both). The visibility is checked, never used:
   no instruction's typing or admission depends on whether a field is private.
3. **Growth check.** A parameter-level weighted graph over every application site (slots, signatures,
   open tables, call type arguments) must have no reachable strictly-positive-weight cycle, so the
   instantiation closure is finite. This check is sound and conservative: it rejects some programs that
   would in fact terminate.
4. **Signatures and calls.** Every application in a function signature or open table entails the bounds
   with the function's parameter bounds; each call type argument also satisfies the callee's bound.
5. **Frozen canonical universe.** The serialized instance table is re-validated and extended by a
   bounded worklist from explicit roots: serialized instances (processed even when already interned),
   closed slot and signature applications, `TypeRef::Instance` constructions, closed generic calls, and
   every non-generic function. Each instance's capabilities and bound entailment are checked.
6. **Function bodies.** A generic function is verified **once** with its parameters abstract. Its symbolic
   types live in a function-scoped canonical arena: one identity per structure, never entered into the
   concrete universe, never visible outside the verifier. A capability-gated operation on an abstract type
   is allowed only through the declared bounds. `ValueEq`/`ValueCmp`/`CompositeEq` require the **same**
   static type exactly. `Move`/`Return` preserve the exact type. A conflicting control-flow join in a
   generic body is rejected. Each call to a generic callee substitutes the call's type arguments into the
   callee's signature.

**Capability derivation** (what a type itself provides) is compositional: the capabilities of `base<args…>`
depend only on `base` and the capability sets of its arguments. It is memoized on exactly that key and
computed with an explicit stack, so long definition chains cannot exhaust the host stack, and shared or
argument-duplicating definitions cannot cause exponential work. It is kept separate from bound entailment.

**Budgets** are aggregate per module and charged before the work they guard: L5 type-expression nodes
(serialized nodes plus canonical nodes created during verification; a lookup or interning hit is free),
L6 distinct concrete instantiations of **generic** functions (non-generic functions do not consume it),
one L7 counter for growth analysis, closure construction and canonicalization, L9 capability-derivation
steps, and L10 generic metadata bytes. L3 counts distinct concrete instances of **generic** definitions
(serialized plus closure-generated); the trivial instance `App(d, [])` of a non-generic definition does not
consume it (there is at most one per definition, and it still pays L10). The decoder applies the same rule to
the serialized table, after bounding the declared table size by L3 plus the number of non-generic
definitions.

**Supported depth configuration.** Decoding, verification, runtime resolution and the derived
`Clone`/`Eq`/`Hash`/`Debug`/`Drop` of type expressions recurse once per application level, so the configured
application depth (L4, default 32) must not exceed `MAX_SUPPORTED_INSTANTIATION_DEPTH` (256). The supported
minimum thread stack is 2 MiB; the ceiling is exercised in debug and release builds on 2 MiB and 1 MiB threads (the
measured margins are host-dependent evidence, not a universal guarantee). A larger configured value is rejected
(`DecodeError::UnsupportedLimit` / `VerifyError::UnsupportedLimit`) before any input is processed; it is never
clamped. A type expression built in memory deeper than the configured limit is rejected by the verifier's iterative
pre-pass; encoding, cloning or dropping such a host-built value recurses and is the host's responsibility.

**Execution boundary.** The verifier's frozen universe travels with the witness
(`Verified::frozen_instances`, `Verified::type_resolver`). The VM resolves every type against that universe,
never against the serialized table alone, and never adds an instance to it. Each activation carries its own
type environment, resolved by its caller. A resolution that finds no instance is the controlled
`InstanceNotFound`. Each resolution site is bounded by `max_resolve_work` (L13), and under a finite step policy its
work is also charged to the step budget. A generic **entry point** is refused (`UnsupportedGenerics`): it has no caller to
supply type arguments. The VM executes everything else the verifier accepts, including modules relying on
closure-generated instances.

## Function values (format v5)

- **Function kinds.** A plain function has no capture slots; a closure body has at most
  `max_captures_per_closure`. A `Call` or a `MakeFunc` must name a plain function (`DirectCallToClosureBody`,
  `MakeFuncOnClosureBody`); a `MakeClosure` must name a closure body (`MakeClosureOnPlain`) with exactly one
  capture operand per slot; a `GetCapture` is valid only in a closure body, naming one of its slots
  (`GetCaptureInvalid`). These structural rules are checked for every instruction, reachable or not, before any
  typing.
- **Closures.** A closure body runs only through a closure instance. Each `MakeClosure` operand must be definitely
  initialized and have exactly the type of its capture slot under the creation's type arguments — an unknown or
  merged type fails closed (`ClosureContract`) — and the result has the body's signature under those arguments.
  `GetCapture` yields its slot's type; in a closure body, `LoadSelf` yields the called instance, typed by the body's
  signature. The parameter, return and capture-slot types of every executable closure-body instance are
  frozen-universe entries.
- **Cells.** A cell is an internal reference with an element type that must be **function-free** — a primitive, or a
  composite application whose definition holds no function type through its fields (transitively) and whose
  arguments are function-free; a function type or a type parameter is not. The check runs, on the acyclic definition
  graph, for every `CellNew` operand and every cell capture slot, reachable or not, with explicit stacks and memoized
  results, charged to the capability-derivation budget (one unit per node, child reference and memo lookup, hits
  included); a failure is `CellNotFunctionFree` / `CellSlotNotFunctionFree`. In the dataflow a cell register has a cell
  type; a join of a cell with anything else is poisoned. One central check rejects every value use of a cell or a
  poisoned register (`CellMisuse`) before any other check of the instruction: return, call and native arguments,
  record fields, enum payloads, field stores, comparisons, arithmetic, conditions, a cell stored in a cell, a cell in
  a value slot and a value in a cell slot. A cell may only be moved, read (`CellGet`) or written (`CellSet`, with
  content of exactly the element type) and captured by a cell slot. A non-generic function's type table holds closed
  types only (`OpenTableInNonGeneric` otherwise); in non-generic code it is named only by `CellNew` and `UpvalOpen`.
- **Collection key operation (format v10).** `CollKey` reads `coll` and `key` (both must be initialized) and
  writes a `Bool` to `dst` (`Unit` for `List.push`). A map operation (`Map.contains_key`) requires `coll` to be a map, a
  set operation a set and `List.push` (since format 11) a list (otherwise "collection key operation on the wrong
  collection kind"); `key` must have exactly the collection's key (element) type, as the catalog member's signature
  requires of its window argument.
- **Map match (format v11).** `MapMatch` reads `map` and `key` (both initialized, exactly known types): `map` must be a
  map whose key type is exactly `key`'s and whose value type is exactly the declared inline scalar `val` (`Unit`,
  `Bool`, `Int` or `Float`; `CollectionContract` otherwise). Its `none` target must be in range
  (`JumpTargetOutOfRange`) and `dst`, when present, must differ from `map` and `key`. It is a control instruction with
  two successor edges: the fall-through edge writes `dst` with the map's value type, the `none` edge writes nothing.
- **Typed map index write (format v12).** `MapSetInt` requires `map` to hold exactly a `Map<Int, val>` (`val` an inline
  scalar), `key` an `Int` and `src` a value of type `val` (`CollectionContract` otherwise). It writes no register.
- **Open upvalues (format v9).** Before the dataflow, one pass over every instruction (charged one work unit each)
  collects the *open-capable* registers — the `src` of each `UpvalOpen` — with their element type, and rejects
  (`UpvalContract`) a register opened with two element types, an open-capable register at or above the argument-window
  base of any `Call`/`CallIndirect` of the function (the callee window would overwrite it), and an `UpvalClose` of a
  register that is not open-capable. In the dataflow every write to an open-capable register — an instruction's write,
  the extra writes of `IterInit`, and the `IterNext` edge writes — must be a value of exactly its element type
  (`UpvalContract`), and `UpvalOpen`'s source must be initialized and of exactly the element type (`TypeMismatch`,
  which also covers a parameter, written by no instruction). `UpvalOpen`'s result is a cell of that type (element type
  function-free, checked as for `CellNew`). `GetUpval`/`SetUpval` are valid only in a closure body naming a **cell** slot
  (`GetCaptureInvalid` / `CellMisuse`); `GetUpval` yields the slot's type and `SetUpval`'s source must be exactly it.
  Together these establish that an open upvalue's register holds a value of its element type while its frame lives.
- **Generic code.** A function type may mention the enclosing declaration's type parameters, in signatures, slots,
  capture slots, type tables and type arguments; it is validated and charged like an application (L4, L5, L10, L15)
  and substituted per executable instance. A shared generic body is verified once, with its parameters abstract: a
  function type with an abstract component is a node of the function's symbolic scope, interned once per structure
  (L5/L10 charged when it is created; a closed function type is always the frozen entry, so each structure has one
  representation). `MakeFunc` and `MakeClosure` may carry type arguments that mention the enclosing parameters; a
  closure body may be generic, and each creation passes the type arguments its body runs under. Their type arguments
  satisfy the target's bounds like a call's, and their edges join the growth graph. `LoadSelf` in a generic function
  is typed by the function's signature over its abstract parameters. Cells are allowed in generic functions; a type
  parameter, or anything mentioning one, is not function-free.
- **Function types.** A closed function type is a frozen-universe entry; two function types are the same type
  exactly when their ids are equal. Function types are `Equatable` and `Printable` (never `Hashable` or
  `Comparable`), whatever their components; their components are still checked for bound entailment. The definition
  graph stays acyclic through function types.
- **Indirect calls.** The callee register of `CallIndirect` must have a statically known function type — an
  unknown or merged type fails closed, even in a non-generic function — and `argc` must equal its parameter count;
  the arguments are checked against its parameter types like a direct call's, and the result has its return type.
- **Signature identities.** `MakeFunc` or `MakeClosure` of `(g, σ)` — with `σ` substituted in each executable instance
  of the enclosing function, through the worklist — interns the signature identity `Sig(g, σ)`, the closed function
  type of `g`'s parameter and return types under `σ`, and makes `(g, σ)` an executable instance (a generic one,
  closure bodies included, counts toward L6). Every executable instance `(f, τ)` whose body uses `LoadSelf` has
  `Sig(f, τ)` interned. These are exactly the identities execution can require (a function value exists only through
  `MakeFunc`, `MakeClosure` or `LoadSelf`). The witness records them per instance (`Verified::sig_id` for a function
  without type parameters, `Verified::instance_sig` for a generic one), so the VM looks every identity up — after
  resolving the type arguments by lookup — and never creates one.
- **Accounting.** Closed entries charge their exact L10 size before they are accepted. L5: a function type charges
  `1 + p` on every path; an instance charges `1 + p` when the verifier generates it and nothing when it is serialized
  or directly constructed (bounded by L3 and L10). A directly constructed table longer than the remaining L10 budget
  allows (at least 3 bytes per entry) is rejected before any per-entry storage is reserved; every interning attempt of a generated entry charges L7 `1 + n` before hashing (a hit is never free);
  function-type parameter counts are checked against L15 at every insertion point.

## Errors, cleanup and native resources (format v6)

- **Native catalog.** Before any module-dependent work the injected catalog is checked (`NativeCatalogMalformed`
  otherwise): every native return leaf is module-independent (`Unit`, `Bool`, `Int`, `Float`, `String`, `Error`, or a
  `Handle` of a declared handle type — never a composite, function or cell identity), and every handle type's disposer
  is a declared native with exactly one argument returning `Unit` (infallible) or `Result<Unit, Error>` (fallible),
  as the handle type declares. A catalog may also declare every native's fixed parameter types (the language and
  conformance catalogs do); they must match the arities and be module-independent, and a disposer's parameter must be
  exactly its handle type.
- **Intrinsic definitions.** A definition marked `Option` must be exactly `enum Option<T> { None, Some(T) }` and one
  marked `Result` exactly `enum Result<T, E> { Ok(T), Err(E) }` (unbounded parameters; these names, payloads and
  order); each marker occurs at most once (`IntrinsicMalformed`).
- **Native returns.** A native returning `Option<…>`/`Result<…>` is resolved, per module, to the closed instance of the
  marked definition applied to its leaves; when the module has no such instance, a call of that native is rejected
  (`NativeReturnUnresolved`). Each lookup is charged to L7 before it is made.
- **Cleanup shapes.** A forward analysis over the reachable instructions of every function computes the sequence of
  registered entry kinds (infallible/fallible). The lattice is flat: every path reaching an instruction must carry the
  identical sequence (`CleanupShapeMismatch`), so each instruction has exactly one shape and each push interns at most
  one shape node. A `CleanupRun` on the empty shape is `CleanupUnderflow`; a `Return` with registered entries is
  `CleanupPendingAtReturn`; a push beyond `max_cleanup_depth` entries in one frame is `CleanupDepthExceeded`
  (default 256, supported maximum 4096 — a larger configuration is `UnsupportedLimit` before any module work, never
  clamped; `0` forbids every push). Every transfer and every edge is charged one unit of fixpoint work before it is
  performed. A `CleanupRun` result is `Unit` for an infallible entry and the intrinsic `Result<Unit, Error>` for a
  fallible one.
- **Entry typing.** A `CleanupPushClosure` target is a closure body (`MakeClosureOnPlain`) with no parameters,
  returning `Unit` or exactly the intrinsic `Result<Unit, Error>`; its captures are checked exactly like
  `MakeClosure`'s. A `CleanupPushDispose` names a declared handle type whose disposer's return resolves in the module,
  and its operand is exactly a `Handle` of that type. A run context and both `ErrAppend` operands are `Error`s
  (`CleanupEntryType` otherwise).
- **Handle confinement.** A value is handle-bearing when a handle can be reached from it: a handle, or a closed
  instance with a handle-bearing argument. A function value is not: a function type whose only handles are exact
  handle parameters takes a handle as a borrow and holds none, so `fn(Handle) -> Unit` is not handle-bearing, while a
  function type with a handle-bearing result or a handle-bearing non-handle parameter (e.g. a wrapper) is rejected.
  Two rules follow. **Closed entries** (the module's type table, which types registers and composite arguments) are
  judged by that structure: allowed are the handle itself, exactly `Option<Handle>` / `Result<Handle, Error>` of the
  intrinsic definitions (the acquisition wrappers, in registers only), and every entry that is not handle-bearing —
  including function types that take a handle and composites of them (`Box<fn(Handle) -> Unit>`); every other
  handle-bearing entry is rejected (e.g. `Box<Handle>`, `Option<Option<Handle>>`, `Result<Int, Handle>`).
  **Declarative positions** are stricter and reject any type that mentions a handle at all, `fn(Handle) -> Unit`
  included: a type definition slot, a capture slot, a cell element, an open type table, a type argument of a call,
  function value, closure or cleanup closure, a function's return type, and a function parameter other than exactly a
  handle (the borrow). So a function value taking a handle can be held in a register or a composite and called
  (directly or indirectly) with a handle as a borrow, but it cannot be captured, put in a cell, passed to or returned
  from a non-native function, or used to instantiate a generic definition, and nothing in it stores a handle. Every construction or cell of a
  handle-bearing type is rejected (`HandleConfinement`; only an acquisition native creates a wrapper). Handles and wrappers
  have no capabilities, so equality and ordering reject them. A native argument whose static type is a handle or a
  wrapper is accepted only for a declared parameter of exactly that handle type, and a handle parameter accepts only that
  handle type, statically known (a merged `Unknown` register is rejected there); `print` (which has no handle
  parameter) therefore rejects both. Handle provenance survives control-flow joins: a register that holds a
  handle-bearing value on one path and a value of another type (or another handle type) on another is poisoned, and any
  read of it is rejected (`HandleConfinement`), so a merged register can never carry a handle past these checks. A
  parameter register that is written on only one path is met with its declared type on the other (it is not reset to
  that type), so the same holds for parameters, and a cell written into a parameter on one path cannot be read as a
  value either. Joins of non-handle types keep their general meaning: the register is `Unknown`, and the rules for an
  `Unknown` operand apply to it — a run-time check where the operation allows one, a rejection where it does not (see
  *Static type safety*). This holds for parameter registers too, so a parameter written with another non-handle type on
  one path is `Unknown` after the join, not its declared type. Retaining these states is real analysis work and is
  charged to the fixpoint work budget like any other (`ResourceLimitExceeded` when exhausted).
  With a catalog that declares no parameter types, every handle-bearing native argument is rejected (fail closed). The
  confinement check reads the serialized closed table, so it runs after that table is structurally validated.
- **Cleanup closures stay inside their entry.** The body named by a `CleanupPushClosure` must not use `LoadSelf`, so the
  instance can never be obtained, copied or called except by running its entry.

## Collections and weak references (format v8)

Collection values carry no runtime type identity, so the verifier establishes every collection operand's type exactly
and leaves nothing to the VM's type checks.

- **Types and capabilities.** A collection type is a `TypeExpr::Coll` or a closed collection entry whose argument count
  is its constructor's (`InstanceMalformed`/`TypeArityMismatch` otherwise). A `Weak` type names a list, map or set type
  (never a type parameter, another weak type or any other type; `BoundNotSatisfied` otherwise). A map key and a set
  element must be `Hashable` (`BoundNotSatisfied`), checked for closed entries and, in generic code, against the
  declared bounds. A list, map or set is `Equatable` and `Printable` as far as all its arguments are, and is never
  `Hashable` or `Comparable`; a weak reference is `Equatable` and `Printable`. A collection type argument may not be
  handle-bearing (`HandleConfinement`).
- **Construction and upgrade types.** `CollNew` names a list, map or set type and `Upgrade` a closed instance or an
  open-table entry (`CompositeContract` for the wrong kind or an index out of range); `Upgrade`'s type must be exactly
  the module's intrinsic `Option` applied to the weak reference's target type.
- **Exact operand types.** Every operand of `CollExtend`, `IndexGet`, `IndexSet`, `Len`, `IterInit`, `IterNext`,
  `MakeWeak`, `Upgrade` and `CallNativeT` must be initialized and have an **exactly known** type — the closed entry
  identity, or in generic code the canonical symbolic identity. An operand that is only `Unknown` (for example after a
  join of different types) is rejected (`CollectionContract { what: "operand type is not exactly known" }`), as is any
  mismatch: a list index that is not an `Int`, a key, value or element whose type differs from the collection's, an
  index read or write on a set or weak reference, `Len` or `MakeWeak` of a weak reference, `Upgrade` of a value that
  is not a weak reference, or an iteration mode that does not apply to the collection kind (`Elements` for a list or
  set, `Enumerate` for a list, `Keys`/`Values`/`Entries` for a map).
- **Windows.** A `CollExtend` appends at least one entry; its window is `count` registers for a list or set and
  `2·count` for a map, and must fit the frame (checked with 64-bit arithmetic). An `IterInit`/`IterNext` state window
  is three registers inside the frame; an `IterNext` exit target is in range, and its destinations lie outside the
  state window and differ from each other.
- **No construction state.** The verifier does not track a collection's admitted capacity or whether it is still under
  construction: `CollExtend` is accepted on any collection of the right type, also after it was read, iterated, shared
  or passed as an argument. The VM defines an entry past the admitted capacity as an ordinary insertion
  ([vm-runtime.md](vm-runtime.md)), so no verified module depends on the compiler's construction protocol for safety.
- **Hidden iteration state.** `IterInit` types its three state registers as iteration state bound to the collection
  type, the mode and the slot. Iteration state meets only identical iteration state at a join (anything else poisons
  the register like a cell merge). In a function that contains an `IterInit`, **any read of iteration state by an
  instruction other than the `IterNext` whose own window it is** — including a `Move`, a call argument or a return —
  is `IterStateMisuse`; this check runs centrally, before the other operand checks. `IterNext` requires its three
  registers to hold one iteration's state, intact, on every incoming path, and its `dst2` to be present exactly for
  the `Enumerate` and `Entries` modes.
- **Two successor edges.** `IterNext` is a control instruction: the fall-through edge receives the yielded value
  types in `dst` (and `dst2`), and the exit edge receives `Unit` in the three state registers with the destinations
  unchanged. The type dataflow applies each edge's writes separately and charges them as it inserts them.
- **Typed native calls.** The injected registry may give a native a **parametric signature** (`ParamSig`): type
  parameters with capability bounds, one pattern per parameter and a return pattern, where a pattern (`NTy`) is a
  primitive or prelude `Error` leaf, a type parameter, a collection type over patterns, or — in the return only — the
  module's intrinsic `Option` over a pattern or intrinsic `Result` over a pattern and the `Error` leaf. A typed native
  may have no type parameter at all (a free native with a composite result such as `List<String>` or
  `Result<Option<String>, Error>`). Before any module is verified the catalog's parametric signatures are checked
  (`NativeCatalogMalformed`): at most one per existing native; a fixed arity equal to the number of parameter
  patterns; primitive and `Error` leaves only (no handle); `Option`/`Result` only in the return, the error of a
  `Result` being `Error`; patterns nested at most 4 deep; every type parameter in range and bound inside a
  collection parameter (so it never binds a bare argument such as a handle); every return type parameter occurring in a
  parameter. At a `CallNativeT` site the native must have a parametric signature and `argc` must equal its parameter
  count; each argument's exact type is matched against its pattern (first-order matching that binds every type
  parameter; `NativeSignatureMismatch` otherwise), every binding must satisfy its bound (`BoundNotSatisfied`), and the
  declared `ret` must equal the substituted return pattern (`NativeSignatureMismatch`); an `Option`/`Result` return
  pattern substitutes to the module's intrinsic enum instance, and a module without the intrinsic definition cannot
  form it (the site is refused). A native with a parametric signature called through a plain `CallNative` is
  rejected.
- **Charging before work.** In the read/type pass a `CollExtend` is charged `1 + 8·count` work units — its window at
  map size (two registers per entry), for each of the four checks that read it — and a `CallNativeT` `1 + 2·argc`,
  before the window is scanned. The window width actually used (one or two registers per entry, by the collection
  kind) is recorded for the call-window rule.

## Call windows (since format v7)

Since v7, calls overlap the callee's register window with the caller's argument window (see the instruction set). The
**call-window rule** runs per function after its structural and type analysis and rejects any reachable read of a
register a call invalidated: `ReadAfterCallWindow { func, pc, reg }`.

- **Analysis.** A forward must-analysis by basic blocks (like the type dataflow): a state is kept only at block
  leaders. The state is `(floor, revived)`: valid registers are those below `floor` (a 64-bit value; `2^32` before any
  call, above every register index, so register `u32::MAX` needs no sentinel) plus the sorted `revived` registers (each
  at or above the floor, each written by some instruction). A `Call`/`CallIndirect` with base `b` lowers the floor to
  `min(floor, b)` and drops the revived registers `>= b`; a definition at or above the floor revives its register (the
  call's own result included). A join keeps exactly the registers valid on both sides. The valid set at each leader only
  shrinks, so the worklist terminates. The state's size depends on the number of distinct defined registers, never on
  `num_registers`.
- **Structural sharing.** Stored revived sets are views over immutable vectors in one per-function arena — a sorted base
  prefix plus a short tail above it — so adopting a state into a successor and starting a block cost `O(1)`; a block
  copies nothing until it changes the set. A call that removes registers shortens the view; a new register above the set
  is appended to an owned tail (a shared tail is copied on its first change); a register inside the set rebuilds the set
  into a new base; at the end of a block an owned tail is stored, or flattened with the prefix once it exceeds 32
  entries — the same chain-then-flatten policy as the type dataflow's `RegMap`, so the rule has its cost class (in
  particular, chains of guard blocks under a large post-call state cost linear work, not blocks × locals).
- **Collection instructions (format v8).** A `CollExtend` reads exactly its recorded window: `count` registers for a
  list or set, `2·count` for a map. An `IterInit` defines its three state registers on its fall-through edge.
  `IterNext` defines registers **per edge**: `dst` (and `dst2`) on the fall-through edge, and its three state registers
  on the exit edge; neither set is assumed defined on the other edge. `CallNativeT`, like `CallNative`, pushes no frame
  and invalidates no register.
- **Work** is charged to the **module-wide** `max_fixpoint_work` counter shared with the fixpoint and the read/type pass,
  before the work: `1` per instruction for the leader pass; `1` per block visit; per instruction `1`, per read
  `1 + ceil(log2(len + 1))`, per call and per revived definition `1 + ceil(log2(len + 1))`; one unit per element copied
  (a shared tail before its first change, a stored tail, a flattening, a rebuild); per block-end successor `1`
  (adoption, shared) or `1 + 2 * in + out` (join: merge and comparison). The limit is not raised; a module whose existing
  analyses already use nearly the whole budget can be refused by this rule's share (`call-window analysis work`).
- **State** is counted per function against `max_state_entries`, in the same unit as the dataflow (one register entry's
  size), from the bytes of the capacity reserved: the per-instruction tables up front; every vector stored in the arena
  (tails, flattened and rebuilt bases, join results) and the arena's spine, cumulatively — the arena never frees, so the
  count is exactly what the rule holds; the block's owned tail and a join's or rebuild's buffer, which coexist, checked
  on top before they are allocated. Any excess
  capacity the allocator reports beyond the request is charged too.
- **Allocation.** Every reservation is fallible and exact; a failure is the controlled
  `ResourceLimitExceeded { what: "call-window analysis allocation" }`. Operand and successor lists are visited without
  allocating.

## Positive boundary evidence (experimental)

During the read/type pass the verifier records **positive evidence** for a call or return boundary whose runtime type
comparison it has proven to hold on every execution: a direct `Call` without type arguments, from a non-generic
function to a non-generic function, where every argument's static type is exactly the callee's closed parameter type;
a `CallIndirect` whose every argument's static type is exactly the corresponding parameter type of the callee
register's static function type (argument initialization and arity are verified for it as well); and a `Return` of a
non-generic function whose returned value's static type is exactly its closed return type. The evidence is two flat
bitsets over every instruction of the module (bit `start(f) + pc`): proven call/return boundaries, and `Move`s proven
to read a concrete inline scalar (`Int`, `Float`, `Bool` or `Unit`). Both are allocated once, exactly and fallibly,
charged to the module-wide work budget (one unit per 64-bit word of each bitset and one per function), stored in the
`Verified` witness of that exact module and never mutated. Scalar-move evidence only lets the VM leave that `Move` out
of its function's reference-register set (the registers whose values are released when a frame ends); it removes no
runtime check. An executor may omit **only the type comparison** of a direct call or return whose bit is set (for a
`CallIndirect`, also the argument initialization and arity checks against the static function type; the callee value's
callability, kind and signature identity are still checked at runtime). A load-time-proven direct call may also omit
the runtime argument initialization check, which the verifier's ordinary rules already prove for every call. Admission,
charging and cleanup checks always run; an absent, out-of-range or unset coordinate means "check". The
evidence relies on the deep typing of values produced outside the verified code (natives' results and entry
arguments, checked at runtime only at their top-level type): that is a stated trust assumption on in-crate natives and
the entry, not a verified property. A shadow mode (debug builds; feature `shadow-evidence`) runs the omitted
comparisons and panics on disagreement. Evidence is keyed by instruction position: any post-verification code
transformation would invalidate it.

## Known gaps (documented, not silent)

- **Joins of different concrete types** remain statically `Unknown` and become `DynamicTypeCheck`
  obligations; native argument types not pinned by the registry become `CallArgumentTypes` obligations.
  (The historical KL-0013 statement — "no signatures" — describes the M0 v1 format, which the current pipeline
  rejects.)
- **Growth check is conservative:** it rejects some generic programs that would in fact terminate.
- **Staged acceptance:** a program accepted by semantic analysis can still be rejected here (e.g. expanding
  instantiation, or the closure exceeding an aggregate budget); a verified module can still fail at run time
  under the VM's limits; a generic entry point is refused by the VM.
- The verifier does not prove termination (by design).

## Testing

`pura-bytecode` unit tests build modules **directly** (no decoder) for: valid minimal/branching/loop
(backedge)/recursion modules; initialization on all paths vs. only one path; register-out-of-frame;
const index out of range; invalid call argument range; `Call` and `CallNative` arity mismatch; invalid
native index; invalid jump target; invalid fallthrough; a structurally invalid **unreachable**
instruction; a verifiable type mismatch; empty function; and the `Verified` witness.

Complementary review regressions: **huge `num_registers`** (`u32::MAX`) with an
uninitialized high-register read is rejected cheaply, and with a valid high-register write/read
verifies — **no allocation proportional to `num_registers`** (these would OOM under a dense frame);
**a loop-body write does not justify an invalid read on the first iteration**; a **backedge to the
entry** instruction preserves parameter initialization yet does not justify a header read of a
body-only register; **nested joins with multiple predecessors** verify; `CallArgumentTypes` /
`DynamicTypeCheck` obligations identify func/pc/operand (and `CallReturnType` is no longer emitted). Two `compile_fail`
doctests pin witness integrity (no forged literal; no mutate-while-borrowed).

`pura-compile` integration test (`tests/verify_real.rs`): real compiled M0 programs verify, decoded
modules verify identically (origin-independence), and a tampered real module (injected uninitialized
read) is rejected. No auxiliary VM is used — structural/semantic verification is kept distinct from
execution, which is exercised separately by the **M0.4 runtime** (whose evidence is bounded by its
tested classes). Finite tests are not a proof of total robustness.

Generic (v4) verification is covered by `pura-bytecode/src/verify_generic/tests.rs` (closure, growth,
entailment, shared bodies, every generic budget at its exact boundary, malformed tables and references, and
the acceptance cases for round-trip, truncation, scope and forward references), by decoder tests in
`encode.rs`, and end to end by the generic runtime and pipeline conformance fixtures.

## References

`MILESTONE_0.md` §7/§11, RFC-0002, [bytecode-instruction-set.md](bytecode-instruction-set.md),
[bytecode-encoding.md](bytecode-encoding.md), [lowering-and-registers.md](lowering-and-registers.md).
