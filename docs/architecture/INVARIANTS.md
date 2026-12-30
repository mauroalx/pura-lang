# INVARIANTS — Cross-cutting architectural invariants

> The single source of the guarantees that cut across multiple RFCs, binding each invariant to the responsible
> RFC. Phase 0 — everything is **specification**; nothing is implemented.

## Transparency mantra

> **Specified does not mean implemented.**
> **Implemented does not mean conformant.**
> **Conformant does not mean stable.**
> **Known limitations do not excuse safety violations.**

Operational consequence: separate states for **specification** (RFC), **implementation** (feature matrix),
**conformance** (tests, ADR-0016), and **maturity/stability**. Known limitations **never** justify violating
mandatory invariants (I3–I8 of safety/memory/isolation).

## Guiding principle

**Design for future complexity without implementing it in the present.** Pura-Lang must not be born obliged to
have a sophisticated concurrent collector, complex ownership, and a highly-optimized value representation
**before it can add two numbers**.

**Minimal core first:** the first functional bytecode execution does **not** require full OOP, concurrency,
concurrent cycle collection, FFI, or a Desktop SDK. Prioritize a **minimal, correct, testable, extensible, and
measurable** core.

## The three decision categories

Every statement in the RFCs must be classified as:

1. **Mandatory semantic contract** — guaranteed observable behavior; does not change without a new RFC. (E.g.
   sound null safety; no silent loss of financial precision.)
2. **Initial implementation strategy** — how we start; it can be swapped without changing the contract. (E.g.
   dispatch via `match`; tagged union; vtables.)
3. **Future optimization conditioned on benchmarks** — enters only with evidence. (E.g. NaN-boxing; inline
   caching; concurrent cycle collector; universal zero-copy.)

> An internal optimization does **not** become a permanent architectural obligation without need.

## Protocol for empirical questions (Zero Code)

For each question requiring validation, define **now**: hypothesis, methodology, metrics, and acceptance
criteria. **Prototype/benchmark execution occurs only after explicit authorization to leave the Zero-Code
phase.**

## Invariants (each bound to its responsible RFC)

| # | Invariant | Category | Responsible RFC |
|---|-----------|----------|-----------------|
| I1 | Value **representation and semantics** (separate observable semantics from physical representation) | Contract (semantics) / Strategy (physical) | RFC-0002, RFC-0003 |
| I2 | **Identity, equality, and aliases** (records = value/structural equality; classes = identity) | Contract | RFC-0005, RFC-0003 |
| I3 | Sound **null safety** (non-null by default; guarantees preserved after a boundary) | Contract | RFC-0003 |
| I4 | **Transitive immutability** (binding ≠ object ≠ transitive; `let` does not guarantee sendability) | Contract | RFC-0003, RFC-0004 |
| I5 | **Ownership and lifetime** (move/consume; use-after-move; exclusivity for zero-copy) | Contract | RFC-0004, RFC-0003 |
| I6 | **Worker isolation** (no shared mutable state; no GIL) | Contract | RFC-0004, RFC-concurrency |
| I7 | **Safety at boundaries** (dynamic and FFI; checks; safe publication; happens-before) | Contract | RFC-0003, RFC-0004 |
| I8 | **Observable opcode semantics** (specialization preserves exactly the semantics, incl. errors/overflow) | Contract | RFC-0002, RFC-0003 |
| I9 | **Error propagation** (recoverable result + panic; behavior in workers/FFI) | Contract | RFC-error-model, RFC-0004 |
| I10 | **Compiler ↔ VM compatibility** (bytecode/ABI versioning; validator) | Contract | RFC-0002, RFC-versioning |
| I11 | **Deterministic native-resource cleanup** (DB connections, files, sockets, GUI handles): explicit lifecycle, scope/explicit close, **not** relying only on RC/cycles; not freely transferable between workers | Contract | **RFC-0011**, RFC-0008, RFC-0004 |
| I12 | **Process global state × worker isolation** (env, CWD, CLI, stdin/out/err, locale, exit): no implicit global changes affecting other workers; evaluate immutable snapshots; CWD does not resolve modules | Contract | RFC-0009, RFC-0007 |
| I13 | **TC-1 — Cancellation generation/epoch** (single source): a result/effect/write is applied only if the generation = current; stale is discarded; cancelling ≠ undoing an external effect | Contract | RFC-0006/0010/0012/0014 |
| I14 | **TC-2 — Canonical Decimal** (single source, RFC-0003): a canonical textual representation at all boundaries, with no intermediate Float | Contract | RFC-0003/0008/0014 |
| I15 | **TC-3 — worker→UI marshalling** (single mechanism): cross-context updates only by a message to the owner's queue; workers do not touch another context's UI/state; no GIL | Contract | RFC-0006/0012, SDK |
| I16 | **TC-4 — Error aggregation + cleanup** (shared): preserve the primary cause, aggregate secondary ones, LIFO cleanup, bounded panic-in-cleanup | Contract | RFC-0011/0013 |
| I17 | **ResolvedDependencyGraph**: the compiler consumes a **resolved, explicit dependency graph independent** of the resolver/registry/crate (package+module+declaration identities, relations, aliases); type identity includes the full resolved-package identity; no implicit downloads | Contract | RFC-0018/0007, ADR-0020 |

> Each invariant will have **conformance cases** (ADR-0016) before being considered guaranteed.

### How the current VM upholds I5, I7 and I8 (implementation invariants)

These are properties of the present `pura-vm` implementation that the invariants above rely on; they are enforced by
the mechanisms named and checked by tests, and they add no language feature. Details: `docs/internals/vm-runtime.md`.

- **One semantic owner per operation (I8).** Every per-run instruction form (compact entry, fused sequence,
  homogeneous region, extension operation) behaves exactly as the general dispatch does for the instruction it
  stands for: the same step charges, error class and pc, ownership effects and integrity check point. Collection and
  native operations call the general dispatch's own implementation rather than a copy of it.
  Forms are built at load time from **verified** code only; an instruction no form recognizes stays general.
  Lowering never changes what the verifier accepts, nor a program's admission under a resource limit, with one
  documented, one-sided exception: the fused `Option` match never builds the `Option` it tests, so it does not keep it
  alive in dead registers and can admit a program under an object or heap-byte limit slightly below the one the unfused
  code needs; by construction it never refuses a program the unfused code admits (`fused_pair_tests.rs`,
  `retained_dead_option_is_the_only_admission_difference`).
- **Switch-window equivalence (I8).** The self-call switch window runs a self call or a return to a frame of the same
  function in place only when it is eligible; every switch performs the driver arm's step charges, checks and effects
  in the same order, and an ineligible one leaves the window with nothing done. A call that would reach the call-depth
  or aggregate-register limit is never switched, so the limit is raised by the driver's arm. In metered execution a
  block runs only if the remaining budget covers its largest possible cost, otherwise the driver charges instruction by
  instruction: the step counter and the refusal point are those of the unswitched path. Tested at every step budget and
  at the limits (`switch_in_loop_tests.rs`, `switch_window_admission_tests.rs`, `switch_window_depth_tests.rs`,
  `switch_window_cleanup_tests.rs`, `switch_window_frame_tests.rs`, `switch_window_fused_charge_tests.rs`,
  `switch_window_latch_tests.rs`).
- **Fused forms equal their parts (I8).** A fused sequence (for example the loop latch, `IntArith Add` then `Jump`)
  charges, reads, fails and writes exactly as its original instructions at their own pcs (`loop_latch_tests.rs`,
  `switch_window_latch_tests.rs`, `const_moves_tests.rs`, `move_region_tests.rs`).
- **Compiler inlining preserves observables, never adds steps (I8).** The evaluated inlining pass of the compiler
  changes the bytecode, not the meaning: result, output, effect order, objects alive at teardown, the object and
  heap-byte limit boundaries and runtime-error reports are those of the call it replaces; the steps of an inlined call
  are those of the instructions it executes and never exceed the call's, and it does not count toward the call depth.
  The caller's frame may grow, within `max(256, its former size)` registers, which can raise the aggregate active
  registers of calls made while it is active (KL-A5-06). Tested by `inline_leaf_tests.rs`,
  `inline_closure_site_tests.rs`, `inline_typed_evidence_tests.rs` and `pura-cli` `tests/origin_table.rs`.
- **Integrity check before leaving the simple loop (I7).** Every exit of the simple-instruction loop (call, return,
  extension operation, general instruction) checks the heap's integrity latch first; a set latch ends the run with
  `HeapIntegrity` and no further effect.
- **Loop structure.** A continuing arm of the simple loop fetches its successor only after all of its effects; a
  leaving arm stores the pc first. Non-scalar operations reach the loop only through the single extension arm, so
  adding an operation does not change the loop.
- **Leaf natives (I5, I7).** A native implementation receives shared, non-`Copy`, non-`Clone` arguments and a context
  with no path to frames, code or the interpreter loop (compile-time assertions). A native classified `Leaf` is
  bound through `leaf!` to the narrower `LeafCtx` capability (checked at compile time over the whole catalog); only
  a leaf may have its argument window lent instead of duplicated, and the lent values are restored on every outcome.
- **Charge before work.** Step charges, preparation work (`max_prepare_work`) and decoded bytes are charged with checked
  arithmetic before the work they account for; a refused charge or reservation produces no partial effect.

## Items explicitly reclassified as NON-mandatory at the start

- A **concurrent** cycle collector (Bacon–Rajan) → **a strategy to compare** (vs incremental local collection at
  safepoints / trial deletion); not mandatory in the first implementation.
- **Universal zero-copy**, **wait-free reads**, **bounded latency**, **absolute absence of leaks** → **goals/
  optimizations**, not promises (they require specification + evidence).
- **NaN-boxing**, **inline caching**, **devirtualization**, **computed goto** → future optimizations conditioned
  on profiling/benchmarks.
- Full OOP, concurrency, FFI, and Desktop SDK → **not** required for the first functional bytecode execution.

## Approved cross-cutting contracts (RFCs 0009–0011)

References, not duplication (details in the RFCs):

- **Four levels** (RFC-0009): Core · VM/Runtime · Standard Library · Desktop SDK/ecosystem. **A fundamental type
  ≠ a VM representation**.
- **I/O capabilities** (RFC-0010): Read/Write/Seek/Flush/Close (+async) as independent interfaces; the absence of
  a capability ≠ a temporary failure; `flush` ≠ durability; **no universal zero-copy**.
- **Text/binary** (RFC-0010): String (valid Unicode) · Bytes (immutable) · ByteBuffer (mutable); UTF-8 default;
  no silent substitution of invalid data.
- **Resource lifecycle** (RFC-0011/I11): `using` (scope, LIFO) + complementary `defer`; states
  Open/Closing/Closed/Failed/Invalid; **closing ≠ completing an operation**; close idempotence; **cleanup is not
  universally guaranteed** under panic/abort/kill — document the cases without a guarantee; finalizers only
  complementary.
- **Process global state** (RFC-0009/I12): immutable per-category snapshots; not a universal solution for
  resources with external effects.

**No absolute guarantees:** no RFC promises total safety, absence of leaks, zero-copy, instantaneous
cancellation, or universal cleanup — all with conditions + evidence. Public contracts are **independent** of the
Rust crates. Each normative contract needs **observable criteria + negative cases** (conformance, ADR-0016).

## Dependencies: specification vs implementation

Distinguish a **specification dependency** (one RFC needs another's contract) from an **implementation
dependency** (build order). The RFC dependency graph must be reviewed to eliminate inconsistencies (see the
dependency matrix).
