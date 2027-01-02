# VM Runtime

**Status:** IMPLEMENTED for bytecode format v13 (EXPERIMENTAL). Crates: `pura-vm` (runtime), `pura-cli` (driver).
Spec: `MILESTONE_0.md` §7/§9/§10, RFC-0002/0004/0019.

## Boundary & dependencies

- `pura-vm` depends only on **`pura-bytecode`** and **`pura-natives`** (the declarative native catalog, which has
  no dependency of its own; verified by `cargo tree`); it does **not** depend on the frontend/compiler. Execution is
  reachable **only** through [`run`](../../crates/pura-vm/src/exec.rs), which takes a `Verified` witness — there is
  no public path to run unverified bytecode.
- `pura-cli` is the **outer coordination layer**: it assembles Source → … → Verification → VM, holds
  the **source map**, and maps a runtime error (`func`/`pc`) to a source span. The VM never touches
  the frontend or the terminal directly.

## Execution model

A register machine over the VM's own **frame stack** (an iterative dispatch loop — recursion does
**not** use the native Rust stack). State: one frame record per activation (its function, the position and size of its register window, `pc`, return
register, type environment, callee value for closures, cleanup base and kind); one **register storage** per run holding
every active frame's register window (windows may overlap at calls, see below); the
cleanup and handle tables; and a step counter that is used only under a finite step policy
(ordinary execution does no step accounting, see *Resource limits*). `Slot` is `Uninitialized | Value`; `Value` is
`Obj | Func | Handle | Int(i64) | Float(f64) | Bool | Unit`, where `Obj` is a handle into the run's object heap
(strings, records/enums, cells, closures and `Error` values, with explicit reference counts). Sizes on x86-64
(64-bit pointers): `Value` and `Slot` are 16 bytes, a frame record 40 bytes; other targets may differ, and the limits
below are expressed in registers and frames, not bytes.
**Register storage (since format v7: overlapping windows).** A call admits the callee's frame (frame size, call depth,
aggregate of active registers — the *logical* sum of the active frames' sizes, unchanged from v6) before anything is
reserved. The callee's window then **starts at the caller's argument window** (`Call`/`CallIndirect` `base`): the
arguments are passed in place (ownership moves to the callee; nothing is copied), heap references among the caller's dead
values in the callee's other registers are released, and dead inline values are left in place — the verifier
guarantees every caller register at or above the argument window base is dead across the call (except the result, which
is written only after the return) and that the callee writes each register before reading it, so they are unobservable
(debug and `shadow-evidence` builds reset them, as before, to keep a runtime check of those rules), and the
storage is extended only if the callee ends past it. The active frames' extent (`max(base + size)`) is therefore at
most the logical total; the storage itself may additionally keep an owning-nothing high-water tail left by fast returns
(below), and its hard bound is `max_total_registers`. The frame record keeps the active extent at the call (`prev_len`,
a
`u32`; records are 40 bytes plus an auxiliary entry for generic, cleanup and owned-callee indirect activations; a
non-generic indirect activation whose callee register lies below its window **borrows** the callee value from that
register, which outlives the activation, so it changes no count and needs no auxiliary entry). A return moves the
result out, releases the heap references of the frame's window (the members of the function's reference-register set,
in index order; inline values stay, unobservable by the same verifier rules; scalar parameters, the results of direct
non-generic calls with a declared scalar return, `Move`s the verifier proved to read an inline scalar, and the
instructions whose result is always inline (arithmetic, comparisons, tag reads, `Len`, `CollKey`, `MakeWeak`,
`MapMatch` and `LoadConst` of a non-string) do not contribute to the set, but a register stays a member if any other
writer of it may write a heap reference; `inline_write_tests.rs` runs each inline-result instruction as the only writer
of a register outside its set, under the shadow release check),
truncates the storage back to `prev_len`, and releases the record. Cleanup frames and the entry frame are appended at the
active extent.

**Fast call and return paths.** A direct call or a return whose boundary the verifier proved (positive evidence,
non-generic callee, argument count equal to the arity, frame size within the limit) is lowered at load time to a lean
form: the argument/return type comparisons and the argument initialization check (both proven by the verifier) are
omitted (re-run in debug and `shadow-evidence` builds), admission checks the hard logical limits (call depth, aggregate
registers) before any effect, and per-call peak bookkeeping is skipped. An indirect call with positive evidence omits
the argument initialization, arity and type checks against the callee register's static function type; the callee
value's callability, kind and signature identity are still checked. A fast return does not truncate the storage: a
high-water tail that owns nothing may remain, within `max_total_registers`, and is trimmed when a frame is appended at
the storage's end, when a shrink is due, or on idle reclamation (so `StorageStats::physical` may exceed
`StorageStats::active`). Load-time flags let a fast entry skip the walk of the
callee's non-argument registers when they cannot hold a caller reference, and a fast return skip the reference visit for
a function that writes none; references left by an ancestor beyond the caller's window are still released eagerly at
entry. Reference release timing and step accounting are unchanged. Superinstructions fuse common sequences (a constant
load with an integer operation or comparison, a comparison with a conditional jump, two moves) in the compact stream
only; every part keeps its own step, error location and effects, and jumps into a sequence run the original entries.
A `LoadConst` of an `Int` constant that fits 32 bits and is not part of another fusion is specialized at load time to
`LoadIntK`, which carries the value in the instruction (same pc, charge and effect). **Homogeneous regions.** After
fusion, one backward pass over each function's compact stream marks every entry from which at least 4 consecutive
`LoadIntK` entries, or at least 5 consecutive `Move`-like entries (a `Move`, or a fused pair of moves, which begins
with the move at its pc), start: the entry becomes the marked form of its own instruction. A marked entry runs the rest
of its run in a separate, out-of-line function instead of returning to the main indirect dispatch for every
instruction; the intent is to keep long runs of identical instructions from exhausting the history of hardware
indirect-branch predictors (a processor-dependent effect observed on the development host), and to keep
the region loop from affecting the main loop's register allocation. Each region loop is unrolled by two (the same
element step twice per iteration, halving its backward branches). Inside a region each instruction is still charged,
executed and advanced at its own pc, exactly as at the dispatch: a step budget that runs out stops at that
instruction; a move whose source is a heap reference, or cannot be read, ends the region before it is charged and is
executed by the dispatch (duplication, release and error order unchanged). Interior entries of a run are marked as
well, so a jump into a run enters the region at its target; the last entries of a run stay unmarked and run at the
dispatch. Shorter runs are not marked: the thresholds were chosen where, in measurements on the development host, entering a
region stopped costing more than dispatching the instructions individually. The
marking adds no metadata, no allocation and no runtime check, keeps the compact instruction size, and does not change
the bytecode format, the verifier or resource admission.
**Further load-time forms (EXPERIMENTAL).** The following compact forms are built from verified code only. Each
stands for the original instructions, which keep their own pcs, steps, errors and effects in their order; the
original instructions stay in the stream, so a jump into the middle of a sequence runs them. Which sequences are fused
is an implementation detail.

- `FloatArith` with the operator fixed at load time (`Add`, `Sub`, `Mul`); comparison-and-branch pairs also for `>=`
  and `>` (integer, with a register or a constant operand) and for `Float` comparisons.
- **Loop latch** (`IntAddJ`): `IntArith Add` immediately followed by `Jump`. The add part runs as the `IntAdd` arm
  (step, reads, an overflow error at the add's pc, write); the jump part follows in the same arm — metered, after the
  `Jump`'s own step at `pc + 1` — then the backward-jump integrity check point at `pc + 1`.
- `LoadUnit` (a `LoadConst` of the `Unit` constant) and `LoadUnitMove` (a `LoadUnit` immediately followed by a `Move` of
  its register, the unit result of a `match` statement).
- **Constant forwarding:** a `Move dst, t` whose source provably holds a small `Int` constant at that pc (every
  instruction of the function has exactly known register effects, `t` is written only by one `LoadConst` in the
  function's straight-line entry prefix, before the `Move`, and lies below every call's argument base) becomes
  `LoadIntK dst, k` at the same pc: one step, the same register write; the `Move`'s only other effect, the
  initialization fault of its read, cannot occur.
- **Proven move runs:** a marked `Move` region entry records how many of the following `Move`s the verifier proved to
  read an inline scalar. In metered execution, when the remaining budget covers them, their steps are charged at once
  before any of them moves (a proven move that fails its read is an integrity fault); otherwise, and past them, each
  move is charged individually as before.
- **Fused `Option` match** (`OptMatch`): a `CallNativeT` of `Map.get` or `Map.remove` on an inline-scalar value type
  whose `Option` result is consumed only by the immediately following tag test (`Move`, `GetTag`, optionally a
  `LoadConst` of `0`/`1`, `IntCmp Eq`, `JumpIfFalse`, optionally `GetPayload`), with the result and copy registers
  proven dead on both continuations by the verifier's bounded liveness query (an exhausted query refuses the fusion).
  It runs the native's lookup or removal and every check it makes, including the **admission** of the `Option` object,
  then the tag test, with each original instruction's step, errors and failing pc, but never builds the `Option`; the
  receiver's copy into the argument window is elided and the map is read in place. Observable difference, by
  construction one-sided: the unfused code keeps each `Option` alive in its dead registers until they are overwritten,
  so a program that allocates while they still hold it can complete under an object or heap-byte limit slightly below
  the one the unfused code needs; at the fused code's own limit both forms are refused identically
  (`fused_pair_tests.rs`: `retained_dead_option_is_the_only_admission_difference`, `every_step_budget_fails_identically`,
  `heap_limit_refusals_are_identical`).

Each form is checked against its unfused instructions at every step budget (for example `loop_latch_tests.rs`,
`const_moves_tests.rs`, `move_region_tests.rs`, `fused_pair_tests.rs`, and the exec unit tests
`a_latched_fault_at_the_loop_latch_stops_at_the_jump_parts_pc` and
`two_register_fused_forms_keep_the_semantics_and_pcs_of_their_parts`).

**Code cache.** The driver keeps the compact code of the last two functions the simple loop entered, by function index;
a function's code depends only on its index for the whole run, so an entry never goes stale (`rcall_tests.rs`).

**Code structure.** The simple-instruction loop body is instantiated twice, unmetered and step-metered, as separate
non-inlined functions, so each gets its own register allocation; the reference paths of `Move` and `LoadConst`
(duplicating a heap reference) are separate cold functions, keeping the scalar paths free of their register
pressure.

**Dispatch shape.** The loop body is one `match` on a reference to the current entry. Every arm that continues in the
loop ends, after all of its effects, by fetching its successor itself (`ins = &code[pc]`, a bounds-checked index; the
verifier rejects code that can fall through past its end), so there is no shared fetch block before the dispatch and
each arm loads only its own operand fields. An arm that leaves the loop fetches nothing and stores the pc into the frame
first: toward the driver through `leave!` (after the integrity-latch check described next), with an error through `ok!`,
or at the integrity check point of a backward jump. The semantics are those of a single fetch at the loop head; the
shape is an implementation detail chosen for the machine code it produces, not a guarantee.

**Exits and field reads.** The heap's integrity latch is checked at each exit of the simple-instruction loop (call,
return, extension operation, general instruction), before the exit is taken, so no effect follows a latched fault; a
field read resolves the composite's handle once (kind, index range and an inline field), resolving again only to
duplicate a heap-valued field, with generation and payload validation unchanged.
A refused call (admission, uninitialized argument, storage or record reservation) is checked entirely before any change
and leaves the frames, their registers and the active count unchanged; capacity reserved before a later refusal may
remain, and a refused push of a cleanup or entry frame may already have trimmed an owning-nothing tail above the active
extent, so `StorageStats::physical` can change.

**Integrated ordinary calls and returns.** The dispatch loop's fast path (the simple register instructions, run with
the frame, its code and its pc held locally) also stops — with the pc written back and nothing charged — at a direct
`Call` without type arguments and at a `Return` of an activation without a type environment. The loop head then hands
the instruction to an out-of-line integrated path that first decides eligibility (a non-generic callee for a call; an
ordinary, non-generic frame that has a caller for a return) and otherwise leaves the instruction to the general dispatch
unchanged. An eligible call or return performs the general path's work in the same order — the instruction's step and
the argument window's steps, the arguments checked initialized, the signature lookup and arity guard, the type
comparisons against the verified signature **unless positive verifier evidence covers that exact boundary** (see
`bytecode-verification.md`), the caller's pc advanced, admission (or, for a return: the result read, its type comparison
unless covered by evidence, then the cleanup structure) — reads its operands from the code at the frame's pc, and
re-acquires the frame from the stack after any storage change (indices, never a stale slice). A return moves the result
slot to slot into the caller's destination after releasing the frame. The loop also executes `CallIndirect` (one
implementation, shared with the general dispatch) and the load-time-lowered `CallFast`/`ReturnFast` forms without
returning to the general dispatch. A `ReturnFast` whose destination owns nothing and whose callee window needs no
reference visit moves the result by exchanging the two whole register slots (the callee's slot is then left
uninitialized, exactly as when the result is taken out of it); otherwise it takes the general return order. The effects
are those of the general return; the exchange is an implementation detail.

**Typed frame view.** The register storage keeps a tail of 256 slots that own nothing past its logical end (its
physical capacity is the logical capacity plus 256 slots, 4 KiB on x86-64, reserved fallibly together with the logical
growth; every limit and the capacity policy below count logical slots only). The simple loop runs a frame of at most
256 registers through a fixed-length 256-slot view of the storage starting at the frame's base, so operands proven
below 256 at load time index it without a runtime bounds check; a larger frame runs an out-of-line instance of the same
loop over the checked view. The verifier excludes reads of slots that are not the frame's own, so the tail and the
slots above a small frame are never observed.

**Self-call switch window (EXPERIMENTAL).** An execution mechanism for self-recursive functions; no bytecode, verifier or
language change. Implementation: `compact::lower_fast`, `exec::self_call_entry`, `exec::run_switch_window`,
`exec::run_window_l`, `frame::HotSwitch`.

- *Load time.* A direct call that would become `CallFast` (proven boundary, non-generic callee, frame within the limit)
  and whose callee is the calling function is lowered instead to an extension entry with the same operands (callee
  frame size, argument base and count, destination, residue flag) plus the function's block bound `M` (below).
- *Entry.* The simple loop leaves at that entry like at any extension operation. The driver charges the call's step and
  its `argc` argument steps (metered), advances the caller's pc and runs the lean call entry (admission of call depth
  and aggregate registers, storage and record reservation; the same errors in the same order as `CallFast`); only then
  does it run the callee in the switch window. The first call of a recursion therefore always takes the driver's checked
  entry. A callee of more than 256 registers is not run in the window: nothing is done and the driver's loop runs it.
- *Window.* An out-of-line instance of the simple loop that holds the whole register storage, the frame stack and the
  heap (`HotSwitch`), with its own register allocation. It runs the instructions the simple loop runs, plus two
  in-place frame switches that keep the function (so the code stays the same): a **self call** and a **return to a
  frame of the same function**. A self call switches only if the callee needs no residue release (none of its
  registers inside the caller's window may hold a reference, and no ancestor window lies past the caller's end), has at
  most 256 registers, fits inside the current storage (no growth), the frame stack holds fewer records than
  `min(record capacity, max_call_depth)` (no record growth, depth within the limit) and the aggregate active registers
  stay within `max_total_registers`. A return switches only if the returning frame is an ordinary activation whose
  caller runs the same function, registered no cleanup entry, belongs to a function whose frames need no reference
  visit at return, the caller has at most 256 registers, and the destination slot owns nothing. Functions that open an
  upvalue return only through the general dispatch. Two of these conditions are not expected to refuse a return of
  verified bytecode, and are checked anyway (defense in depth; a refused return leaves the window for the driver):
  *registered no cleanup entry*, because the verifier rejects a `Return` while the frame holds registered entries, the
  compiler runs every entry before returning, and a `CleanupRun` destination places the function among those whose
  frames need a reference visit; and *the destination owns nothing*, because a function whose frames need no reference
  visit writes no reference into its registers, which rests on the soundness of the load-time reference-set analysis.
  These premises are argued from the implementation, not formally proven.
- *Fallback.* Any other call or return, any instruction the window does not run, and every switch that is not
  eligible leave the window at that instruction with nothing done (its pc stored, after the integrity check point of
  every exit); the driver then runs it exactly as without the window. In particular, a call that would reach the call
  depth or aggregate register limit is not switched: the driver's arm runs it and raises its error in its own order.
- *Admission without a failure path.* At the window's entry it is checked once that the cleanup stack's length and the
  storage's extent fit a `u32` and that the active registers are within `max_total_registers`, itself at most `u64::MAX / 2`; otherwise no call is
  switched. The cleanup stack is constant while the window runs and the storage never grows there, so for an eligible
  call every check of the lean call entry is known to pass, and the switch commits without a failure path.
- *Metering.* The unmetered instance does no accounting. The metered instance accounts by **blocks**: at load time each
  function gets `M`, the largest number of steps of a straight run from any pc to the end of its block (a branch, jump,
  call or return ends a block; an instruction that charges itself or leaves the window ends it before itself), from a
  fixed per-form cost table. A block starts only if the counter is at most `step_max − M`, so its steps cannot exceed
  the budget; they are added at the block's end, before an instruction that charges itself or leaves, or through the
  failing instruction on an error. When that test fails the window leaves at the block's start with nothing done and the
  driver continues from that pc with per-instruction charging, so the refusal happens at the same instruction with the
  same counter. Without a valid bound, or with a budget below `M`, the metered window does not run. After a switched
  self call (its `1 + argc` steps) the callee's first block test is made at once (the fused entry), without leaving the
  window's inner loop. The loop latch runs inside the window too: metered, its jump part is dispatched at `pc + 1` by the
  `Jump` arm; unmetered, the arm takes the backward jump itself.
- *Checks.* Debug and `shadow-evidence` builds re-check every switched call's boundary evidence inside the window,
  and re-check the frames the window enters and releases at their own site: a switched call's skipped residue
  registers own no heap reference, and a switched return (only for a function whose reference-register set is empty)
  leaves no heap reference in the released window. Both reset those registers to uninitialized, as the driver's shadow
  checks do at frame entry and release. Release builds without the feature contain none of these checks. Tests:
  `switch_window_shadow_tests.rs` (the re-checks are reached on every switched call and return; a planted
  reference-set error is caught at the window's return and, with that check skipped, at its entry; shadow on and off
  agree on the runtime conformance sources and examples).

Guarantee (tested): every switch performs the driver arm's charges, checks and effects in the same order, so result,
output, error, failing pc and final step counter are those of the driver path at every step budget
and at the call-depth and aggregate-register limits. Tests: `switch_in_loop_tests.rs`
(`switched_calls_and_returns_match_the_driver_arms_at_every_budget`,
`switched_calls_report_the_depth_limit_exactly_as_the_driver_arm`,
`switched_calls_report_the_aggregate_register_limit_exactly_as_the_driver_arm`,
`self_calls_and_same_function_returns_switch_in_the_loop_and_match_the_driver_arms_at_every_budget`,
`only_functions_with_a_proven_self_call_run_the_switch_window`,
`shadow_mode_rechecks_inside_the_switch_window_and_agrees_with_release`), `switch_window_admission_tests.rs`
(`admission_matches_driver`), `switch_window_depth_tests.rs` (`depth_admission_at_limit_matches_driver`),
`switch_window_cleanup_tests.rs` (returns under ancestor cleanup entries, every budget), `switch_window_frame_tests.rs`
(frames above 256 registers; `covered_blocks_run_in_the_metered_switch_window_and_count_exactly`;
`an_error_inside_a_covered_block_charges_through_the_failing_instruction`), `switch_window_fused_charge_tests.rs`
(`every_budget_exact`), `switch_window_latch_tests.rs`
(`the_switch_window_loop_latch_is_equal_to_its_parts_at_every_step_budget`) and `switch_window_move_tests.rs`. Intent:
a recursion's calls and returns stay in one loop instead of returning to the driver for each; this is an
implementation detail, not a performance guarantee.

**Direct record construction.** At load time, a `NewRecord` whose record type is named directly (`TypeRef::Instance`)
with at most four field registers, each below 2^16, becomes the compact form `NewRecK` (any other `NewRecord` stays
`General`). The loop leaves at it through `leave!` like `CallIndirect`, and the driver charges the instruction's one step
and runs one out-of-line helper that performs exactly the general path's steps — the fields duplicated in order (a fault
releases the duplicates), the record allocated and stored in the destination (its old value released) — with the same
errors and failing pc, without the general dispatch's decode of the original instruction. Generic and native calls, cleanup frames' returns and the entry frame's return take
the general path. (The integrated arity guard rejects
any mismatch; the general path rejects only more arguments than parameters — the difference is unreachable for
verified modules.) The storage's capacity follows an explicit
policy: it grows only after admission, by a fallible exact reservation to twice its capacity (at least 64 slots, so a small program reserves little more than it uses),
straight to `max_total_registers` once that target would exceed half the limit, so the requested capacity never
exceeds the limit and, while one growth copies, the old and new buffers together request at most 1.5 times the limit
(allocator overhead aside); a refused growth is the controlled runtime error `RegisterStorageUnavailable` (a resource
limit, distinct from `TotalFrameRegistersExceeded`), with nothing changed (the requested capacities assume the
allocator returns exactly the capacity reserved, which the tests check). Capacity is reclaimed when frames return:
once both the active registers and a slowly decaying recent peak of them (1/256 per return, in fixed point so that it
reaches zero) are below a quarter of the capacity, it shrinks to twice the larger of the two (at least 1,024 slots, or half
the register limit if that is smaller), so a peak falls below a quarter of the capacity after at most about 355 returns
without a deeper call: a longer unwinding is reclaimed as it unwinds, while repeated call patterns and shorter bursts
keep their capacity (and with no
further calls nothing is reclaimed until the run ends: the interpreter has no notion of idleness, and the command line
has no host that could report it — an internal `reclaim_idle` operation, which shrinks a quiescent context to its present
use while keeping the 1.5 times transient bound, is reserved for a future host with an event loop, not yet reachable);
frame records grow the same way (from 8 records, never above `max_call_depth`) and are reclaimed by the same horizon
(their own decaying depth peak, floor 64 records); a refused frame-record growth is the controlled runtime error
`CallStackUnavailable`, which leaves the frames, registers and active count unchanged (register capacity reserved by
the same call before the refusal may remain; the run ends). Both are freed when the run ends. Capacity is retained while frames are active or until that decay runs, never beyond the end of the run; resident
memory may stay higher than the capacity (allocator behaviour).
`Move` copies an inline value; for a heap value it duplicates the handle through the heap (a validated count
increment). It is never an ownership transfer. Arithmetic/comparison reuse `pura_bytecode::ops`, so const-eval and runtime share
one semantics. Typed operands are checked against the value's intrinsic tag at use
(`vm-type-safety.md`); a mismatch is a controlled `TypeError`.

## Heap and ownership

Heap objects (strings, records and enums with heap payloads, cells, closures, errors, lists, maps and sets) live in a
per-run slot table and
are reached through **branded, generational handles** that cannot be copied. Every duplication and release is validated
against the handle's brand, generation and liveness, so a stale or foreign handle is a deterministic integrity fault,
not undefined behavior. An object and its payload bytes are reserved before construction against `max_objects` and
`max_heap_bytes`, so a refused allocation constructs nothing. A count reaching zero destroys the object immediately
through an **iterative** cascade over the dying children (no native recursion, whatever the nesting depth). An invalid
edge **latches** an integrity fault: execution stops at the next check point (every exit of the simple-instruction loop
checks the latch before leaving), no further effect follows, and the run ends with `HeapIntegrity`. Freed slots are
reused lowest-first with a new generation; generations never reset.

**Compact instruction stream.** Each function's verified code is lowered, per run, into a stream of 16-byte entries
(one per instruction, the same pc): simple instructions get dedicated forms, fused sequences start at their first
instruction's pc, and anything else is a general entry executed by the general dispatch from the original instruction.
The stream is built from verified data only, charged to `max_decoded_bytes` before its allocation, kept alongside the
decoded instructions, and freed when the run ends.

**Extension tier.** Non-scalar operations that run often do not get arms of their own in the simple-instruction loop.
Load-time lowering (`ext::lower`, from verified code only) may turn an instruction into an extension entry
(`CInstr::Ext`): an operation slot, a one-byte label (the operation's family plus a contained-loop mark) and the
operands inline, in the same 16-byte entry and at the same pc. The simple loop has exactly one arm for all of them,
which leaves the loop through `leave!`; the driver then runs the operation out of line (`ext::step`): one step charge
(under a finite step policy), then a call through a 256-row table indexed by the slot, whose rows without an operation
fail with `HeapIntegrity`. Each operation calls the single implementation the general dispatch also uses. Three
families go through the table:

- **collection:** `IndexGet`, `IndexSet` and `Len`, run by the same collection implementation as the general dispatch,
  and the format 10–12 forms `CollKey`, `MapMatch` and `MapSetInt` (each in its own slot; a `CollKey` of
  `Set.contains`/`Set.insert` takes a separate slot whose operation is the typed `Int`-key path; a key of another type
  takes the generic member path);
- **member:** a `CallNativeT` of one of eight collection members with an inline result (`List.push`, the three
  `is_empty`s, `Map.contains_key`, `Set.insert`, `Set.remove`, `Set.contains`), lowered only when the site's argument
  count is the member's arity and its declared return type resolves to the member's result type. The operation
  repeats the typed native call's sequence for such a site: argument steps, the return-type resolution step, the
  argument reads, the integrity check, the member's single implementation, the return-type check, the write;
- **upvalue:** `GetUpval`/`SetUpval` (format 9), run by the general dispatch's own bodies. The simple loop and the
  switch window (below) run `GetUpval` in place, through the same step function, and read an open upvalue with a
  scalar content directly from its register (same step, value and register effect).

The integer bit operation `IntBits` (format 13) is not in this tier: it is a scalar operation with its own arm in the
simple loop, like `IntArith` — one step charged first, both operands read as `Int` (the tag check stays, because the
verifier may delegate it at a join), `ops::int_bits`, a shift-count error at the instruction's pc, `dst` written only
on success. It runs in every instance of the simple loop (typed and checked frame views, a contained loop's stretch
window, the switch window); its former slot `u8::MAX - 7` has no operation (reaching it is an integrity fault) and no
other slot moved. It observes the heap's integrity latch as the other scalar instructions do: at the loop's next check
point. The choice was measured: through the tier the operation cost about three times an `IntArith` at equal steps.
With the arm, no horizontal regression was confirmed in the measured workload families (wall-clock time over a family
of code placements); the observed differences were not attributed to a cause, as no hardware counters were available.

A fourth label marks a load-time-proven **self call** (below); it has no table row (reaching the table with it is an
integrity fault) and is run by the driver itself, because it needs the frame stack. Every reserved slot is distinct
from the member range and from every other (a compile-time assertion).

Anything else stays a general entry. **Contract:** an extension operation is exactly the operation the general dispatch
would run for the same instruction — the same step charges, error class and pc, ownership and reference-count effects,
and integrity check point. Which instructions are lowered, the families, slots and label layout are implementation
details. An extension operation that lies in a *contained loop* (a backward-jump range in which no entry leaves the
simple loop for a call, a return or the general dispatch) is marked at load time; such a loop then alternates between
the simple loop and its extension operations without returning to the driver. The marking pass uses a temporary of 4
bytes per entry, taken only if it fits in what `max_decoded_bytes` leaves and the allocator grants it; otherwise nothing
is marked and every operation runs alone, with the same results, so the pass never changes which programs are admitted.
The simple loop's machine code does not depend on how many families or operations exist behind the one arm.

**Preparation.** The work between verification and the first instruction — sizing, building the run's single type
resolver over the verified closed-type universe, checking the host catalog against the verified registry, the
reference-register sets, the compact stream (with extension lowering) and the constants — is charged to
`max_prepare_work` before each phase runs (`PrepareWorkExceeded`; checked arithmetic). Its storage reservations are
fallible (`try_reserve*`): a refused one is `HeapStorageUnavailable`, before any instruction runs, with every heap
object already built released. The type resolver is built with `TypeResolver::try_from_instances`
(`Verified::try_type_resolver`): every allocation of it is a `try_reserve`, so a refused reservation is
`ResolverBuildError::Storage`, which the VM reports as the controlled `HeapStorageUnavailable`, with no partially built
resolver and no later phase run (an identifier space that cannot be represented is `ResolverBuildError::IdOverflow`,
before any allocation). Allocations of the global allocator outside these reservation points still follow Rust's
allocation-failure contract (the process aborts).

## Native integration

Natives dispatch generically through a [`NativeHost`] table — **no per-native dispatcher change, no
`print` opcode**. Every native is **declared** in one place, the `pura-natives` crate: one row gives its key, group,
class (`Leaf` or `Unclassified`), catalog name and signature, and a `Catalog` is a selection of groups whose order
fixes the native indices. The bytecode registry (`NativeRegistry::of_catalog`), semantic analysis and the host are
all derived from the same catalog. A host is built only from a catalog (`NativeHost::of_catalog`, or
`NativeHost::with_services` when the catalog has kernel natives); each native's **Rust implementation** is bound in one
exhaustive `match`, so a native without an implementation does not compile: either an implementation in `pura-vm` (so
the VM stays frontend-independent) or, for a group whose provider is `Kernel`, a kernel injected by the host (below). The host is the single source of contracts: `host.registry_ref()`
yields the `NativeRegistry` to verify against, and `run` checks that the host's registry equals the verified one
(`has_registry`) **before** executing — the verified contract and the executed implementation are then provably the
same (`NativeRegistryMismatch` otherwise). A `CallNative` to an index with no implementation is a controlled
`NativeNotFound` (never a silent success). Adding a native = one catalog row plus one binding line; a native index
is a bytecode identifier, and a test pins the whole catalog text, so reordering or removing natives is a bytecode
format decision. Since format 13 every native and handle type also has an identity (catalog name + contract version)
in the registry, a module records the identities it was compiled against, and verification binds them before any
function is verified; registry equality includes identities, so a host whose natives are other operations with the
same signatures fails `has_registry`. The native call path itself is unchanged (no lookup per call).

**Native implementations and leaf natives.** An implementation receives its arguments as a shared slice of values
that are neither `Copy` nor `Clone`, and a context with no path to frames, code or the interpreter loop; these
properties are compile-time assertions. A **leaf** native runs to completion inside its call and never runs program
code, pushes or pops a frame, suspends or re-enters the VM. Its implementation is written against `LeafCtx`, a
narrower capability (typed heap reads, typed construction and the context's collection operations, which charge the
run's step counter and respect its limits; no output sink, resource table or disposal state), and is registered only
through the `leaf!` macro; a compile-time check over the whole catalog requires that a native is classified `Leaf`
exactly when its binding is a `leaf!` entry or a context-free collection member. For a `CallNativeT` of a leaf native
with at most four arguments, the argument window is **lent** instead of duplicated: after every check a duplication
would make, the values are moved out of the registers and moved back after the call, on success and on failure alike,
with no reference-count change and no allocation. Wider windows and other natives get duplicated arguments.

**Native signatures.** A catalog signature is written in one compositional vocabulary (`pura_natives::Shape`): leaves
(`Int`, `Float`, `Bool`, `String`, `Unit`, the prelude `Error`, a catalog handle type), type parameters, collections
over shapes, and — in the result only — the prelude `Option` and `Result` over shapes (the error of a `Result` is
always `Error`). There is no shape for "any value" and none for a function, so a native can never receive or return a
function value. The call form follows from the signature: leaf parameters with a leaf, `Option<leaf>` or
`Result<leaf, Error>` result and no type parameter use the ordinary `CallNative` (resolved against the module's
intrinsic instance); anything else — a collection result, a nested `Option`/`Result`, a generic member — uses
`CallNativeT`, whose declared result type the verifier checks against the signature. Build-time assertions in the
catalog crate refuse an ill-formed signature (parameter out of range, wrong collection arity, `Option`/`Result` in a
parameter, a `Result` whose error is not `Error`, a handle in a typed signature, nesting deeper than 4). The
conformance catalog carries test-only natives that demonstrate the composite forms (`test_split: String ->
List<String>`, `test_lookup: (String, String) -> Result<Option<String>, Error>`, `test_half: Float -> Float`); they
are not in the language catalog `pura run` uses.

**Opaque types.** The catalog declares two kinds of opaque types. *Resource* types are the handle types (acquired,
borrowed and disposed by the resource regime; no capability). *Value* types (`ValueType`) are immutable values with
exactly the capabilities their definition declares — today `Equatable` and `Printable` can be declared; `Hashable` and
`Comparable` are refused when the catalog crate is built because the VM does not hash or order opaque values yet. There
is no "any opaque" shape: a signature names one value type, and two value types are distinct types in every layer. An
opaque value is a heap object (`HObj::Opaque`) holding its type (the value-type id in the run's catalog together with the
catalog key whose definition declares the capabilities) and a closed payload (`OpaquePayload::Text` today; no
type-erased payload); it holds no handle and no other object. Natives build one only through typed constructors
(`new_opaque`, or `Out::Opaque` in typed construction): the ordinary call's return check compares the object's type with
the declared one, and typed construction refuses an opaque node of another type than the declared position's — both as
`NativeReturnContract`. A native reading an opaque argument checks its type (`ArgumentContract` otherwise). `==` on a
value type that declares `Equatable` compiles to `ValueEq` (equal when of the same type with equal payloads, a text
payload charged like a string); printing renders a text payload like a string (unquoted at top level, quoted when
nested) when the type declares `Printable`, and is refused with `NotPrintable` otherwise (the declaration decides, never
the payload). The conformance catalog's test-only value types are `TestPath` (`Equatable`, `Printable`) and `TestTag`
(no capability), with `test_glob: String -> Result<List<TestPath>, Error>`, `test_path`, `test_path_text` and
`test_tag`.

**Member owners.** A native member belongs to an owner type (`pura_natives::Owner`: a collection, `String`, a primitive,
`Error`, `Option`, `Result`, an opaque value type or a handle type) and is found by `Catalog::member(owner, name)` /
`Catalog::associated_of(owner, name)` / `Catalog::members(owner)`, which denote one native (its identity is imported like
any other). Member syntax in programs reaches collection members only; the conformance catalog's `TestTag.text` is a
member of a value type present in the table and not reachable from source. A native member of `Option` or `Result`
cannot be declared yet (their values cannot be native parameters).

**Typed construction of results.** A native whose result is composite describes it as a tree of plain Rust data
(`Out`: scalars, strings, a new `Error`, lists, `None`/`Some`/`Ok`/`Err`, opaque values) and the context builds the value against
the call's declared return type, node by node: a list where the declared type is a `List` (each element built against
its element type), a variant of the intrinsic `Option`/`Result` where the declared type is that instance (its payload
built against the instantiated payload type), a string where it is `String`, and so on. The tree names no type, and
it cannot carry an existing heap value, handle or function, so a native cannot choose what it is checked against or
smuggle a value of another type into a position. A tree whose shape differs from the declared type at any level is
refused with `NativeReturnContract` (an integrity failure) before the value exists; everything built for it so far is
released. Work is charged before the first object exists (one unit per node), each list's storage is admitted for
its exact length before its elements are built, and the recursion follows the declared type (whose nesting the
verifier bounds) and is also refused beyond 64 levels. The tree itself is built by the native in ordinary Rust memory
before the context charges for it, so it is for results of a bounded shape: a tree of more than 256 nodes is refused
(`NativeReturnContract`), and its texts are borrowed from the native and copied only after each is admitted (scoped
admission, below). A result whose size follows the input is built through a list admission instead (`test_split`,
`test_glob`).

**Scoped admission.** A native that builds an input-sized result admits its memory and work **before** anything is
built, and builds it only through the admission (`native::ctx::admit`). The builder *is* the admission: it owns the heap
reservation and borrows the run's heap mutably while it lives, so nothing else allocates through the native's context
meanwhile, and it cannot outlive the admission. Opening a string admission charges `work + cap` units (64 per step, as
collection operations), then reserves one object and `cap` payload bytes (`Heap::reserve`; a refusal changes no count),
and only then allocates the buffer, exactly sized. Appending past `cap` is an integrity failure of the native
(nothing appended). Finishing admits the momentary copy of the text into the heap's shared string (`Rc<str>` is built by
copying, so the buffer and the copy coexist: `Heap::admit_transient_bytes` checks that `len` more bytes fit beside what is
charged and reserved), then installs the object from the builder's own reservation (`Heap::alloc`: the reservation becomes
the object's charge, with no second admission and no window). Dropping a builder without finishing it drops the buffer and
then returns the reservation, so the heap's counts are as before. A list admission admits the list object and its storage
for exactly `len` elements (`list::new`), then admits each element before it exists; more elements than admitted are
refused, and a list dropped before it is finished releases itself and every element already pushed. The admission records
its events in test builds, which is how the tests show that the real natives and kernels take this path and in which order.
Sites that build a payload before charging it remain only where a structural limit bounds the payload (record and enum
fields, closure captures, error secondaries and weight, the print budget) — see the known limitations.

**Kernels implemented outside the VM.** A catalog group whose provider (`pura_natives::Provider`) is `Kernel` is
implemented outside the VM: the host injects a kernel set (`pura_vm::kernel::StdKernels`) when it builds its native host
(`NativeHost::with_services(catalog, HostServices { kernels, platform })`), and every kernel native of the catalog is
resolved to a plain function then, once. A catalog with kernel natives and no kernel set, or a set that lacks one of them,
is refused there (`HostError`), before any module is verified or run; `NativeHost::of_catalog`, the constructor without
injected services, returns the same `HostError::NoKernels` for such a catalog (no host is built, nothing panics).
A kernel native is a `Leaf` (catalog assertions: no resource handle anywhere in its signature, no extra arguments, and
parameters the kernel interface can read: `Int`, `Float`, `Bool`, `String` or an opaque value type). It receives a
`KernelCtx` and nothing else: typed argument reads (`arg_str`, `arg_int`, …, and `arg_bytes(i, ty)`, the shared bytes of an
opaque value of value type `ty`) and typed construction of its result (`ret_int`, …; `admit_str`, a string under scoped
admission; `ok_list(ty, len, work)`, an `Ok(list)` of opaque values of type `ty` whose wrapper and list storage are
admitted when it opens and each element when it is pushed, through a buffer the VM admitted; `ret_err(msg)`, the `Err` of a
declared `Result`). The context is sealed — no public constructor, no heap, frame, register, value, output sink, resource
table or platform service — and so are the proof of an installed result (`KernelValue`), the failure type (`KernelError`),
the builders and an element's buffer (`BytesWriter`). A kernel's result never leaves the VM: finishing installs it in the
call; a kernel that returns without installing one, installs two, installs one of another type than declared, or fails
after installing is refused (`NativeReturnContract`, or its own failure), and what it built is released. The VM checks the
returned value against the declared type again, as for every native. The call goes through the host's ordinary native
dispatch (one more arm in `NativeHost::call`, calling an out-of-line function), not through the instruction dispatch.

**Kernel arguments are checked before the kernel runs.** Before calling a kernel, the VM checks every argument against
the parameter type the native's catalog signature declares: a scalar or a string by its type, an opaque value by its
exact type (catalog id and key) in the host's catalog. An argument of another type — which the verifier can leave to this
run-time check, since it does not pin the concrete argument types of an ordinary native call — is refused
(`NativeArgumentContract`) before any kernel code runs, so a kernel never acts on an argument of the wrong type. The typed
readers check again.

**Opaque values across the kernel boundary.** A kernel names a catalog value type (`pura_natives::ValueType`) to read or
build an opaque value, and the VM resolves it against the host's catalog. Every value type declares its representation
(`pura_natives::ValueRepr`: a text or a byte string) and every value of the type has it: the typed constructors refuse
another representation, a type the catalog does not have, or a type other than the one the declared type has at that
position (`NativeReturnContract`, before anything is admitted). A byte-string type cannot declare printing. Equality of
opaque values compares type and bytes, charged like strings. The heap holds the payload as `OpaquePayload::Text(Rc<str>)`
or `OpaquePayload::Bytes(Rc<[u8]>)`; the object keeps its size (`HObj` 40 bytes, `Value` 16 bytes). The test-only kernels
over the byte-string type `TestBlob` (`test_blob_pack: String -> Result<List<TestBlob>, Error>` and
`test_blob_unpack: TestBlob -> String`, in the external kernel crate, with a binary format of that crate) are in a test
catalog (`Catalog::CONFORMANCE_WITH_KERNEL_VALUES`) that neither `pura run` nor the conformance language catalog selects,
so the native indices of those catalogs are unchanged. What this establishes is the mechanism — catalog-declared value
types with a declared representation in kernel signatures, typed construction at a declared position under scoped
admission, the argument check, identity bound by the module's imports; the construction positions offered today are the
ones these kernels use (`Ok(list)` of opaque values, `Err`, a string, a scalar), and other positions (a direct opaque result,
`Some`, nested collections, maps) and other representations are interface extensions over the same mechanism.

**Platform services.** `PlatformServices` is a separate capability that a kernel context never gives. It is a
foundation only: the trait has no method, no service is defined, the host retains nothing of what it is given, and no
native of any catalog uses it; there is no file, clock or network capability. An operation that needs a platform service,
or that changes the control of the run, is not a kernel of this kind. The workspace's kernel crate is `pura-std-kernels`
(today only test-only kernels of the conformance suite); the driver injects it, and no crate of the language core depends
on it.

**The trusted-kernel boundary.** Kernels are trusted implementation code of the project, compiled into the host; the
kernel interface is not a sandbox for arbitrary third-party Rust. The interface makes the intended use the only one that
compiles (sealed types, typed construction, scoped admission, no route to the heap, frames, the output or the resource
table), but safe Rust cannot prevent everything:

* **Leaks.** `std::mem::forget` is safe. A kernel that forgets a builder keeps its admission charged for the rest of the
  run (an over-charge: later admissions see less room; never an unaccounted allocation), and the builder's Rust buffer
  is leaked to the process. Every heap reservation is resolved inside the operation that made it, so a reservation still
  outstanding when the run ends is detected at teardown and the run ends as an integrity error (`HeapIntegrity`), even if
  the program completed. A forgotten list builder also leaves its list object charged until the heap is dropped at the
  end of the run, when its storage is freed. A kernel that forgets a shared argument (`KernelStr`, `KernelBytes`) keeps
  that text or byte string alive in the process after the heap released it: the one path where memory outlives the
  run's accounting, and only by explicit leaking code.
* **Declared work.** The work an admission charges is what the kernel declares plus the bytes it writes. The VM cannot
  measure a kernel's own computation; a kernel that understates its work, or loops, is a defect of trusted code.
* **No other effects.** A kernel cannot reach the run except through its context, cannot re-enter the VM or run program
  code (no shape names a function), and cannot fabricate a failure, a result proof or a context.

**Native-call context.** The context holds only borrows and plain values (`needs_drop` is false, asserted at compile
time), so building and leaving it runs no drop code; a disposer call lends the released resource slot it owns
instead of moving it into the context.

### Native boundary — responsibility matrix

Each native-call guarantee is owned by exactly one layer; registry equality alone is **not** proof of
implementation conformance:

| Guarantee | Owner | Enforcement |
|-----------|-------|-------------|
| Native **identity** (which impl runs) | VM | dispatch by `NativeIdx` into the host table |
| **Index in range** | Verifier | `CallNative` native index checked against the registry |
| **Arity** | Verifier | `argc` vs `NativeArity` (`Fixed`/`AtLeast`) |
| **Argument types** | VM / native impl | the verifier pins handle parameters and the capabilities of abstract and opaque arguments, not the concrete argument types of an ordinary native call → checked by the VM before a kernel runs (against the catalog signature), and by each VM-implemented native before its effects (`print` rejects a non-printable arg → `NotPrintable`; a resource native refuses a wrong argument before acquiring); typed-op uses are tag-checked |
| **Return type** (impl conforms to contract) | NativeHost | `call` checks the returned value's tag against `sig.ret` → `NativeReturnContract` |
| **Registry compatibility** | VM (boundary) | `host.has_registry(verified.natives())` (registry equality) before execution → `NativeRegistryMismatch` |
| **Missing implementation** | NativeHost → VM | `call` returns `None` → `NativeNotFound` (never a silent success) |
| **Controlled failures** | native impl → VM | `NativeFailure` mapped to a typed `VmError` with `{func, pc}` |

Native argument *types* are checked by the native implementation because the registry does not pin them
(the verifier records a `CallArgumentTypes` obligation). This matrix does not add any public test-only API.

### `print` (MILESTONE_0 §9.1)

Variadic 0+ printable args (`Int`/`Float`/`Bool`/`String`), single-space separated, newline
terminated; `print()` writes an empty line; returns `Unit`. Deterministic, locale-independent; `Float`
uses Rust's shortest round-trippable `Display`, which yields `NaN` / `inf` / `-inf` / `-0` exactly as
required. Output goes through an injected `std::io::Write` sink (Reuse First); a write failure is a
controlled `OutputWriteFailed` (no Rust panic). **Already-written output is not rolled back** when a
later failure occurs — an external effect that happened, happened.

**Output limits and accounting.** Each argument is written only once it is fully formatted, so a formatting or resource
failure writes nothing of that argument (earlier arguments stay written; pending cleanups still run). The limits of one
argument, each checked before the text it guards is produced:

| Limit | Value | Bounds | Failure |
|---|---|---|---|
| print depth | 128 nested values | the recursion of the formatter | `FormatLimitExceeded` |
| print work | 2^20 visited values | the number of values rendered | `FormatLimitExceeded` |
| print bytes | 16 MiB (16,777,216 bytes) of formatted text | the rendered size, and with it the temporary formatting storage | `FormatLimitExceeded` |

**Records with private fields.** A record whose definition has a private field (format 13, `bytecode-encoding.md`)
renders its public fields in declaration order followed by `..`: `Date { label: "x", .. }`, or `Counter { .. }` when
every field is private. A record without private fields renders as `Type { field: value, … }`, unchanged. The
formatter walks only the public positions (kept precomputed in the definition's `FieldVisibility`), so a private
field costs no print work, no output bytes and no visit of its value: a value held only by private fields is never
traversed, and a value that is not printable (a cell, say) may sit in a private field of a printed record. The print
work of a record is one unit plus the work of its public field values. This keeps program output from exposing or
freezing a type's representation; it is not a confidentiality mechanism (equality still compares every field, and
privacy itself is a compile-time access rule).

The byte limit exists because the value count does not bound the rendered size: a value whose fields share one large
string renders that string once per occurrence, so a small heap graph can render to a text far larger than itself.
Formatting storage is reserved fallibly and never requested beyond the byte limit (a refused reservation is
`HeapStorageUnavailable`); one argument's text is held at a time. A top-level `String` argument is written directly
from the heap: it is not copied, and the byte limit does not apply to it. A nested string is admitted at its minimum
quoted length (its bytes plus two quotes) before it is scanned for escapes, then at its exact escaped length.

Under a finite step budget, `print` also charges its **output volume**: the argument step of the instruction covers the
first 64 bytes of each argument, and every further started 64-byte block costs one step, charged before its first byte
is produced (for a nested string, before it is scanned). Output of at most 64 bytes per argument is charged exactly as
the instruction alone; a program's total output is bounded by its step budget. The weight of a printed `Error` is
charged when the error is met, before it is rendered. Ordinary execution charges nothing, and its output is an
unbounded stream.

## Floating-point conformance

Distinct Float concerns, kept separate so none is over-claimed:

- **Numerical equality** (`==`): IEEE — `NaN != NaN`, `+0.0 == -0.0`. Used by `FloatCmp`/`FloatArith`.
- **IEEE classification**: the `print` contract (§9.1) is defined by **classification**, not a bit
  pattern — `NaN → "NaN"`, `+∞ → "inf"`, `-∞ → "-inf"`, negative zero `-0.0 → "-0"` (distinct from
  `0`). This is the **normative** Float output guarantee.
- **Signed zero**: preserved end to end (`-0.0` keeps its sign bit; distinct from `+0.0` in the
  constant pool, which dedups by bits).
- **NaN representation / bitwise identity**: the constant pool stores floats **by bits**, so within a
  **single run on one platform** const-eval and the VM compute identical NaN payloads — the
  differential test compares floats **bit-exact** for that reason. This is a **same-platform,
  same-computation** property, **not** a cross-platform guarantee: a specific NaN payload is **not**
  promised across architectures. Only the **classification** (that it is a NaN, printed `"NaN"`) is
  normative. No spec claims a cross-platform NaN bit pattern, and none is introduced here.
- **Platform-dependent behavior**: IEEE-754 binary64 operations are well-defined; NaN *payloads* and
  any non-754 behavior are not relied upon.

Independent expectations exist for both planes: const-eval evaluates Float constants (pool, by bits)
and the runtime computes the same via `pura_bytecode::ops::float_*`; the differential checks they agree
bit-exact on one platform, and `print` tests fix the normative classification strings.

## Constant materialization

The constant pool is materialized **once per run** into the run's heap, after the entry frame is admitted (so every
error reported before the first instruction keeps its precedence) and charged to `max_decoded_bytes`. `LoadConst` of a
string duplicates its heap handle (a validated count increment); a scalar is copied, and a small `Int` constant is
carried inline by `LoadIntK`. Constants are released explicitly when the run ends.

## Failure semantics & resource safety

Typed `VmError`, each with `{func, pc}` where applicable: `IntOverflow`, `DivByZero`, `RemByZero`,
`TypeError`, `UninitializedRegister`, `FrameTooLarge`, `TotalFrameRegistersExceeded`, `RegisterStorageUnavailable`,
`CallStackUnavailable`,
`CallDepthExceeded`, `StepBudgetExceeded`, `OutputWriteFailed`, `NativeNotFound`,
`NativeRegistryMismatch`, `NotPrintable`, `NoEntryPoint`, `IndexOutOfBounds`, `KeyNotFound`,
`CollectionModifiedDuringIteration`, `KeyWorkLimitExceeded`, `CollectionLengthExceeded`, among others (the heap,
decoded-data, preparation-work, equality, key-work and resolution limits, storage unavailability and heap integrity;
the complete set is `VmError`). These are **controlled
language failures** —
never a Rust `panic!`, `abort`, or UB. An internal invariant break (a verifier/VM bug) would be a Rust
panic; `abort`/process kill and true OOM are external and **not** recoverable (no universal-recovery
promise). Values carry no drop glue: every frame, cleanup entry, constant and handle is released **explicitly** through
the heap on every exit path (normal return, arithmetic/type/native/output failure, budget/limit rejection, deep
recursion). After a latched heap integrity fault they are discarded without touching the heap and the run ends with
`HeapIntegrity`. The aggregate register counter is updated consistently on push/pop, including rejected pushes.

## Resource limits (layer 4)

`Limits` bounds the VM's own memory/CPU — **distinct** from the decoder's load limits and
the verifier's budget, and **not** a security sandbox. Fields, provisional defaults and supported ceilings:

| Field | Default | Supported range |
|---|---|---|
| `max_frame_registers` | 4,096 | 0 … `min(max_total_registers, 2^27)` |
| `max_total_registers` | 1,048,576 | 0 … 2^27 |
| `max_call_depth` | 1,024 | 0 … 2^22 |
| `steps` | `StepPolicy::Ordinary` | `Ordinary`, or `Finite(StepBudget)` with a budget of 0 … 2^62 |
| `max_eq_work` (per comparison) | 2^20 | 0 … 2^26 |
| `max_resolve_work` (L13, per runtime type-resolution site) | 2^20 | 0 … 2^26 |
| `max_key_work` (per keyed collection operation; `KeyWorkLimitExceeded`) | 2^20 | 0 … 2^26 |
| `max_objects` (live heap objects; `ObjectLimitExceeded`) | `u32::MAX` (unbounded) | any |
| `max_heap_bytes` (heap payload bytes, charged by allocated capacity; `HeapBytesExceeded`) | `u64::MAX` (unbounded) | any |

These are the library's defaults (an embedder chooses its own limits). The `pura run` command line applies finite defaults to `max_objects`, `max_heap_bytes`, `max_call_depth`, `max_prepare_work` and `max_decoded_bytes` ([cli-reference.md](../cli-reference.md#resource-limits)).
| `max_decoded_bytes` (per-run decoded program data: the compact instruction stream, reference-register sets and constant table, charged before each is built; `DecodedBytesExceeded`) | `u64::MAX` (unbounded) | any |
| `max_prepare_work` (per-run preparation work before the first instruction: one unit per function, closed type, host native and constant, and one per instruction for each of the reference-register sets and the compact stream; charged before each phase; `PrepareWorkExceeded`) | `u64::MAX` (unbounded) | any |

plus the cleanup, error, report and handle limits of v6. Every limit is validated before the run does any other work;
a value outside its range is `UnsupportedLimit`, never clamped. The aggregate register default is **independent** of
the per-frame and depth caps (it is smaller than their product, 4,194,304), bounding total register memory at
1,048,576 × 16-byte slots (16 MiB on x86-64); ratified provisionally (revisable per milestone). A frame may not be
larger than the aggregate. Every frame (the entry frame, direct, indirect and generic calls, closures and cleanup
closures run while unwinding) is **admitted before its registers are allocated**: frame size, call depth, then the
aggregate of active registers, so a refused call allocates nothing beyond the limits. Sizes are computed
with checked / 64-bit arithmetic and validated **before** allocation.

**Frame admission.** Before the first instruction, every function's register window is checked against the run's
`max_frame_registers` (the default, or the host's own configuration): a program with a function that cannot run under
it is refused with `FrameTooLarge` before anything executes, whether or not that function would be called. The check
is repeated when each frame is admitted (defense in depth).

**Step policy.** `StepPolicy::Ordinary` (the default, and `pura run` without `--max-steps`) has no cumulative
instruction ceiling and does no step accounting: a program runs until it finishes, fails or is stopped, under every
other limit. `StepPolicy::Finite(budget)` (explicitly requested by a host, or `pura run --max-steps N`) counts **every**
dispatched instruction across the whole execution (including calls/recursion), never reset per frame, and
`StepBudgetExceeded` ends the run when a charge would take the count past the budget. A `StepBudget` is valid by
construction (`StepBudget::new` refuses values above 2^62), and every charge uses checked arithmetic: an overflowing
charge is exhaustion, so the budget can never wrap, renew or be disabled. A budget of 0 stops before the first
instruction. The interpreter is compiled once per policy from one body, so both modes execute the same instruction
semantics; only the per-instruction charge differs.

Under a finite budget, operations whose work is proportional to an operand also charge that work, before it is
performed: argument windows of calls, type arguments, closure captures, runtime type resolution, error aggregation,
the cleanups unwinding runs or discards, the weight of a printed error, and comparisons. A `StrEq`, `ValueCmp`,
`ValueEq` or `CompositeEq` of `U` work units costs `max(1, ceil(U / 64))` steps in total, its own dispatch included,
where a unit is one visited value pair plus `min(len_a, len_b)` per string pair (the same unit the per-comparison
`max_eq_work` budget counts). Comparisons of at most 64 units therefore cost one step. In ordinary execution the same
operations are bounded by their per-operation limits (`max_eq_work`, `max_resolve_work`, the cleanup, error and
formatting limits). A step budget bounds instructions and comparison work, not wall-clock time. The number of steps a
source program takes is a property of the bytecode the compiler generates for it, not a guarantee about its source: it
changes when code generation changes (register reuse, direct writes and loop constants made most programs take fewer
steps; a loop that runs zero times takes up to 8 more, its constant loads).

### Provenance of the defaults

The defaults are **provisional admission values**, chosen when each limit was introduced and kept configurable. No
numerical derivation was recorded for them; the absence of one does not mean a limit is unnecessary. What is known:

| Limit | Default | Purpose | Evidence | Review |
|---|---|---|---|---|
| `max_frame_registers` | 4,096 | bounds one frame's allocation before it is made | a frame costs 16 bytes per register plus a 40-byte record (x86-64); long expressions use one register per operand, so about 2,000 operands fit | at the next register-allocation change (register reuse) |
| `max_total_registers` | 1,048,576 | bounds the memory of all active frames (16 MiB) | a 1,000-register frame costs about 16 KB of slots | with the call-depth review |
| `max_call_depth` | 1,024 | bounds the frame stack: frame records (40 bytes each on x86-64, plus an auxiliary entry for generic, indirect or cleanup activations), per-frame state and the work of unwinding grow with depth independently of registers | measured: narrow frames cost little at this depth; register memory is also bounded by the aggregate register limit, which does not bound frame records or unwinding work; the limit is binding for deeply recursive programs | kept for this phase; reassessed before the end of the Alpha phase with deep-recursion and unwinding measurements |
| `max_eq_work`, `max_resolve_work` | 2^20 per operation | bound the work of one comparison or one runtime type resolution | the same unit as the print work limit; none of the benchmark workloads reaches it | when collections are introduced |
| step budget | none (ordinary); explicit when finite | bounds total instructions when a host asks for it | the previous default of 10^8 steps stopped ordinary programs after about a second of simple loops | — |
| diagnostic budget | 100 per compilation | bounds stored diagnostics | warnings beyond half of it are counted, not stored | with diagnostic localization |

## CLI (`pura run file.pr`)

Reads the source, runs the pipeline + VM, writes program output to **stdout** and diagnostics to
**stderr**, and exits `0` on success or non-zero on failure (`RUNTIME_ERROR=1`, `COMPILE_ERROR=2`,
`USAGE=64`, `INPUT_ERROR=66`). Compile diagnostics reuse `Diagnostic::render` (`file:line:col` + source
line + caret). Warnings of a successful compilation are rendered on stderr the same way, before verification
and execution; they change neither the exit status nor stdout. Runtime errors render with a source location **only** when the source map provides one —
never fabricated; errors without a single-instruction span render without a location. Handles a missing
file and invalid UTF-8. `.pr` is the official extension. `main`'s normative signature is unchanged.

## Resolved generic sites

A generic call resolves the callee's type arguments and parameter types under the caller's activation environment,
and the return of a generic activation resolves its declared return type under its own; both are pure functions of
the verified module and of that environment. A run keeps the results in a direct-mapped table of 64 entries keyed by
function, instruction and kind (call or return) and validated by the identity of the environment (the entry holds the
environment's reference count, so that identity cannot be reused while the entry exists); a hit is charged exactly
the resolution work it stands for, so a finite step budget is exhausted at the same instruction with or without the
table. Only resolutions whose environments and parameter list have at most 16 items are kept, so the table retains at
most 34,304 bytes on 64-bit targets whatever the program; it is allocated at most once per run, fallibly (after a
refused allocation the run resolves every site afresh), and freed when the run ends. The byte bound counts the
table and the vectors it keeps alive, not allocator overhead. A collision replaces the older entry.

## Function values (format v5)

A plain function value is a function index, its signature identity (its runtime type) and an interned
type-environment id for its canonical type arguments (no heap value). `MakeFunc` costs `1 + n_targs`
steps, plus the resolution of its type arguments and signature (one L13 site, also charged to steps); for a
non-generic function the signature identity was resolved once by verification. `CallIndirect` costs like `Call`:
the argument window plus the callee's environment, charged before any argument is read; it checks every argument
against the callee's signature identity (constant-time comparisons) before the frame exists, and the callee's own
return check covers the result. `LoadSelf` yields the active plain function value. Equality of two plain function
values compares the function index and the interned environment id (constant time) and is charged `1 + n_targs`
equality-work units, never an environment traversal. A function value prints as `<fn(P…) -> R>`, rendered from its type (one
print-work unit per rendered type node). Indirect recursion uses the VM's frame stack and is bounded by
`max_call_depth`.

A **closure instance** is a heap object created by `MakeClosure`: its fields are copies of the captured values,
fixed at creation, and its identity is that allocation — two evaluations of one literal are distinct instances,
also without captures, and a closure never equals a plain function value. Closure equality is one pointer
comparison (one equality-work unit). `MakeClosure` costs `1 + n_caps + n_targs` steps, charged before the captures
are read or the instance is allocated. A closure is called only through `CallIndirect`, which runs its closure body
with the instance held by the new frame: `GetCapture` copies a slot from it (one step), and `LoadSelf` yields it.
The frame holds the instance for the duration of the call; nothing stores it into a heap object, so calling a closure
or naming itself never creates a reference cycle. Releasing a closure releases its captured values through the same
iterative destruction engine as composites, so long chains of closures that capture closures are released without
native recursion.

A **cell** is a heap object with one field, created by `CellNew` and shared by the closures that capture a mutable
binding. `CellGet` copies its content and `CellSet` replaces it (one step each); the previous content is released by
the iterative engine. Cells are never compared or printed; they are released like composites.

**Collection key operation (format v10, EXPERIMENTAL).** `CollKey` runs the catalog member's own implementation
on the collection and key read from their registers, with its base step and the member's metering, errors and
mutation. When its result register is neither operand, it first releases that register's previous content (by writing
`false` to it); the generic form released it when it copied the receiver into the window base, which is the result
register, before the key was evaluated. Between those two points only the key is evaluated, and an admitted key runs
no Pura code, allocates nothing, writes no local and checks no limit except the step budget; a step-budget fault runs
no cleanup, and a controlled panic pops the frame (releasing every register) before any cleanup runs. So no
allocation, limit check or Pura code observes the two forms' register states differing. A temporary receiver, which
the compiler places in the result register, is a different release: it is read by the operation and released by the
result write after it, as the generic form's window copy is; so is a key held in the result register (hand-written
bytecode only). The result is written only on success; what the result register holds after a refusal (`false`, or the
operand it aliases) is never observed, because a resource-limit or integrity termination runs no further code and a
controlled panic (a key-work refusal) releases the frame's registers before any cleanup runs.
`List.push` (format 11) takes the same path with the pushed value as its key operand; its result is `Unit`.

**Map match and typed map index write (formats v11 and v12, EXPERIMENTAL).** `MapMatch` runs the catalog's `Map.get`
or `Map.remove` on the map and key read from their registers, with the member's base step, key-work and table-work
metering, removal and errors, then tests the variant of the `Option` it would return without building it: the
admission of that `Option` object is still checked, before anything changes, so the same object and byte limits refuse
it at the same point; a present key's value (an inline scalar) is written to `dst` and execution falls through, an
absent key continues at `none`. `MapSetInt` runs exactly the map case of `IndexSet` (charges, insertion order,
replacement in place, accounting and errors) on a `Map<Int, V>` with an inline scalar `V`. Both run through the
collection backend (with its `Int`-key fast paths) and write nothing on a refusal.

**Open upvalues (format v9, EXPERIMENTAL).** A captured `var` lives in a register of its declaring frame. `UpvalOpen`
creates (or reuses — one per variable) an `OpenCell(abs)` heap object naming the register's absolute index in the
run's register storage, recorded with a counted reference in the run's open list (ordered by frame: a frame's entries
are the list's tail at or above its base). `GetUpval`/`SetUpval` reach the register through the closure's cell slot
(the declaring frame lies below the closure's window); the declaring function itself uses the register directly.
Closing replaces the object in place by `Cell(value)`: `UpvalClose` with a copy, and every frame exit — the general
return (functions with `UpvalOpen` are never lowered to the integrated or lean returns), the unwinding's frame release
(`release_top`) and the teardown — by moving the value out of the register before the window is released. A register
that is not a value when it is closed latches a heap integrity fault (verified code never reaches it).

## Errors, cleanup and native resources (format v6)

**Limits.** Five limits are added, each validated before execution against its supported range (a value outside it
is `UnsupportedLimit`, never clamped): `max_cleanup_entries` (default 65,536; `0..=1,048,576`),
`max_error_secondaries` (64; `0..=4096`), `max_error_weight` (4096; `1..=1,048,576` — a single error weighs 1, so `0`
is refused), `max_report_secondaries` (64; `0..=4096`) and `max_handle_slots` (65,536; `0..=1,048,576`). They bound
the counted structures; they do not promise an absolute heap bound.

**Error values.** An `Error` is immutable and reference-counted: a message, the stored secondary errors (at most
`max_error_secondaries`), and a count of omitted ones. Its **weight** is its node count with multiplicity (checked
arithmetic) and is at most `max_error_weight`; `ErrAppend` stores the secondary only if both limits allow it, and
otherwise counts it as omitted. Its **text bytes** (message bytes with multiplicity) are not limited — a message's
length is not, and a shared message counts once per occurrence — so they saturate at `u64::MAX` (a lower bound, shown as
"at least") and every budget comparison they enter fails closed. Releasing an error is iterative. Printing an error first
charges `weight + text bytes + 16 × weight` work units against the print work budget, then renders the message, the
stored secondaries as ` (also: s1; s2)` and ` (and N more)` for omitted ones, by an explicit walk (no recursion) whose path
is bounded by the print depth limit; a secondary nested deeper than that limit fails the print with no output for that
argument. The charge is a work budget, not a byte count: separators and markers can take up to 33 bytes per node, so the
text of an accepted error is at most `text bytes + 33 × weight` bytes (less than twice the budget). `print` also charges
the weight of every `Error` an argument contains (top-level or nested in a composite) as execution steps, before that
argument is written.

**Handle table.** Each run owns a table of `max_handle_slots` slots. A handle is a (slot, generation) pair of a
handle type; generations start at 1 and a slot whose generation would overflow is retired. Acquisition reserves a
slot before any host effect, performs the acquisition, then either occupies the slot (issuing the handle) or rolls
the reservation back, so a failed or exhausted acquisition leaves no slot in use. An exhausted table is the `Err` or
`None` of a `Result`/`Option`-returning native and a resource-limit termination for a native returning a bare handle;
a failed acquisition of a bare handle is a controlled panic. Disposal invalidates the slot before the host release;
disposing a stale handle succeeds and does nothing (at most one effective disposal); using a stale handle is a
controlled failure of the operation (`Err` from a `Result`-returning native, the controlled panic `ResourceStale` from
an infallible one). The VM itself releases a handle's slot **before** calling any disposer — when a disposal entry runs,
while unwinding, and when the program calls a disposer directly — and hands the released state to the disposer, which
is the only way it reaches the resource; a stale handle hands over nothing. Remaining resources are released when the
run ends.

**Cleanup entries.** Each frame has a segment of the run's cleanup stack. `max_cleanup_entries` bounds the **live**
entries of the run — registered, or being run — and is checked before an entry, or the closure instance it holds, is
allocated; exceeding it is a resource-limit termination. `CleanupRun` removes the most recent entry of the current
frame before running it, so an entry never runs twice: a closure entry runs as a zero-argument call of its instance
(the entry stays live until that call returns), a disposal entry calls its disposer with the handle. Returning with
registered entries is impossible in a verified module and refused defensively.

**Unwinding.** A controlled panic unwinds: frames are removed from the top, each one **popped first** (its registers
released), then its cleanup segment is detached and its entries run last first — a disposal synchronously, a closure in a
frame of its own that runs like any code. The unwinding state (the report and its levels) is owned by the VM outside every
frame. A cleanup that returns `Err` while unwinding is recorded as a secondary failure; a cleanup that panics is recorded
too, and a nested level first unwinds that cleanup's own frames (from its frame, inclusive) before the enclosing level
continues — unless the current level has nothing pending, in which case it simply continues itself (its next steps are
the same), so every level below the top holds a pending entry and there are at most `live entries + 1` levels. The
detached entries of all levels share one stack (each level owns a contiguous run of it). Detaching a segment costs one
step per entry, charged before the move; invoking an entry costs like a call. Detached and running entries stay counted
in `max_cleanup_entries`. Memory: the cleanup stack and the detached-entry stack each hold at most
`max_cleanup_entries` entries; like any vector their capacity keeps its historical peak and grows geometrically (with
the current toolchain at most `max(4, 2 × peak)` entries), so the retained capacity follows the peak of live entries,
not their current number. This describes the counted structures, not an absolute heap bound. A panic raised by a
cleanup run on an exit path records the error that was in flight (`CleanupRun`'s context) in the report. A
resource-limit or integrity failure ends the run immediately, also while unwinding: the remaining entries do not run. The run ends with exit status 1; the report
lists the primary failure (with its source location when known), the context, the recorded secondaries (at most
`max_report_secondaries`; the rest are counted) and the failure that stopped the unwinding, if any. `Error` values in the
report share one presentation budget per report: 2^20 work units (the print charge of each error, deducted before it is
expanded, in report order: the context, then the stored cleanup errors). An error whose charge does not fit what is left
(or that is nested too deeply) is shown as the first 256 bytes of its message, cut back to a character boundary, with its
weight and byte total; this fallback is bounded on its own and does not use the budget. So the expanded errors of a whole
report take less than 2 MiB, each other entry is one bounded line, and the report holds at most
`max_report_secondaries + 1` errors. Each line is written as it is rendered, and writing stops at the first failed write.
This budget is separate from the execution step budget; rendering a report runs no program code. Each located entry
(the primary, each cleanup that panicked, and the failure that stopped the unwinding — at most
`max_report_secondaries + 2`) shows its exact `file:line:col`, at most 256 bytes of its source line in a window around
the location (cut on character boundaries, `…` marking cut text), and a caret line bounded by that window; a line that
fits is shown whole, as before. The caret line counts the span in bytes and indents in characters: its length is
bounded, but for text with multi-byte or wide characters the carets are not aligned to display columns and may extend
past the excerpt as displayed. Within one report, each source line's bounds are found once and each distinct location's
column is counted once. So a report is at most about `(max_report_secondaries + 2) × 2 KiB` of located entries
(plus the file name), the expanded errors (under 2 MiB) and one bounded line per other entry.

**Termination classes.** Every runtime failure has a class: a **controlled panic** (e.g. arithmetic overflow, a
failed acquisition, a stale use, an index out of bounds, an absent key, a collection modified during iteration, an
exhausted key-work budget), a **resource-limit** termination (a finite step budget, call depth, frame registers,
resolution work, live cleanup entries, an exhausted handle table, a collection at its element cap) or an **integrity** failure (a verified contract
found violated, or execution could not start).

## Collections and weak references (format v8)

The collection instructions run through the general dispatch as one out-of-line call each (`coll_ops`), over the
collection backend (`collections/`). The verifier has established every operand's exact type, so the VM reads only the
object's kind from the heap; a kind other than the verified one is an integrity fault (`HeapIntegrity`).

**Representation.** A `List` is an accounted buffer of values (16 bytes per element on x86-64) plus the high half of
its 64-bit structural generation; its stored charge is the admitted capacity × 16 bytes. A `Map` or `Set` is one body
holding **dense insertion-ordered slots** and a two-part key index: slot `i` holds entry `i` and its index node.
Insertion order is the order of the live slots; replacing a map value keeps the slot and the stored key; removal leaves
a **hole** (which owns nothing) and reinsertion appends. Maintenance — compaction, growth and shrink — moves live slots
in ascending order and relabels them without changing the index's shape, so an insertion replays its recorded search
path without comparing keys again. The canonical key order (`Int` numerically, `Bool` with `false < true`, strings
bytewise, records and enums by type, variant, then fields) is internal and never observable.

**Key index (EXPERIMENTAL).** An `Int` key is placed in an ordered compact **hash index** of `2^b + W − 1` positions of
8 bytes (`W = min(32, 2^b)`; `b = idx_bits(cap)`, the smallest exponent with `2^b ≥ max(8, cap + ⌈cap/2⌉)`, at most 31), with a
fixed, unseeded bijective hash, when its probe window has room; every other key, and an `Int` key that does not fit,
goes to the **overflow index**, a balanced (AVL) tree over the canonical key order. The same index buffer can instead be
**direct-mapped** (position `p` holds the slot of key `p`): a table enters direct mode at a re-layout of its index when
its overflow tree is empty and every live key is an `Int` in `[0, 2^b + W − 1)`, and an `Int` key outside that range
turns it back into the hash mode in place. The index is best effort: a growth admitted for its slots but not for the
bytes of its larger index keeps the current index, so the exponent can stay below `idx_bits(cap)` until a later
re-layout installs a new index. A direct table in that state can hold more keys than its exponent's own capacity, and
an out-of-range key can then find the hash layout of that exponent unable to hold the keys: the conversion is
abandoned, the key goes to the overflow tree, the index stays direct and the conversion is not retried until the next
re-layout (`collections/direct_conversion_failure_tests.rs` reaches this with real keys under a byte limit and checks
membership, absence, accounting and the fallback). The hash and direct layouts use the same positions, so the same
admitted and retained bytes, with one exception: the **larger direct index**. At an unclipped growth (a growth to at least
`cap + max(⌈cap/4⌉, 4)` slots, the only kind that is not capped by the element limit), when the overflow tree is empty,
every live key is an `Int` below the range of exponent `b + 1` and some live key is not below the range of `b` (so the
table would stay in hash mode at `b`), with `5 ≤ b < 29`, the growth installs the index of exponent `b + 1` so the table
enters direct mode now. The larger index is admitted before it is allocated, like any index; if that admission is
refused the growth installs the index of exponent `b` exactly as without the rule. Memory trade-off: such a table
retains `8·2^b` more index bytes, about 12–24 bytes per slot of capacity, less than twice the index it replaces; the
bytes count against `max_heap_bytes`. Outcomes at the heap-byte admission limit can differ (a program running close
to its heap-byte limit with large `Int`-keyed maps can reach `HeapBytesExceeded` earlier, at another point); apart from
that, steps, key work, object counts, results and errors are unchanged. Deciding the rule reads the live keys once (no comparison, no allocation) at the
growth, whose rebuild already passes over every slot and is paid by the amortized per-insertion charge; a growth capped
by the element limit, which charges its rebuild explicitly, never takes the larger index.

**`Int`-key paths (EXPERIMENTAL; implementation detail).** Map reads, index writes and removals, and set insertion and
membership with an `Int` key (from the extension tier, `CollKey`, `MapMatch`, `MapSetInt` and the fused `Option`
match) take flattened forms of the general search: the same key pre-walk, key-work units, probe, step charges, checks
and refusal order, with the outcome kept as a slot index and the commit made in place. In direct mode a lookup is one
bounds check and a stored-key check, a write or removal skips the search of an empty overflow tree, and a table whose
overflow tree is empty compacts in one pass. A growth of a table without holes keeps every slot at its own position,
so the slot numbering, relabeling, entry moves and index remap are identities and are skipped. Paths that do not build
the `Option` the general operation would return (the scalar read, the direct removal of an absent key) still make its
admission check — object count, then bytes, then the backing growth, the same function `reserve` uses — without
recording a reservation. Each path is compared with the general path in the same binary — end to end for programs
(result with its error and pc, output, exact step total, and the outcome at every swept object, heap-byte, step and
key-work limit) and, for table maintenance and admission, on the internal state (layout, index, counts and accounting) after every operation — and
each test proves the new path ran: `set_key_int_tests.rs`, `map_flat_write_tests.rs`, `map_direct_fast_path_tests.rs`,
`map_direct_index_tests.rs`, `collections/direct_compaction_tests.rs`, `collections/dense_rebuild_tests.rs`,
`collections/flat_get_overflow_tests.rs`, `collections/set_insert_int_charge_tests.rs`, `rheap/tests_transient.rs`;
across every path at once: `collection_paths_tests.rs` (iteration errors, index-mode transitions at every prefix,
admitted operand aliases), `collections/insertion_path_tests.rs` (growth plans, allocation refusals and the step ×
key-work grid at the table level) and `combined_workload_tests.rs` (expected outputs and exact limits).

**Capacity policy.** A list grows geometrically. For a map or set, an insertion of a new key first decides its
maintenance, before anything changes: if the holes are at least a quarter of the capacity, the table is **compacted**;
otherwise it **grows geometrically** to the first candidate capacity whose new buffer fits the remaining heap
byte headroom (the old buffer stays charged until the new one is installed), falling back to compaction when holes
exist and no growth fits. Every candidate is capped at the element limit (`2^32 − 2`) and computed with checked
arithmetic. After a removal, a table of capacity at least 16 whose live entries are at most a quarter of it is
**shrunk** to `max(2·live, 4)` slots when the new storage can be admitted; a refused shrink is not an error.

**Admission before allocation.** `CollNew` admits and allocates the storage for its `reserve` entries before any element
of a literal is evaluated; `CollExtend` then inserts within that capacity and never grows it. The verifier accepts a
`CollExtend` of any collection of the right type (also after it was read, iterated, shared or passed as an argument),
so an entry past the admitted capacity — which compiled code never produces — is an ordinary insertion (as `List.push`
for a list, with growth or compaction for a map or set), charged the same way, never an integrity fault; it allocates no
object. `CollExtend` applies its entries in order, each as one independent insertion with its own base step, charges
and key-work budget (an entry with a new key or element advances the structural generation; a repeated map key, whose
value is replaced in place, and a repeated set element do not), and is **not atomic**: a refused entry leaves the
collection as it was before that entry, the entries before it stay applied and the entries after it do not run;
nothing is rolled back or refunded (the steps, work units and key work already charged stay charged). The earlier entries are observable only by code that runs after the refusal: cleanups
run by the unwinding of a controlled panic (a key-work refusal) that reach the collection through a reference taken
before the extension. Every other refusal of an entry (step budget, heap bytes, allocator, element cap) is a
resource-limit termination: no program code runs afterwards and the collection is released at teardown. Every operation follows
plan → charge → admit → allocate → commit: a refusal (step budget, key work, element cap, object or byte limit,
allocator) happens before any change, leaves the collection, the heap counts and every register unchanged, and hands
any value it was given back to be released. A collection at its element cap is `CollectionLengthExceeded`; heap limits
are the ordinary `ObjectLimitExceeded`/`HeapBytesExceeded`.

**Work charging.** In metered execution an operation charges its base step at dispatch and then `⌊(U − 1)/64⌋`
further steps for its `U` cumulative work units, each before the work it pays for (for example, the element moves of a
list growth, the shifts of a list removal, the tree work of a keyed insertion); in ordinary execution no steps are
charged. Independently, every keyed operation (map lookup, insertion or removal; set insertion, removal or membership)
has a **key-work budget** of `max_key_work` units, applied in **every** execution mode: the key's structural size
(one unit per node of its tree unfolding plus the byte length of every string) is charged before the search, and each
comparison charges its own units before it compares. Exhaustion is `KeyWorkLimitExceeded`, before anything changes.

**Ownership.** A value read from a register is duplicated before it enters a collection; a value read out of a
collection is a new reference written to its destination (releasing the destination's previous value). An operation
computes its result before writing any register, so a refused operation changes no register.

**Iteration and structural generation.** Each collection carries a 64-bit **structural generation** that advances
exactly once per successful structural operation — a new key or element, a removal of a present entry, a `clear` of a
non-empty collection — and never for growth, shrink, compaction, element or value replacement, reads, or failed
operations. `IterInit` writes the hidden state: a new reference to the collection, the position packed with the mode,
and the generation snapshot. Each `IterNext` compares the collection's current generation with the snapshot and stops
with `CollectionModifiedDuringIteration` if they differ; otherwise it yields the next live entry (a step over a map or
set jumps a whole hole run in constant work). At the end it overwrites the three state registers with `Unit`, which
releases the hidden reference. A `break` releases it by writing `Unit` over the state's collection register
before leaving the loop.

**Weak references.** `Value::Weak` holds a non-owning reference to a collection's identity: its heap slot index, the
generation of that slot and the heap's brand. It owns no reference count, keeps nothing alive and is not charged to any
limit. `Upgrade` yields `Some` with a new counted reference when the slot still holds an object of that generation, and
`None` once the collection was destroyed (slot generations never repeat, so a reused slot never revives a dead weak
reference); a reference from another heap is an integrity fault. Two weak references are equal when they name the
same identity; a weak reference prints as `<weak>`.

**Equality and printing.** `==` on collections compares contents, with no identity shortcut: lists element-wise in
index order; maps and sets regardless of order (equal sizes, every key of one found in the other, then for a map the
values compared), each lookup charged to the comparison's own work budget (`max_eq_work`), not to key work. Printing
follows insertion order: a list as `[e1, e2]`, a map as `[k: v, …]` (empty: `[:]`), a set as `Set::of(e1, …)`; each
element is one more unit of the print work budget, one level deeper.

**Generic natives.** The 20 collection members that are not instructions are natives appended after the rest of the
catalog, each with a parametric signature the verifier checks at every `CallNativeT` site; they run against the same
backend and follow the same charging, admission and ownership rules.

## Limitations

- Tampered/directly-constructed modules: the VM guarantees memory and operational safety (typed operations
  are tag-checked, call boundaries are checked against the verified signatures), but it is **not** a sandbox
  (`vm-type-safety.md` and KL-0013/KL-0014 record the historical M0 v1 analysis).
- Resource thresholds are provisional; aggregate default is redundant by construction.
- Reference counting does not reclaim cycles. Cells may hold only function-free values (enforced by the verifier),
  records and enums are values, and errors are immutable; collections are shared mutable objects, so a strong cycle
  through collections is not reclaimed (weak references are the means to avoid one; see
  [known-limitations.md](../known-limitations.md)).

## References

`MILESTONE_0.md` §7/§9.1/§10, RFC-0002/0004/0019, [vm-type-safety.md](vm-type-safety.md),
[bytecode-verification.md](bytecode-verification.md), [source-mapping.md](source-mapping.md).
