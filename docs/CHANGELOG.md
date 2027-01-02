# CHANGELOG — Pura-Lang

> Changes actually made between versions. Follows "Keep a Changelog" + SemVer (ADR-0017).
> Phase 0 (Zero Code): **no releases** — specification only. Decisions and research live in
> `docs/adr`, `docs/rfcs`.

## [Unreleased]

### Added (opaque values across the kernel boundary, EXPERIMENTAL)

- Kernels implemented outside the VM can read and build opaque values of catalog value types: `KernelCtx::arg_bytes`
  reads an opaque argument's bytes; `KernelCtx::ok_list` builds an `Ok(list)` of opaque values of a declared type, the
  wrapper and the list admitted when it opens and each element when it is pushed (`ListBuilder::push_bytes`,
  `BytesWriter`); `KernelCtx::ret_err` returns the `Err` of a declared `Result`. A value type now declares its
  representation (`pura_natives::ValueRepr`: a text or a byte string); every value of the type has it, and a byte-string
  type cannot declare printing. Kernel signatures may name opaque value types (never resource handles).
- The VM checks a kernel's arguments against the declared parameter types before the kernel runs
  (`NativeArgumentContract` otherwise).
- Test-only: the byte-string value type `TestBlob` and the kernels `test_blob_pack`/`test_blob_unpack` of
  `pura-std-kernels`, in the new test catalog `Catalog::CONFORMANCE_WITH_KERNEL_VALUES`, which neither `pura run` nor the
  conformance language catalog selects (their native indices are unchanged).

### Changed

- `NativeHost::of_catalog` now returns `Result<NativeHost, HostError>`: a catalog that needs kernels is refused with
  `HostError::NoKernels` instead of a panic.
- A run that ends with a heap reservation still outstanding (trusted code leaked an admission's builder) ends as an
  integrity error (`HeapIntegrity`).

### Changed (diagnostics: unknown member calls, EXPERIMENTAL)

- A call `recv.name(…)` on a record or enum that has neither a field nor a member `name` is now always
  `semantic:E0061` ("no field or method `name` on `T`"), whether or not the type declares members. Before, this code
  was reported only when the type declared at least one member; on a record or enum without members the same call
  was `semantic:E0025` ("record `T` has no field `name`", or "field access requires a record, found `T`" for an enum).
  Only programs that were already invalid change: they now report `semantic:E0061` where they reported
  `semantic:E0025`, including calls with explicit type arguments (`p.name::<Int>()`, before `semantic:E0031` on a type
  without members) and calls on generic records and enums. Unchanged: `p.name` without a call is `semantic:E0025`; a
  call on a receiver that is not a record, an enum or a collection (`n.name()` on an `Int`) is `semantic:E0025`;
  calling a field of function type is unaffected; collection members keep their own rules. The arguments of the call
  are still checked for their own errors. No bytecode change.

### Added (native kernels outside the VM and scoped admission, EXPERIMENTAL)

- A catalog group can now be implemented outside the VM: the host injects a set of kernels when it builds its native
  host (`NativeHost::with_services`), and a catalog whose kernels are not all provided is refused there, before any
  module runs. Kernels reach a run only through the sealed kernel interface `pura_vm::kernel` (typed arguments; typed
  construction of the result under a scoped admission). New workspace crate `pura-std-kernels`, injected by the driver;
  no crate of the language core depends on it. Its only kernel is the conformance suite's test-only
  `test_kernel_upper` (not in the catalog `pura run` uses). `Catalog::CONFORMANCE_WITH_KERNELS` and
  `Catalog::needs_kernels` are new; the conformance language catalog includes the kernel group, so the indices of its
  collection natives moved by one (the language catalog is unchanged).
- Scoped admission: a native that builds an input-sized result admits its memory and work before anything exists,
  cancel releases exactly, and finishing transfers the admitted memory to the heap object. The momentary copy of a
  built string into the heap's shared string is admitted. The test-only natives `test_split` and `test_glob` build
  their results this way; typed construction (`Out`) admits each text before copying it and refuses trees of more than
  256 nodes.
- The dependency gate also refuses a core crate that reaches a workspace crate outside the core.

### Added (bitwise operators and shifts, EXPERIMENTAL)

- On `Int`: `&`, `|`, `^` (bitwise and, or, exclusive or), the prefix complement `~`, and the shifts `<<`, `>>`
  (arithmetic) and `>>>` (logical). They bind tighter than the comparisons and looser than `+`/`-` (`x & 1 == 0` is
  `(x & 1) == 0`; `1 + 2 << 3` is `24`); see the precedence table in the language reference §5. A shift count outside
  `0..=63` is a controlled panic at run time ("shift count out of range") and the new error `semantic:E0065` in a
  `const`; the count is never masked. `<<` discards the bits shifted out. Other operand types are `semantic:E0016`.
- The shifts are written without spaces (`a > > b` is not a shift); the lexer still emits single `<` / `>`, so nested
  type arguments (`List<List<Int>>`, `f::<List<Int>>(x)`) are unchanged.
- Bytecode format 13 (unreleased) gains one instruction, `IntBits` (opcode 55, a sub-operation byte and three
  registers); `~a` compiles to `a ^ -1`. No other encoding changes, and programs that do not use these operators
  compile to the same bytecode as before. The VM runs the instruction in its own arm of the simple-instruction loop,
  at the cost of an integer arithmetic instruction.
- `lexical:L0005` (a lone `&` or `|`) is no longer produced, since both are now operators; the code stays reserved.
  A program that used them was already invalid and still is: `|x| x` (not closure syntax) is now `syntax:S0004`.

### Added (lexer, EXPERIMENTAL)

- Integer literals in hexadecimal (`0x`), octal (`0o`) and binary (`0b`); `_` digit separators in every numeric literal
  (`1_000_000`, `0xDEAD_BEEF`, `6.022_140_76e23`); the `\u{...}` escape (a Unicode scalar value by its hexadecimal
  code); raw strings (`r"..."`, `r#"..."#`) without escapes; and multi-line strings (`"""..."""`). A malformed
  numeric literal is the new lexical error `L0009`. Radix literals follow the range rule of decimal literals (their value
  is a magnitude, never a two's-complement pattern). None of these forms was valid before, so no existing program
  changes meaning.

### Added (members of records and enums, EXPERIMENTAL)

- A record or enum may declare member functions in its body, after its fields or variants: **methods**, whose first
  parameter is `self` (`p.moved(1, 0)`), and **associated functions** (`Point::new(1, 2)`). Calls are resolved
  statically and compile to direct calls; the receiver is evaluated once, before the arguments. Members of a generic
  type take the type's arguments from the receiver (or from `Type::<A>::name`) and may declare their own type
  parameters. A member is private to its module unless declared `pub fn` (`semantic:E0043` from another module;
  `semantic:E0045` when a public member exposes a non-public type). Members are not values (`semantic:E0062`) and are
  not bound as names; a member named like a field or variant, or declared twice, is `semantic:E0021`. Receivers are
  values: `self` is immutable and a method cannot change the caller's binding. New syntax error `syntax:S0022` for a
  malformed member declaration. No bytecode or VM change: programs without members compile to the same bytecode as
  before. See the language reference §11.6.
- **Explicit type arguments on member calls:** `recv.name::<T>(…)` gives a generic method its own type arguments,
  `Type::name::<T>(…)` an associated function's, and `Type::<A>::name::<B>(…)` both. The call is required
  (`syntax:S0003` otherwise); on a non-generic member, a collection member, a field of function type or an enum variant
  they are `semantic:E0031`. Nested lists close with separate `>` tokens (`b.m::<List<Int>>()`). No bytecode change.
- **Private record fields (`priv`):** a field declared `priv days: Int` can be read, written and called, and a record
  literal of its type written, only in the module that declares the record; elsewhere each is `semantic:E0043`, and
  values come from the module's functions. `priv` is a contextual marker, not a reserved word. Privacy belongs to the
  declaration (independent of type arguments); a private field may have a non-public type. It is a compile-time
  access rule, not a sandbox: equality compares private fields. See the language reference §11.7.
- **Printing hides private fields:** `print` of a record with private fields shows its public fields followed by
  `..` (`Date { label: "x", .. }`, `Counter { .. }`), in every module, without visiting a private field's value
  (no print work is charged for it); records without private fields print exactly as before. The bytecode carries
  the privacy of each field in a new record type-definition kind (`3`, one flags byte per field), used only for
  records that declare a private field, so every other module encodes byte for byte as before. Privacy stays a
  compile-time access rule; the printed form keeps output from exposing or fixing a representation, it does not
  make values confidential.

### Changed (type-argument inference)

- **Local structural inference:** generic calls, record literals and enum constructors now infer type arguments from
  arguments of structured types — through generic applications, collections and function types (`size(xs)` with
  `fn size<T>(xs: List<T>)`, `swap(p)` with `p: Pair<Int, Bool>`, `apply(f, x)` with `f: fn(T) -> U`) — where an
  explicit type argument list was needed before. Programs accepted before infer the same type arguments and compile
  to the same bytecode. A parameter bound to two different types by nested positions is reported as a conflict
  (`semantic:E0031`); the inference never uses how a result is used. The inference is charged to the existing
  inference work budget before it runs and fails closed when the budget is exhausted.

### Fixed (generic function signatures)

- A generic function's parameter and return types are now checked against the bounds of the generic types they apply
  when the function is declared, whether or not it is ever called: `fn size<K>(s: Set<K>) -> Int` (a set element or
  map key must be `Hashable`), `fn f<U: Equatable>(x: Keyed<U>)` with `record Keyed<T: Hashable>`, the same inside a
  function type (`fn(Set<K>) -> Int`), a return type (`-> Option<Set<K>>`) or a nested application
  (`Box<Pair<U, U>>`). Such a program is rejected with `semantic:E0031`, located on the offending type argument.
  Before, the semantic analysis recorded these checks but never performed them, and the program was refused only by
  the bytecode verifier, without a source location. The verifier's own check is unchanged.

### Changed (`Float` literals)

- A `Float` literal that rounds to infinity (`1e400`, `1.7976931348623159e308`) is now a lexical error
  (`lexical:L0008`, located on the literal) instead of silently denoting `inf`; `-1e400` is rejected too, since the
  sign is the unary minus. The largest finite value (`1.7976931348623157e308`) and literals that round down to it are
  accepted. A literal below the smallest subnormal keeps its nearest representable value (a subnormal or `0.0`), as
  before. `Float` arithmetic is unchanged: it can still produce infinities, identically in constant folding and at run
  time.
### Changed (command line, EXPERIMENTAL)

- `pura run` now runs every program under finite, fixed resource limits instead of none: 384 MiB of object payload
  bytes, 2^22 live objects, 1,024 active calls, 2^24 units of preparation work, 64 MiB of decoded program data and 4 MiB
  of source for the whole program (previously 64 MiB of source, and no limit on the others). A program above a limit now
  stops with the existing resource-limit error (exit status 1; `module:M0008` for the source size) followed by a
  `help:` line naming the flag. New flags `--max-heap-bytes`, `--max-objects`, `--max-call-depth`, `--max-prepare-work`,
  `--max-decoded-bytes` and `--max-source-bytes` change each limit; `unlimited` removes the first, second, fourth or
  fifth. The defaults do not depend on the machine. The VM library's own defaults are unchanged.

### Changed (bytecode format 13: native identity, EXPERIMENTAL)

- The bytecode format is now **13**; modules of formats 1–12 are refused (`UnsupportedVersion`) and must be
  recompiled. Format 13 adds an **imports** section (between the closed type table and the function table) that
  records, for every native index a module calls, the identity of the operation it was compiled against — the
  catalog's qualified name and a contract version — and the same for every catalog handle type it relies on.
  The encodings of format 12 are unchanged; format 13 also adds the `IntBits` instruction (opcode 55, see *bitwise
  operators and shifts*) and record type definition kind 3 for records with private fields (see *members of records and
  enums*). The fuzz seed manifest is regenerated.
- Every catalog native and handle type now has a contract version (all start at 1), and the native registry carries
  each one's identity. Verification binds a module's imports to the registry before any function is verified: an
  import naming another operation or another contract version, an index the host catalog does not have, or a native
  call whose index is not imported is refused, so a module built for one catalog never runs on another, even where the
  two catalogs have equal contracts at the same index. Choosing one operation rather than another of the same
  signature (for example `Map.remove` rather than `Map.get`) remains an ordinary program. Two registries with the
  same contracts but different identities are no longer equal, so a host refuses such a module before execution.
- The binding happens during verification and adds nothing to native calls at run time. An identity names a contract;
  it does not authenticate a module.
- The error of a `Result` returned by a catalog native is the prelude `Error` (now checked when the catalog is built;
  no native changes).
- Native signatures are written in one compositional vocabulary: leaves (now including `Float`), type parameters,
  collections over shapes, and the prelude `Option`/`Result` over shapes in the result. A signature whose result is
  composite (for example `List<String>` or `Result<Option<String>, Error>`) is called with the typed native call, whose
  declared result type the verifier checks; the verifier's parametric patterns gain the intrinsic `Result` and the
  `Error` leaf. A native builds a composite result by typed construction against the declared type: a result of the
  wrong shape at any level is refused as an integrity failure before it exists, with everything built for it released.
  The conformance catalog gains three test-only natives that exercise these forms (`test_split`, `test_lookup`,
  `test_half`), so the conformance catalog's collection natives move three indices up; the language catalog is
  unchanged. Contract versions are now part of the frozen catalog text, so changing one is an explicit change.
- **Opaque value types.** The native catalog can declare opaque value types: immutable values whose capabilities are
  exactly the ones declared (equality and printing today; declaring hashing or ordering is refused because the VM does
  not hash or order opaque values yet). Each is a distinct type in the analyser, the verifier and the VM; there is no
  "any opaque" type. Format 13 gains the opaque value leaf (`TypeExpr` and closed-argument tag `0x10` + `u16` id), and
  its imports section now lists catalog types with a kind byte (handle types, then value types), so a module binds every
  value type it names — in any type position or through an imported native's contract — by identity before it runs.
  The verifier takes a value type's capabilities only from the registry; the VM checks an opaque value's type at every
  native boundary and refuses to print a value whose type does not declare printing. The existing handle types are the
  catalog's opaque resource types (unchanged). The conformance catalog gains test-only value types `TestPath` and
  `TestTag` and natives `test_glob` (`String -> Result<List<TestPath>, Error>`), `test_path`, `test_path_text`,
  `test_tag`, and the member `TestTag.text`, so its collection natives move five indices up; the language catalog is
  unchanged.
- Native members belong to an owner type (a collection, `String`, a primitive, `Error`, `Option`, `Result`, an opaque
  value type or a handle type) and are found by owner and name in the catalog. Member syntax in programs still reaches
  collection members only.

### Changed (bytecode format, EXPERIMENTAL)

- The bytecode format became **12**; modules of formats 1–11 are no longer accepted (`UnsupportedVersion`) and must be
  recompiled. Each new format adds instructions and keeps every existing encoding unchanged; the fuzz seed manifest is
  regenerated. The native catalog is unchanged.
  - Format 9: open upvalues (`UpvalOpen`, `UpvalClose`, `GetUpval`, `SetUpval`, opcodes 48–51). A captured `var` lives
    in its declaring frame's register while the frame runs; the compiler no longer emits the cell instructions, which
    remain in the instruction set.
  - Format 10: `CollKey` (opcode 52), a register-operand form of `Map.contains_key`, `Set.contains`, `Set.insert` and
    `Set.remove` that the compiler emits for proven `Int`-key cases.
  - Format 11: `MapMatch` (opcode 53), `match m.get(k)` / `match m.remove(k)` on a local map with an inline scalar
    value type, without building the `Option`; and `CollKey`'s `List.push` operation (wire byte 4), emitted for a list
    of `Int`, `Float` or `Bool`.
  - Format 12: `MapSetInt` (opcode 54), the index assignment of a `Map<Int, V>` with an inline scalar `V`.

  Each new form runs the operation of the instruction or catalog member it replaces, with the same metering, errors,
  mutation and limits; a program that uses them can take fewer steps under a finite step budget, because fewer
  instructions run (the replaced native call's argument-window steps, for example, are not charged).

### Changed (collections, EXPERIMENTAL)

- `CollExtend` past the capacity admitted by its `CollNew` (only hand-written bytecode does that: the verifier accepts
  an extension of any collection of the right type) is now an ordinary insertion — as `List.push` for a list, with
  growth or compaction for a map or set — instead of ending the run with an integrity fault. Its entries are applied in
  order, each as an independent insertion, and the instruction is not atomic: a refused entry leaves the collection as
  it was before that entry (the steps and work already charged are not refunded), the entries before it stay applied
  and the entries after it do not run. Compiled programs are unaffected.
- `Int`-keyed maps and sets use a hash index and, when every key is a small non-negative `Int`, a direct-mapped index.
  At a growth, a table whose keys would just miss the direct range can take the next larger index so that it enters
  direct mode immediately: it retains about 12–24 more bytes per slot of capacity (less than twice the index it
  replaces), admitted against `max_heap_bytes` like any index, and falls back to the former index when those bytes are
  not available. Steps, key work, objects and results are unchanged; a program close to its heap-byte limit can reach
  `HeapBytesExceeded` earlier.

### Changed (compiler, EXPERIMENTAL)

- **Evaluated inlining.** After lowering, calls of small scalar leaf functions (at most 12 instructions of scalar
  register operations and forward jumps, no call, heap access, cleanup or loop; `Int`/`Float`/`Bool` parameters and
  result) and calls through a function value whose target is a statically known scalar closure or function are replaced
  by the callee's code, within a per-function growth bound and a frame guard of 256 registers; if the module would no
  longer fit the instruction budget, it is emitted without inlining. Results, output, effect order, objects alive at
  teardown and the object and heap-byte limit boundaries are unchanged, and runtime-error reports name the same
  location as before (the source map records each inlined instruction's original coordinate). An inlined call charges
  only the instructions it executes — never more steps than the call — and pushes no frame, so a program can need a
  smaller `--max-steps` budget and a smaller call depth; a caller's frame may grow by the callee's registers (KL-A5-06).
  ([lowering-and-registers.md](internals/lowering-and-registers.md#evaluated-inlining-experimental))

### Changed (VM, EXPERIMENTAL)

- A `Map.get`/`Map.remove` call whose `Option` result is only tested by the following `match` runs fused with that
  test at load time: the same steps, checks, errors and admission of the `Option`, which is never built. Because the
  unused `Option` is no longer kept alive in dead registers, a program that allocates while the unfused code would still
  hold it can complete under an object or heap-byte limit slightly lower than before; no program that completed before
  is refused.

### Changed (VM internals, no observable behavior change)

- A `NewRecord` that names its record type directly with at most four field registers is lowered at load time to a
  compact form run by one out-of-line helper instead of the general dispatch (same steps, charges, errors and pc).
- A load-time-proven return moves its result by exchanging the two register slots when the destination owns nothing and
  the callee window needs no reference visit.
- **Self-call switch window.** A load-time-proven call of a function to itself enters, after the driver's checked call
  entry, an out-of-line instance of the simple loop that switches eligible self calls and returns to frames of the same
  function in place; everything else (and every call that would reach a limit) is left to the driver unchanged. In
  metered execution it accounts by blocks whose largest cost the remaining budget must cover, otherwise the driver
  charges instruction by instruction: the same steps, errors, pcs and limits at every budget.
- Frames of at most 256 registers run through a fixed-length register view; the register storage keeps 256 slots that
  own nothing past its logical end (4 KiB on x86-64, outside the register limits).
- New fused and specialized load-time forms, each equal to its original instructions (steps, errors, pcs): the loop
  latch (`IntArith Add` then `Jump`), `Float` add/sub/mul, `>=`/`>` and `Float` compare-and-branch pairs, `Unit`
  loads, constant forwarding into `Move`s, and precharged runs of verifier-proven scalar `Move`s.
- `Int`-key map and set operations use flattened search paths and, in direct mode, direct lookups, one-pass compaction
  and identity rebuilds of hole-free tables, with the same charges, key work, admission order and results.

### Changed (validation builds and documentation, no release behavior change)

- Debug and `shadow-evidence` builds now re-check, at their own site, the frames the self-call switch window enters
  and releases: a switched call asserts that the callee's skipped residue registers own no heap reference, and a
  switched return of a function with an empty reference-register set asserts that the released window owns none; both
  then reset those registers to uninitialized, as the driver's shadow checks do. Before, such a frame was checked only
  when a later driver release happened to reach the same registers. Release builds without the feature contain none of
  these checks; their executable code is unchanged.
- Documentation corrections: a hash index installed at a growth whose larger index bytes were not admitted keeps its
  smaller exponent until a later re-layout (the exponent is best effort, not an invariant `b ≥ idx_bits(cap)`), and
  a direct table in that state can find the hash layout full on an out-of-range key, which then goes to the overflow
  tree with the index left direct and the conversion not retried until the next re-layout; `CollKey` releases a
  destination that is neither operand before the operation (it holds `false` until a successful operation writes the
  result), and a destination that names an operand is released by the result write; the reference-register set
  documentation lists every instruction classified as writing an inline value (`Len`, `CollKey`, `MakeWeak`,
  `MapMatch` included).
- New tests: the switch window's frame re-checks (reached on every switched call and return, a planted reference-set
  error caught at the return and at the entry site, and shadow on and off agreeing on the runtime conformance sources
  and examples); a failed direct → hash conversion reached with real keys under a byte limit; every inline-classified
  writer run as the only writer of a register outside its set (and the fused `Option` match's tag write); the
  verifier's 64-bit register-window range check at representable maxima; iteration errors through every specialized
  collection path, index-mode transitions at every prefix, admitted operand aliases, the insertion paths' growth plans
  and step × key-work grid, and combined workloads checked against expected outputs and at exact limits.

### Added (collections, EXPERIMENTAL)

- Typed collections in the language: `List<T>`, `Map<K, V>`, `Set<T>` and weak references `Weak<C>`, with literals
  (`[…]`, `[k: v]`, `[]`, `[:]`), index steps and index assignment, members, `Set::of`/`Set::from`, `weak(…)`,
  `for` loops (with `enumerate`, `keys`, `values`, `entries`), and `break`/`continue`
  ([language reference](language-reference.md) §17).
- New diagnostics `syntax:S0018`–`S0021` and `semantic:E0055`–`E0064`; runtime errors `IndexOutOfBounds`,
  `KeyNotFound`, `CollectionModifiedDuringIteration`, `KeyWorkLimitExceeded` and `CollectionLengthExceeded`.
- Bytecode format v8 (collection types and instructions); earlier formats are rejected.

Compatibility:

- `for`, `in`, `break` and `continue` are now reserved words: a program using one of them as a name no longer
  compiles (`syntax:S0002`).
- A program declaring a type or function named `List`, `Map`, `Set`, `Weak` or `weak` still compiles; it now shadows the
  prelude item in its module (warning `semantic:E0041`).
- Bytecode compiled by earlier versions must be recompiled.

### Changed (examples)

- `examples/` now covers every implemented language area: records, enums with pattern matching, function values and
  closures, `Option`/`Result` with `?`, and a multi-file program with modules, imports and `pub` visibility, in
  addition to the existing programs. The showcase no longer describes itself as the first milestone's.
- Each example has its exact expected output (`name.expected`, or `main.expected` in a multi-file example directory);
  the example test now checks the output byte for byte, runs multi-file examples through the file-system source
  provider, and rejects an expected output without its program.

### Changed (`print` output limits and accounting)

- The formatted text of one `print` argument is limited to 16 MiB. The previous limits counted values visited and
  nesting depth, not bytes: a value whose fields share one large string renders that string once per occurrence, so a
  small program could make `print` build a text of many gigabytes in memory. Each piece of text is now admitted before
  it is produced (byte limit, then output steps, then fallible storage), and an argument is still written only once it
  is fully formatted.
- A top-level `String` argument is written directly from the heap, without a copy; the byte limit does not apply to it.
- Under a finite step budget (`--max-steps`), `print` charges one step per started 64-byte block of each argument
  beyond the first 64 bytes, before the block is produced; the weight of a nested `Error` is charged before it is
  rendered rather than after the argument is formatted.

Compatibility:

- Printing a composite value whose formatted text exceeds 16 MiB is now the controlled runtime error
  `FormatLimitExceeded` ("composite value too deep/large to format for print"; exit status 1) instead of succeeding
  or exhausting memory. Top-level strings of any size print as before.
- Under `--max-steps`, a program printing arguments longer than 64 bytes needs more steps than before
  (`ceil((len - 64) / 64)` per argument); output of at most 64 bytes per argument needs exactly the same steps. Without
  `--max-steps` nothing is charged.
- Output of every program that prints within these limits is unchanged, byte for byte.

### Added (VM preparation limit and fallible type resolver)

- `Limits::max_prepare_work` bounds the work a run does between verification and its first instruction (sizing, the
  run's type resolver, the host catalog check, reference-register sets, the compact instruction stream and the
  constants), charged before each phase; exceeding it is the new runtime error `PrepareWorkExceeded`. The default is
  unbounded, so no program is refused by default.
- `pura-bytecode`: `TypeResolver::try_from_instances`, `Verified::try_type_resolver` and `ResolverBuildError`, a
  type-resolver construction whose every reservation is fallible. The VM builds its resolver this way, so a refused
  reservation is the controlled `HeapStorageUnavailable` before any instruction runs.

### Changed (native catalog and native calls)

- Every native is declared once, in the new dependency-free crate `pura-natives`; the verifier's registry
  (`NativeRegistry::of_catalog`), semantic analysis and the VM's host (`NativeHost::of_catalog`) are derived from it.
  Native indices and contracts are unchanged, and a test pins the whole catalog. `pura-sema` identifies natives by
  their catalog key (`native_index`, `native_catalog`); `COLL_NATIVES`, `coll_native_index` and the free
  `native_catalog` and `handle_catalog` functions were removed.
- Natives that run to completion without running program code are classified `Leaf` and implemented against a narrower
  capability, checked at compile time. A typed call of a leaf native with at most four arguments lends the argument
  registers instead of duplicating them; reference counts and results are unchanged. The native-call context runs no
  drop code.

Compatibility (Rust API of the workspace crates; programs and bytecode are unaffected):

- `pura-sema`, removed: `COLL_NATIVES` (and its re-export), `coll_native_index`, the free functions `native_catalog` and
  `handle_catalog`, and the types `NativeReturn`, `NativeLeaf`, `NativeDef` and `HandleTypeDef` (their information now
  comes from `pura-natives`).
- `pura-sema`, changed: `SemanticModel::native` returns `Option<NativeInfo>` instead of `&NativeInfo`; `NativeInfo`
  carries the catalog entry in `native` instead of the fields `name` and `ret`; `CollOp::Native` holds a
  `pura_natives::Native` instead of a `u16` index.
- `pura-vm`, changed: `VmError` has the new variant `PrepareWorkExceeded` and `Limits` the new field
  `max_prepare_work`, so exhaustive matches on `VmError` and struct literals of `Limits` must be updated.
- Added: the crate `pura-natives`; in `pura-bytecode`, `NativeRegistry::of_catalog`, `push_generic`, `set_param_types`,
  `set_handle_disposer` and `handle_types`; in `pura-vm`, `NativeHost::of_catalog`, `catalog`, `has_registry` and
  `registry_ref`.

### Changed (VM extension tier and dispatch shape)

- Collection indexing (`IndexGet`, `IndexSet`, `Len`) and typed calls of eight collection members with an inline result
  can be lowered at load time to extension entries, which the simple-instruction loop reaches through one fixed arm
  and runs out of line, through the same implementation as the general dispatch. Step charges, errors and their
  locations, reference counts and step-budget failure points are unchanged. No bytecode format or verifier change; the
  compact instruction size is unchanged.
- Each continuing arm of the simple-instruction loop fetches the next instruction itself, the loops of homogeneous
  regions are unrolled by two, and the `Error` value's destruction is available for inlining. Behavior is unchanged.

### Changed (VM dispatch of homogeneous instruction runs)

- Constant loads of small `Int` constants are specialized at load time, and runs of at least 4 such loads or at least
  5 register moves are marked, also at load time, to execute in a separate region function instead of one indirect
  dispatch per instruction. Step charges, error locations, reference duplication and release order, and step-budget
  failure points are those of the individual instructions; jumps into a run are exact. No bytecode format, verifier or
  limit change; the compact instruction size is unchanged.
- The simple-instruction loop is compiled as two separate instances (unmetered and step-metered) of one body, its
  conditional jumps select the next pc with two explicit arms, and the rarely taken reference paths of `Move` and
  `LoadConst` (duplicating a heap reference) run out of line. Behavior is unchanged.
- The heap integrity check that precedes every exit of the simple-instruction loop now runs inside the loop, before the
  exit (same check point, same error). Field reads resolve the record's handle once for kind, range and inline fields;
  validation is unchanged.
- Performance (measured on one Linux x86-64 host; not a guarantee): call-heavy and recursive programs about 8–14% fewer
  cycles than the previous release, long runs of constant loads or moves up to about 33%; a reference-heavy
  record-construction loop is about 2–3% slower. Timings of tight loops remain sensitive to code placement chosen by
  the compiler.

### Changed (VM reference-register sets)

- A `Move` whose source the verifier proves to be an inline scalar (`Int`, `Float`, `Bool`, `Unit`, after control-flow
  joins) no longer contributes its destination to its function's reference-register set. The exclusion is per writer:
  a register stays in the set if any other writer of it may hold a heap reference, and generic `Move`s are unchanged.
  Frame entry and return therefore skip registers that only proven scalar writers define.
- Admission changes at exact limits only: verification charges `ceil(n/64)` more fixpoint-work units (`n` = module
  instructions) for the evidence bitset, retained as `8·ceil(n/64)` bytes; the reference sets charge 4 decoded bytes
  less per listed writer entry that is no longer listed (one per proven scalar `Move`), equal to what they reserve.

### Fixed (qualified variant patterns)

- **Type-qualified variant patterns.** A `match` arm may name a variant as `Type::Variant` or `Type::Variant(sub, …)`
  (and `m.Type::Variant` for an imported enum), as the grammar specifies; the parser previously rejected them with
  `syntax:S0003` at `::`. A qualified pattern is always a variant pattern, never a constant or a binding, and `Type`
  must name the scrutinee's own enum: an unknown or non-enum type is `semantic:E0027`, another enum (including a
  same-named enum of another module) is `semantic:E0030`. Exhaustiveness, payload arity and lowering are those of the
  unqualified form, which produces identical bytecode.

### Changed (A8 performance and resource limits)

- **VM register storage.** The frames of a run keep their registers in one storage, each frame a contiguous window,
  instead of a register vector per frame: a call no longer allocates its frame's registers (or an argument list). The
  storage grows by an explicit capped policy (never above `max_total_registers` slots of requested capacity, at most
  1.5 times the limit transiently while one growth copies) and is reclaimed as frames return (hysteresis) and freed at
  the end of the run. A growth the host refuses is the new controlled runtime error `RegisterStorageUnavailable`.
  Library compatibility: `Frame`'s constructor, fields and register methods, and `ExecState`'s constructors, `push`,
  fields and frame access are no longer public (frames are reached through the interpreter); `ExecState::admit_frame`
  now returns the admitted aggregate, and `ExecState::active_registers()`, `storage_stats()` (active registers,
  physical slots, capacity, growths, shrinks, refused shrinks, frame-record capacity and shrinks) and `depth()` are
  provided. `StorageStats::physical` may exceed `StorageStats::active`: after a fast return the storage may keep a tail
  above the active frames that owns nothing (trimmed when a frame is pushed at the storage's end, at a shrink, or on
  idle reclamation); it never exceeds `max_total_registers`. Frame records (40 bytes each on 64-bit targets, plus an
  auxiliary entry for generic, indirect or cleanup activations) grow fallibly too: a refused growth is the new
  controlled runtime error `CallStackUnavailable` (`VmError` gains two variants for these).
- **Fewer copies around calls.** An argument computed by an instruction is written directly into the call's argument
  slot, and the result of a direct or native call assigned to a variable is written directly into it, instead of going
  through a temporary register and a copy. Frame sizes are unchanged; programs execute fewer instructions, so a
  program may need fewer steps under `--max-steps` (never more) and a program slightly above the per-program
  instruction limit may now be accepted. The instruction position shown in runtime error messages (`function N instr
  M`) can change accordingly.
- **Generic calls.** The type environment and parameter types a generic call site resolves, and the return type of a
  generic activation, are kept for the run in a fixed 64-entry table and reused when the same site runs under the same
  environment; the resolution work is still charged to a finite step budget exactly as before. Only sites whose environments and parameter lists have at most 16 items are kept (larger ones are resolved every time), so the table retains at most 34,304 bytes on 64-bit targets; it is allocated fallibly (a refused allocation only disables the reuse) and released when the run ends.
- **Bytecode format v7: overlapping call windows.** `BYTECODE_FORMAT_VERSION` is now 7. The byte layout and
  instruction set are v6's; the calling convention changes: the register window of a `Call`/`CallIndirect` callee
  starts at the caller's argument window (`base`), so arguments are passed in place instead of copied. After such a
  call every caller register at or above `base` except the call's result register is invalidated until written again,
  and the verifier rejects a read of one with the new `VerifyError::ReadAfterCallWindow { func, pc, reg }`; its
  analysis is charged to the existing `max_fixpoint_work` and `max_state_entries` budgets. `CallNative` is unaffected.
  v6 modules are rejected (`UnsupportedVersion`), never reinterpreted.
- **Decoder admission.** The decoder admits a module's **total** instruction count against the supported module-wide
  cap (2^22) before allocating each function's code (`LimitExceeded { what: "total instructions" }`), and reserves a
  function's code storage only for as many instructions as the remaining input can hold, so a short input declaring a
  long function no longer reserves storage out of proportion to it. A host refusal of that reservation is the new
  `DecodeError::StorageUnavailable { what }` (a resource failure, not a format or limit error); `DecodeError` is not
  `#[non_exhaustive]`, so exhaustive matches on it must handle the new variant.
- **Per-run object heap.** Strings, records and enums, cells, closures and `Error` values live in a per-run heap with
  explicit reference counts, reached through private handles; `Value` is 16 bytes and no longer `Clone`, and its heap
  variants are replaced by `Value::Obj` (the public `heap` module with `Obj`, `ObjId` and `WeakObj`, and `Composite`,
  `FuncValue`, `EqBudget` and `structural_eq`, are no longer public; plain function values are `PlainFunc`). `Limits`
  gains `max_objects` (live objects), `max_heap_bytes` (object payload bytes, charged by allocated capacity) and
  `max_decoded_bytes` (per-run decoded program data: the internal instruction stream, reference-register sets and
  constant table, charged before each is built), all unbounded by default. `VmError` gains `HeapStorageUnavailable`,
  `ObjectLimitExceeded`, `HeapBytesExceeded`, `DecodedBytesExceeded` and `HeapIdentityExhausted` (resource limits) and
  `HeapIntegrity` (integrity); `NativeFailure` gains `HeapObjectLimit`, `HeapBytes`, `HeapStorage` and `HeapIntegrity`.
- **Native-call context.** `NativeCtx`'s fields are no longer public; native implementations reach the output, handle
  table, limits, step counter and heap only through crate-internal accessors, and construct results only through
  typed constructors validated against the native's declared return type. A resource handle issued during a native
  call whose result is then refused (a return-contract or allocation failure) is released at once; handles that
  existed before the call (for example an argument echoed back) are left alone.
- **Fast call and return paths.** Ordinary direct calls and returns run inside the interpreter's simple-instruction
  loop, and frequent instruction pairs are fused at load time into internal superinstructions (each part keeps its own
  step, error location and effects). The verifier records positive evidence for call and return boundaries whose type
  comparisons it proves (`Verified::boundary_proven`, experimental); in release builds the interpreter omits those
  runtime comparisons. Debug builds, and release builds with the `shadow-evidence` cargo feature of `pura-vm`, still
  run them and panic on any disagreement. Program output, error codes and messages, and step accounting are unchanged
  by these paths.
- **Execution policy.** Programs run in **ordinary** execution by default: there is no longer a cumulative limit on
  the number of instructions (it was 100,000,000 steps), so long-running programs run to completion. Every other VM
  limit still applies. A finite budget is requested with `pura run --max-steps N` (0 to 2^62); exhausting it stops
  the program with exit status 1 and the first stable runtime code, `error[R0001] (runtime): instruction budget of N
  exhausted`. The value is decimal digits only; an invalid or repeated `--max-steps` is a usage error (exit status
  64). In the VM library, `Limits` replaces `max_steps` with `steps: StepPolicy` (`Ordinary` by default, or
  `Finite(StepBudget)`).
- **Warnings no longer stop a program.** A valid program with more than 100 warnings used to be refused
  (`E0098`, incomplete compilation). Now at most 50 warnings are shown and the rest are counted
  (`note: N more warnings not shown`); warnings never take the room errors need.
- **Frame limits are checked before execution.** A function whose register window exceeds the run's frame limit is
  refused before the first instruction (`FrameTooLarge`, exit status 1), not when it is first called. Every frame is
  also admitted (frame size, call depth, active registers) before its registers are allocated, so a refused call no
  longer allocates its frame first.
- **Limits are validated.** The VM's frame, register, call-depth and per-operation work limits are checked against
  supported ceilings before execution (`UnsupportedLimit`); the decoder checks its generic aggregate limits against
  the verifier's ceilings; the closure analysis limits have supported ceilings.
- **Leaner dispatch.** The VM no longer copies each instruction before executing it, and ordinary execution does no
  step accounting.
- **Bytecode verification by basic blocks.** The verifier keeps a dataflow state only at the entry of each basic block
  and rebuilds the others by replaying the block, so the memory it holds no longer grows with the square of a
  function's length: long straight-line functions, refused before (about 8,200 register writes), now verify in linear
  time and memory. Its budgets are separate and charged before the work: `max_fixpoint_work` counts the work actually
  done (block visits, transfers, joins, and every register entry copied, shifted or compared) and the new
  `VerifyLimits::max_state_entries` bounds the storage of one function's dataflow states and block tables, by allocated
  capacity, in units of one register entry (default and supported ceiling 4,194,304, 64 MiB of entries): what is
  retained (the tables, the block entry states) counted cumulatively, plus the temporaries of the operation in progress
  (the working state of a block, the states a join compares and its result), each checked before it is allocated. A
  join counts its result before allocating it and stores it with exactly its entries. This is an accounting of the
  verifier's states, not a limit on the process's memory. `MAX_SUPPORTED_STATE_ENTRIES` is exported with the other
  ceilings.
- **Fewer registers and instructions.** A field-path assignment loads and writes back each prefix of its path once
  (a 300-link path needed 45,152 registers and now 601), chains of operators and field accesses reuse their
  temporaries (a 200-operand sum needs 3 registers instead of 200), and a value computed by one instruction is written
  into its local directly instead of being copied (no copy for `let x = 1` or `i = i + 1`). Programs that ran before
  produce the same output; programs refused before for their frame size may now run. A `while` loop loads its
  scalar constants once before it instead of at every iteration (a nested loop reuses its enclosing loops'
  constants; a loop nest that would raise its function's register count past both 256 and what the function needed before
  the nest is compiled again without them, so a function never needs more than the larger of 256 and what it needs
  without them). Under `--max-steps` a program usually executes
  fewer instructions and so takes fewer steps; a loop that runs zero times takes up to 8 more (its constant loads).
- **Less compiler memory.** Tokens are 24 bytes instead of 40: an identifier token takes its text from the source,
  a string literal's decoded value is kept apart and moved into the syntax tree, and the lexer no longer keeps a copy
  of every character of the source. Rare large syntax-tree payloads are boxed (an expression is 80 bytes instead of
  144, a statement 136 instead of 296), and identifier and type names share one copy of their text per distinct name
  in a file. Together with the list changes below, the peak memory of `pura run` dropped by 30-50% for most source
  shapes and by up to 71% for large record literals (measured on one Linux x86-64 host; not a guarantee).
- **Smaller syntax trees.** Every list in the syntax tree (statements, parameters, arguments, fields, arms, patterns
  and the others) gives back its spare capacity when parsing finishes, so a program's tree no longer keeps room for
  elements it does not have. For code made of many small functions, the compiler's peak memory dropped by about 30% (same measurement
  conditions; not a guarantee).

### Fixed (A8)

- An enum with more than 65,536 variants compiled and ran with variant tags truncated to 16 bits, so two different
  variants could compare equal and a `match` could take the wrong arm. Declarations whose member counts the bytecode
  cannot represent (more than 65,535 variants, payloads, fields or parameters) are now rejected with
  `semantic:E0053`, and every member index is converted with a checked conversion.
- Checking the exhaustiveness of a `match` took time proportional to the arms times the variants (a match over 16,000
  variants took about 6 s, one over 65,535 variants about 110 s), and its memory and recursion were not bounded: a
  90 KB program with a 10,000-payload variant pattern exhausted memory, and some wide patterns overflowed the
  compiler's stack. The check now partitions rows by variant (16,000 variants: 0.05 s), shares nested sub-patterns
  instead of copying them, stops early on catch-all rows and on empty matrices, charges every matrix it builds to a
  work budget before building it, and limits its depth to 512 pattern columns. A check over either limit is rejected
  with `semantic:E0054` (the message says which), never assumed exhaustive. Duplicate field and variant names are
  detected in linear time.
- Fields and variants were found by name with a scan of the declaration, and code generation copied every field or
  variant name of the declaration for each field access, record literal, enum constructor and `?`; checking a
  non-generic record literal compared every initializer with every other one and with every declared field. Over wide
  declarations this was quadratic: a literal of a 65,535-field record took about 11 s to check and 4 s to compile.
  Each declaration now keeps its member names sorted, a lookup is a binary search that allocates nothing, and the
  literal check is linear (about 0.04 s and 0.02 s for that record), with the same diagnostics in the same order.

### Added (A4 modules — EXPERIMENTAL Alpha)

- **Modules and imports.** A program can span several `.pr` files, resolved at compile time and compiled together into
  one bytecode module (no module initialization at run time). Module paths use `.`: absolute (`geo.shapes`, from the
  package root), relative (`.shapes`, `..geo.shapes`) and rooted in a library package (`@mathlib.stats`); `@std` is
  reserved. Import forms: `import P`, `import P as a`, `from P import x, y as z`, `from P import *`. Qualified access
  `m.f`, `m.K`, `m.T`, `m.T<A>`, `m.T { … }`, `m.E::V(…)` and the constant pattern `m.K`. See the language reference §16
  and the RFC-0007 Alpha subset (ADR-0026).
- **Visibility.** Declarations are private to their module unless marked `pub`; named re-exports
  `pub from P import x [as y]`. New diagnostics: `E0043` (private), `E0044` (no such public item), `E0045` (private type
  in a public signature), `E0046` (duplicate binding or import), `E0047` (ambiguous name at use), `E0048` (module alias
  shadowed), `E0050` (intrinsic prelude value in a shadowing module), warning `E0051` (wildcard name hidden).
- **Name resolution.** Explicit names prevail over wildcard names; conflicting wildcard names are an error only where
  they are used; prelude shadowing is per module.
- **Module resolution** with logical identity (package + path), cycle rejection (`M0007`), deterministic compilation
  order and byte-identical output for identical inputs, and resolution limits charged before the work (`M0008`;
  provisional defaults listed in the language reference §16.8). Diagnostic codes `module:M0001`–`M0008`,
  `M0010`–`M0014`; syntax `S0016` (import after a declaration) and `S0017` (malformed module path, `pub import`,
  wildcard re-export).
- **`pura run` options** `--package-root DIR` (application root) and `--root ALIAS=DIR` (library package imported as
  `@ALIAS`). See [cli-reference.md](cli-reference.md).
- **Linux source provider.** Every source file is read beneath its package root with kernel-enforced confinement
  (`openat2`: no symbolic links, no escape, no mount crossing), regular files only, bounded reads; it fails closed
  without kernel support. Uses the external crate `rustix` (exact version, isolated in `crates/pura-source-linux`). See
  `docs/internals/source-provider.md`.
- **VM entry admission.** Only a plain, non-generic `fn main() -> Unit` is admitted; two or more plain `main`
  functions are refused (`AmbiguousEntryPoint`).

### Changed (A4 modules)

Compatibility for existing single-file programs:

- `import`, `from`, `as` and `pub` are reserved words.
- An entry file larger than 16 MiB is rejected (exit status 66; the message names `module:M0008`).
- A `record` or `enum` named `Int`, `Float`, `Bool`, `String` or `Unit` is an error (`E0021`).
- A `const` named like a generic function is an error (`E0005`).
- A generic `main` is an error (`E0003`), and the VM refuses a generic entry point.
- Prelude-shadowing messages (`E0041` and the related native messages) say "module" instead of "program"; codes are
  unchanged.
- The VM refuses a bytecode module with two plain `main` functions (ambiguous entry) instead of running the first.
- A symbolic-link entry file is rejected (exit status 66); run the file it points to by its own path. A directory given
  as entry file reads `source file rejected: directory` (exit status 66).
- An entry that is not a regular file — a FIFO, a socket, a device, `/dev/stdin`, `/dev/fd/N` or a process
  substitution `<(…)` — is rejected without being read or waited on (exit status 66). Such entries used to be read;
  for example `pura run /dev/null` exited with status 2 (no `main`) and now exits with status 66.
- On systems without a source provider (anything other than Linux on x86-64 or 64-bit ARM, for example macOS or
  Windows), `pura run` refuses to load source files (exit status 66, `no safe source access on this system`) instead of
  reading them unconfined. The compiler and VM libraries do not require Linux.

### Fixed (A4 modules)

- `pura run` panicked when an argument was not valid UTF-8; paths are now taken as the operating system gives them (a
  `--root` alias must still be valid UTF-8, since it is a module name).
- With `--package-root`, a symbolic link or `..` beneath the root in the entry's spelling is refused instead of being
  resolved away, and an entry spelled relative to a root above the working directory (`--package-root ..`) is found.
- Whitespace around a dot inside a module path is reported as `syntax:S0017` in every position.
- An import whose path is rejected as malformed is dropped: nothing is resolved or read for it, and the rest of its line
  is not parsed as another declaration.
- Name binding no longer copies imported names into every importing module: names and function signatures are shared,
  and qualified access `m.x` goes through one export table per module. A new resolution limit, **name-binding bytes**
  (default 64 MiB, ceiling 1 GiB), bounds the work of propagating long names into many modules (`module:M0008`).
- A wildcard-imported type named `Option` or `Result` no longer removes the prelude constructor shorthands
  (`Some`, `None`, `Ok`, `Err`) of the importing module; the type name itself stays ambiguous where it is written.
- An entry file whose name is not a module file name (for example `main`, without `.pr`) has no importable location,
  so `import main` names the module file `main.pr`.
- `--root` aliases that the resolver rejects are reported (`module:M0010`) without opening their directories.
- An entry spelling that requires a directory (`main.pr/`, `main.pr/.`, `.`, `..`) or is empty is an input error
  (exit status 66); a symbolic-link entry is refused without advising to follow it.
- A declaration of a module other than the entry is named `<module>.<name>` throughout compilation; a long module
  path times many declarations could make that cost far more memory than the source. A new resolution limit,
  **declaration-name bytes** (default 64 MiB, ceiling 1 GiB), is checked before analysis starts (`module:M0008`).
- The tool that produces encoded bytecode checks that the module it produced loads under the decoder's limits, and
  reports it otherwise instead of returning bytecode that could not be loaded.
- Limits passed directly to the multi-module analysis are validated like the resolver's (`module:M0010` outside
  `[1, ceiling]`).
- `--root` configurations are validated as a whole (aliases, duplicates, counts) before any library root is opened.
- The inference error for a prelude constructor no longer suggests `Option::<…>::None` (or `Result::<…>::Err`) where
  that type name cannot be written in the module.
- When the source provider cannot start, the error names the operation that failed (opening, inspecting or probing
  `/proc`, `openat2`, the descriptor-table probe) and keeps the operating system's errno wording.

### Added (A3 optional and fallible values, in progress — EXPERIMENTAL Alpha)

- **Prelude `Option` and `Result`.** `Option<T> { None, Some(T) }` and `Result<T, E> { Ok(T), Err(E) }` are available
  in every program. `Some(x)`, `None`, `Ok(x)` and `Err(e)` construct them without qualification. A top-level
  declaration with one of these names shadows the prelude item (warning `E0041`); a program that does not use the
  prelude compiles to the same bytecode as before. See the language reference §14.
- **Expected-type completion for enum constructors.** A constructor whose payloads leave a type argument unfixed
  takes it from the expected type of its position (annotated binding, assignment, return value, call argument of
  known parameter type, record field or enum payload of known type, enclosing constructor payload), for every
  generic enum. Arguments fixed by the payloads are never overridden. The work is charged to the inference budget.
- **`match` on open generic enum applications.** Inside a generic function, `match` accepts values such as
  `Option<T>` or `Result<A, B>`; payload bindings have the symbolic payload types and exhaustiveness is checked as
  for concrete instances.
- **The `?` operator.** `expr?` yields the success payload of a `Result`/`Option` or returns `Err(e)`/`None` from the
  enclosing function or closure. It requires the identical error type (no implicit conversion, `E0035`) and a
  `Result`/`Option` operand (`E0034`); inside a closure it exits the closure. Postfix, same line as its operand.
- **Unused-value warning.** An expression statement producing a `Result` or `Option` is reported (`E0036`);
  `let _ = expr` discards it explicitly.

- **The `Error` type.** A prelude type for failures (message, secondary errors, omitted count; printable only) with the
  natives `error`, `error_message`, `error_secondary_count`, `error_secondary` and `error_omitted_count`. See the language
  reference §15.1.
- **`defer` and `using`.** `defer` registers a cleanup of the enclosing block; `using` acquires a native resource for its
  body and releases it when the body is left. Cleanups run last first on every exit; a failing cleanup turns a successful
  result into `Err` or is attached to the error in flight. A `defer` body cannot leave by `return` or `?` (`E0037`); a
  fallible cleanup needs a `Result<T, Error>` context (`E0038`); a `using` initializer must acquire a resource (`E0039`);
  resources cannot escape their `using` scope (`E0040`, `E0042`); syntax `S0014`/`S0015`. The language catalog declares no resource type yet. See the language reference
  §15.2–§15.6.
- **Unwinding.** A controlled panic now runs the registered cleanups of every frame, last first, before the run ends
  with exit status 1; cleanup failures while unwinding are reported (bounded), and a resource-limit failure still ends the
  run at once.
- **Bytecode format v6 (foundations).** The primitive `Error` and native handle leaves, intrinsic `Option`/`Result`
  definitions, and four instructions for cleanup entries and error aggregation (`CleanupPushClosure`,
  `CleanupPushDispose`, `CleanupRun`, `ErrAppend`). The verifier checks the native catalog, the intrinsic shapes,
  module-relative native returns, per-frame cleanup shapes (limit `max_cleanup_depth`, default 256, maximum 4096) and
  transitive handle confinement; the VM adds immutable error values, a generation-checked handle table and per-frame
  cleanup stacks, with five new execution limits validated before execution. The language features built on them are
  listed above. See `docs/internals/bytecode-encoding.md` and `docs/internals/vm-runtime.md`.

### Changed (A3, in progress)

- `using` and `defer` are reserved words. `error`, `error_message`, `error_secondary_count`, `error_secondary` and
  `error_omitted_count` are reserved native names (`E0022` for a function or constant of that name). A top-level item
  named `Error` shadows the prelude type (`E0041`).
- The conformance fixture `no_feature_bleed_using` (a `using` without a body) now expects the syntax error `S0014`
  instead of `S0005`; the new fixture `using_not_acquisition` expects `E0039`.

- `pura run` reports the warnings of a successful compilation on stderr (previously they were not shown); the exit
  status and stdout are unchanged.

- The bytecode format version is 6; format-v5 modules are rejected with `UnsupportedVersion`. The generated fuzz seed
  corpus is now format v6 and the previous v5 corpus is kept as rejection seeds.

- `let _` may be repeated in one scope; each declares a fresh `_` (previously a redeclaration error, `E0021`).
  `_` remains an ordinary, readable binding.
- Enum constructors and record literals in a `const` initializer are reported as non-constant expressions
  (`E0020`). Such constants could not be evaluated: an enum constant was accepted while unused and failed with an
  internal lowering error when used.
- The conformance fixture `no_feature_bleed_question_mark` now expects `E0034` (its operand is an `Int`) instead of
  an unknown-character error; the former rejection fixture for `match` on open applications is renamed
  `generic_open_match_supported` and runs the function.

### Fixed (A3, in progress)

- A `?` or a `match` used as a later call argument or as a right operand (for example `pick(x, y?)`,
  `f(7, match o { … })` or `1 + y?`) could overwrite the values already computed for earlier arguments or operands,
  giving a wrong result or bytecode that verification rejected; both now keep every earlier value.
- A generic definition whose field or payload applies the prelude `Option`/`Result` (for example
  `enum Wrap<T> { W(Option<T>) }`) in a program that mentions that type nowhere else compiled to bytecode that
  verification rejected.

- A function whose body ends with an `if` without `else` whose branch returns (for example
  `fn g(x: Int) { if x > 0 { return } }`) compiled to bytecode that verification rejected; it now compiles and runs.

- A top-level `const` whose initializer named a generic enum constructor, a generic record literal or a generic
  function call made the compiler panic (an internal table was read before it was built). It is now reported as a
  non-constant expression (`E0020`).

### Added (A2 functions, in progress — EXPERIMENTAL Alpha)

- **Function types and function values.** `fn(P…) -> R` is a structural, invariant type (at most 255 parameters,
  `E0033` above). A top-level function's name in value position is its function value; a generic function becomes
  a value with explicit type arguments (`ident::<Int>`, also `ident::<T>` inside a generic function) or, without
  them, with the type arguments its expected function type fixes (`let a: fn(Int) -> Int = ident`, a call argument,
  a return, a field or payload of a non-generic record or enum, an assignment); an unfixed, conflicting or
  mismatched inference is `E0031`. Function types may mention the type parameters of a generic declaration
  (`fn apply<T>(f: fn(T) -> T, x: T) -> T`, `record Handler<T> { run: fn(T) -> T }`). Calls work on any postfix expression (`f(a)(b)`,
  `r.run(x)`, `(g)(1)`), with the callee evaluated before the arguments. Function values are `Equatable` (by
  value identity: the function and its type arguments) and `Printable` (`<fn(Int) -> Int>`), never `Hashable`
  or `Comparable`. See the language reference §13.
- **Closures with immutable captures.** A closure literal `fn(params) -> R { body }` is an expression of type
  `fn(params) -> R`. Locals and parameters of enclosing functions and closures used in the body are captured by
  value when the closure is created (nested closures capture through their parents); captured bindings cannot be
  assigned. Every evaluation creates a new closure, compared by identity, also without captures. A literal may name
  itself, `fn name(…) { … }`, to call itself from its body. A literal followed directly by `(` is `S0012`; a
  statement starting with `fn` is `S0013`. At most 256 captures per closure and 64 nested literals (`E0033`).
  Closures may appear in generic functions, where they are generic like the function. See the language reference
  §13.5.
- **Shared mutable captures.** A closure may capture a `var`: the enclosing function and the closures that capture it
  share one variable (a cell), and a `var` declared in a loop body is a new variable per iteration. Its type must be
  function-free — no function type directly, in a record or enum field at any depth, or in a type argument —
  otherwise `E0032`. A type that mentions a type parameter is not function-free (the parameter may stand for a
  function type), so such a `var` cannot be captured either. Bytecode: cells are verified and executed; a function
  without type parameters may carry a closed type table naming cell element types; every value use of a cell is
  rejected (`CellMisuse`).
- **Bytecode format v5.** The instance table becomes a closed type table holding instances and closed function
  types; a `Func` type expression (tag `0x09`); every function carries a kind (plain function or closure body)
  and a capture-slot list; opcodes 26–33 are appended (`MakeFunc`, `MakeClosure`, `CallIndirect`, `GetCapture`,
  `CellNew`, `CellGet`, `CellSet`, `LoadSelf`). The pipeline accepts only v5 and rejects v1–v4
  (`UnsupportedVersion`). Every construct of the format is verified and executed, in generic code too: function
  types over type parameters, `MakeFunc`/`MakeClosure` with type arguments that mention the enclosing type
  parameters, generic closure bodies (whose creation stores the resolved type environment), cells and `LoadSelf` in
  generic functions. The signature identity of every generic executable instance that execution can need is
  established by verification and only looked up at run time (`Verified::instance_sig`, which replaces the earlier
  per-site `Verified::make_func_sig`); `pura_vm::Frame::tenv` is now a shared `Option<Rc<Vec<ClosedArg>>>`
  (`Frame::tenv_slice()` reads it), so a function value made by `LoadSelf` and an activation entered through a value
  share their type environment instead of copying it.
- **Limits.** `max_function_type_params` (default 255, ceiling 4096) and `max_captures_per_closure` (default
  256, ceiling 4096) in `DecodeLimits` and `VerifyLimits`; a value above the ceiling is `UnsupportedLimit`
  before any input is read.

### Changed (A2 functions, in progress)

- **Verifier memory.** The dataflow state kept for each instruction now shares structure with its predecessor's
  instead of copying it. Verdicts and the work charged are unchanged (the same modules are accepted at the same
  budgets); the memory retained shrinks sharply on long straight-line code — for example from about 1.4 GB to
  27 MB for a function writing 12,000 registers, and from 1.38 GB to 24 MB for a 5,700-operand sum. Retained memory
  still grows with the work performed; it is not a fixed bound.
- **Compatibility: the generic and metadata budgets have supported ceilings.** `VerifyLimits::max_distinct_instantiations`
  (4,096), `max_type_expr_nodes` (65,536), `max_function_instantiations` (4,096), `max_substitution_work` (1,048,576),
  `max_capability_derivation_work` (1,048,576) and `max_generic_metadata_bytes` (16,777,216) may no longer be configured
  above their defaults (exported as `MAX_SUPPORTED_*`). A larger value is rejected with `VerifyError::UnsupportedLimit`
  before the module is examined, never clamped. Lower values and the defaults behave as before; a caller that configured
  higher values must lower them.
- **Compatibility: the type-parameter limit has a supported ceiling.** `DecodeLimits::max_type_params_per_decl` and
  `VerifyLimits::max_type_params_per_decl` (16 type parameters per declaration by default) may no longer be configured
  above 16 (exported as `MAX_SUPPORTED_TYPE_PARAMS_PER_DECL`). A larger value is rejected with `UnsupportedLimit` before
  any input is read (decoder) or before the module is examined (verifier), never clamped. Lower values and the default
  behave as before. The ceiling bounds the per-step work of lookups keyed by a value's type arguments.
- **Compatibility: verifier work limits have supported ceilings.** `VerifyLimits::max_fixpoint_work` and
  `VerifyLimits::max_total_instructions` may no longer be configured above their defaults (67,108,864 and
  4,194,304, exported as `MAX_SUPPORTED_FIXPOINT_WORK` and `MAX_SUPPORTED_TOTAL_INSTRUCTIONS`). A larger value is
  rejected with `VerifyError::UnsupportedLimit` before the module is examined, instead of being accepted. Lower
  values and the defaults behave as before; a caller that configured higher values must lower them.
- **Diagnostics name types as written.** Messages that mention a type now render function types by their
  signature (`fn(Int) -> Int`) instead of the bare word `function`, and every type rendering in a diagnostic is
  limited to 64 type nodes, the rest elided as `…`: a short program whose generic types form a large shared
  structure can no longer make a diagnostic message exponentially long. A rendered type is also limited to
  4,096 bytes, the marker included: a longer rendering — for example one that repeats a very long type name —
  keeps its longest prefix that ends on a character boundary, followed by `…`. Renderings within both limits are
  complete. Names that a message copies from their declarations rather than from the code it points at — a
  record named in a missing-field error, a declared field missing from a literal, the record or enum of a
  duplicate field or variant — are presented within the same 4,096 bytes. The limits apply to each rendered type
  or name, not to a whole message or compilation, and limit presentation only: names of any length are still
  accepted. The number of diagnostics per compilation keeps its
  existing limit. Diagnostic codes are unchanged.
- **Compatibility: lexical call resolution.** A call `f(…)` resolves its callee like a value reference: a local
  or parameter named `f` shadows a top-level function `f`. A non-function binding is now `E0007` (previously the
  top-level function was called); a binding of a function type is called. This is the only behavior change for
  previously accepted programs. The `E0007` message for a non-callable binding now names its type.
- **Resource accounting of the closed type table.** At decode, in the verifier and in the compiler, a
  closed-table function type counts `1 + p` type-expression nodes (`p` = primitive parameters and return) toward
  the node budget; a serialized instance counts no node, as before, and remains bounded by the instance budget and
  the metadata budget; an instance generated by the verifier counts `1 + p`, as before. Every entry's metadata cost
  is its exact encoded size (an instance costs one byte more than before: the entry kind byte). The declared
  closed-table count is checked against the remaining metadata budget (at least 3 bytes per entry) before any
  entry is read, and before a directly constructed table is copied. Every interning attempt of a
  verifier-generated entry charges the substitution-work budget `1 + n` before hashing, whether it hits or misses.
  The compiler charges the expansion-size estimation of each serialized type (distinct nodes plus child
  references) to the same substitution-work budget, before the work. Node-budget boundaries of previously accepted
  programs are unchanged; a module within a few bytes of the metadata budget can be rejected (one byte per
  instance).

### Fixed (A2 functions, in progress)

- **Constants in match-arm blocks.** A `const` declared inside a block arm of a `match` was never evaluated, so a
  program using it failed with an internal lowering error (`E0026`). Constant evaluation now visits every block nested
  in an expression — match-arm blocks and closure bodies — like the statement blocks it already visited.
- **Stack safety of long chains.** Binary-operator chains (`a + b + …`), field-access chains (`r.a.b.…`) and
  `else if` chains are built by loops and bounded by no syntax-depth level, yet their syntax trees are as deep as
  they are long; parsing (`else if`), semantic analysis, constant evaluation, lowering, AST rendering and AST
  destruction followed them recursively and aborted with a native stack overflow on long enough chains (about
  10⁴ links on an 8 MiB stack). Every stage now follows these chains with loops; behavior, diagnostics and
  generated bytecode are unchanged. The native stack no longer limits chain length; the work a chain causes
  remains limited by the compiler's and the verifier's budgets, which are not a fixed bound on memory (known
  limitation KL-A2-05).
- **Program size is limited while code is generated.** The compiler charges every instruction it emits against
  the verifier's limit on a program's total instructions (4,194,304) before storing it, aggregated over the
  whole program. A program over the limit — for example an assignment through a very long field path, whose code
  grows quadratically — is rejected with `semantic:E0026` at the first instruction that does not fit, instead of
  its code being produced in full and then rejected by verification. This limits the amount of generated code,
  not the compiler's total memory or time: the code stored up to the limit and the work before code generation
  still use memory of their own, and that work is not bounded by the instruction count — resolving a field takes
  time proportional to the record's width (known limitation KL-A2-05). Accepted programs, their diagnostics and their bytecode are
  unchanged.

### Changed (A1.3 generics — EXPERIMENTAL Alpha)

- **`Unit` is `Equatable`.** Two `Unit` values compare equal (e.g. the results of two `Unit` functions:
  `==` is `true`, `!=` is `false`); operand evaluation order and side effects are preserved. (There is no `()`
  literal expression.) Direct, generic (a parameter bounded `Equatable`), and structural equality
  (a `Unit` field/payload) are now consistent. `Unit` remains **not** `Hashable` and **not** `Comparable`.
  (Normative: RFC-0003 "Equality and hashing".)
- **Bytecode verifier: generic (v4) modules are verified.** Generic type definitions and functions,
  open type expressions, the module instance table, `TypeRef::Open` constructions, call type arguments and
  `ValueEq`/`ValueCmp` are now checked instead of being rejected outright: bound entailment on every type
  application, a growth check against unbounded instantiation, a frozen canonical instance universe built
  from explicit roots, and a single verification of each generic function body with its type parameters
  abstract. All of it is bounded by aggregate budgets. The native contract (`NativeSig`) gained
  `arg_caps`, the capabilities an abstract-typed argument must provide.
- **VM: generic bytecode executes.** Each activation carries its own type environment, resolved by its
  caller. Open constructions, generic calls and generic return checks resolve types by **lookup only** in the
  verifier's frozen instance universe, which the `Verified` witness now carries
  (`frozen_instances`/`type_resolver`; `TypeResolver::lookup`). A miss is the controlled `InstanceNotFound`.
  Each resolution site is bounded by the new `Limits::max_resolve_work` (`ResolveLimitExceeded`), and its
  work is also charged to the step budget.
  - `ValueEq` executes through the structural-equality engine (IEEE `NaN != NaN`).
  - `ValueCmp` orders `Int` (signed), `Float` (IEEE: an ordered comparison with `NaN` is false) and `String`
    (by Unicode scalar value).
  - A generic entry point is refused (`UnsupportedGenerics`).
- **Compiler: generic source code compiles end to end.**
  - The lowering emits generic record/enum definitions (with their parameter bounds), the concrete
    instances resolved by semantic analysis (in interning order, after the non-generic definitions), and each
    generic function **once**, as a shared body with its bounds and open signature.
  - A generic call carries its resolved type arguments; a construction of an open generic type uses the
    function's open-type table.
  - `==`/`!=` on a type parameter or open application lowers to `ValueEq`, and ordering on a type parameter
    to `ValueCmp`.
  - Generic records, enums (including matching on concrete instances), functions, bounds and inferred or
    explicit type arguments now run from source.
  - Expanding generic recursion is rejected at verification.

- **Resource limits and accounting.**
  - The distinct-instantiation budget (L3, default 4,096) counts instances of **generic** definitions only;
    programs with more than 4,096 non-generic records/enums compile, verify and run again.
  - The configured application-depth limit (L4, default 32) of `DecodeLimits`/`VerifyLimits` may not exceed
    `MAX_SUPPORTED_INSTANTIATION_DEPTH` (256); a larger value is rejected with `UnsupportedLimit` before any
    work (supported minimum thread stack 2 MiB).
  - Comparisons charge their work to the step budget: a `StrEq`/`ValueCmp`/`ValueEq`/`CompositeEq` of `U`
    work units costs `max(1, ceil(U / 64))` steps.
  - `DecodeLimits::max_params` is enforced again on the signature arity.
- **Fixed.**
  - Deeply nested type applications (in a signature or a turbofish) no longer overflow the parser's stack;
    over-deep nesting is the controlled `syntax:S0007`.
  - Ordering on `String` (`<`, `<=`, `>`, `>=`) outside generic code compiled to an internal error; it now
    lowers to `ValueCmp` (lexicographic by Unicode scalar value).
  - The decoder reports a type parameter inside a closed instance entry as `OpenInstance`.
  - Lowering could expand a type that the semantic model shares (for example `dup(dup(…dup(1)…))` with
    `dup<T>(x: T) -> Pair<T, T>`) into a tree of about 2^n nodes before any limit applied, exhausting memory
    on small programs. Each type expression's expanded size is now computed without building it and charged
    against the type-expression node budget (65,536) first; such programs get `semantic:E0031`.
  - Calls and returns of non-generic functions re-resolved their closed parameter and return types on every
    execution, work proportional to the signature size that the step budget did not count. The VM now checks
    them against the signature verification resolved once (`Verified::closed_signature`).
  - The decoder applies the application-depth limit to instance-table entries built through references, as the
    verifier does.
  - A function without type parameters was accepted with a non-empty open-type table, which the format does not
    allow. The decoder and the verifier now reject it (`OpenTableInNonGeneric`).
  - Type arguments on a name that does not exist (`Nope::<Int> { … }`, `Nope::<Int>::V(…)`, `nope::<Int>(…)`) were
    reported as "not generic and takes no type arguments", as if the type or function existed; they now get the
    unknown-record, unknown-enum or not-callable diagnostic. Existing non-generic names keep the "not generic"
    diagnostic.
  - The language reference said type arguments are inferred from the arguments in general; a generic function
    infers them only from parameters declared as a bare type parameter, and the reference and known limitations now
    say so.
  - A generic record or enum whose definition refers to itself (directly, indirectly or through a type
    argument) was accepted by semantic analysis when never instantiated and then rejected only by bytecode
    verification as a cyclic type definition; semantic analysis now rejects it at the declaration
    (`semantic:E0024`), the same rule the verifier applies. A non-generic definition referring to itself through
    a generic instance (e.g. `record Node { b: Box<Node> }`) is reported the same way.
- **Fuzzing (development only).** A new `exec` target; a deterministic generator for the format-v4 seed corpus
  (`crates/pura-cli/examples/fuzz_seeds`, manifest `fuzz/seeds/v4-corpus.sha256`).

### Added (A1.1 + A1.2 composite types — EXPERIMENTAL Alpha)

- **Composite types (Alpha A1.1 + A1.2)** on **bytecode v3**:
  - **Records** — declaration, named construction, field access, `var`-rooted field mutation with
    copy-on-write value semantics; recursive composites rejected.
  - **Enums** — declaration with positional typed payloads, `Name::Variant(args)` construction.
  - **Pattern matching** — `match` with variant/literal/binding/wildcard and nested patterns,
    payload-aware **fail-closed exhaustiveness**, first-match, single scrutinee evaluation.
  - **Structural equality** — `==` / `!=` on records/enums (nominal, IEEE `NaN`, allocation-independent,
    resource-bounded) via the v3 `CompositeEq` opcode (A1.2).
  - Structural `print` for composites.

  See [docs/language-reference.md §11](language-reference.md), [docs/feature-matrix.md](feature-matrix.md),
  and [docs/known-limitations.md](known-limitations.md) (KL-A1-01..05). Specifications: RFC-0001/0003/0005.
