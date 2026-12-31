# Bytecode Encoding and Decoding

**Status:** IMPLEMENTED; the current format is **version 13** (EXPERIMENTAL). Crate: `pura-bytecode` (module
`encode`). The semantic **verifier** and **execution** by the VM are separate steps (`bytecode-verification.md`,
`vm-runtime.md`). Spec: `MILESTONE_0.md` §7/§11.

> **Format versions.** The sections *Format*, *Binary-format fixtures* and the fixture tests describe the
> original M0 layout (version 1). The current encoder writes, and the decoder accepts, **only version 13**
> (§ *Format version 13* and § *Format versions 9–12* below, which build on the layouts of versions 4–8 described after
> them); versions 1–12 are rejected with `UnsupportedVersion`. The safe-decoding rules, resource bounds, fallible
> encoder and limit layers apply unchanged to version 13.

## Objective

Serialize a [`BytecodeModule`](bytecode-instruction-set.md) to a byte buffer and decode it back,
with a format that is an **explicit, stable byte layout** — independent of the in-memory Rust types.

## Format (NORMATIVE)

- **Explicit little-endian layout.** Rust structs/enums are **not** serialized directly (no
  `serde`/`bincode` of the internal representation); the byte shape is defined by hand, so it is a
  contract decoupled from the in-memory model.
- **Header:** `MAGIC` (`b"PURb"`, 4 bytes) + `format_version` (`u16`). A decoder rejects a wrong
  magic or an incompatible version.
- **Constant pool:** a `u32` count, then each constant as a **tag byte** + payload — `Int` (`i64`),
  `Float` (`u64` **bit pattern**, so `+0.0`/`-0.0` stay distinct and `NaN` is preserved), `Str`
  (`u32` length + UTF-8 bytes), `Bool` (`u8`), `Unit` (tag only).
- **Functions:** a `u32` count, then each as name (`u32` length + UTF-8) + `arity` (`u16`) +
  `num_registers` (`u32`) + code (`u32` count + instructions).
- **Instructions:** a stable **opcode byte** + operands (registers/indices as `u32`, `argc` as
  `u16`, small enums — `NumBinOp`/`CmpOp` — and booleans as tag bytes, `Return`'s optional value as
  a presence byte + register).
- Encoding is **deterministic**: the same module encodes to the same bytes.

## Format version 13 (current): native identity

Version 13 adds one section, **imports**, between the closed type table and the function table, one instruction,
the integer bit operation (opcode 55, below), and one type-definition kind, the **record with private fields** (kind
`3`, below); every other section and every existing instruction and type-definition encoding is unchanged byte for
byte. The header carries `format_version: u16 = 13`.

| Opcode | Instruction | Operands, in wire order |
|---|---|---|
| 55 | `IntBits` | `op: u8` (`0` `&`, `1` `\|`, `2` `^`, `3` `<<`, `4` `>>`, `5` `>>>`; any other value is `BadTag { what: "integer bit operation" }`), `dst`, `a`, `b` |

Opcodes `≥ 56` are `BadOpcode`.

```text
imports := n_natives: u32, n_natives × (index: u32, name: u32 len + UTF-8, contract_version: u16)
           n_types: u32,   n_types × (kind: u8, id: u16, name: u32 len + UTF-8, contract_version: u16)
```

- A **native import** states, for a native index the module's `CallNative`/`CallNativeT` instructions use, the
  identity of the operation the module was compiled against: the catalog's qualified name and the contract version.
- A **catalog-type import** does the same for a catalog type the module relies on. `kind` `0` is a **handle type**
  (an opaque resource type: one the module's cleanup instructions dispose, or one the contract of an imported native
  names); `kind` `1` is an **opaque value type** (one any type position of the module names, or one the contract of an
  imported native names). Handle-type imports come first; any other kind byte, or a handle-type import after a
  value-type import, is `MalformedImport`. Handle types and value types are numbered separately (each from 0).
- **Opaque value leaf:** `TypeExpr` and closed-table argument tag `0x10` followed by a `u16` value-type id (3 bytes,
  charged like a handle leaf). Tags `0x05`, `0x08` and `≥ 0x11` remain `UnknownTypeExprTag`.
- Decoding bounds: each count is checked against its supported ceiling (`MAX_NATIVE_IMPORTS` 2^16,
  `MAX_TYPE_IMPORTS` 2^17) before any entry is read, and the lists grow only with the bytes present; a name is at most
  `MAX_IMPORT_NAME_BYTES` (256) bytes, checked with the string limits (and charged to the aggregate string-byte budget)
  before its bytes are taken; invalid UTF-8 is `BadUtf8`.
- Order and meaning are the verifier's: it requires every list in strictly increasing order and binds every entry to
  the host registry's identities before any function is verified (`bytecode-verification.md`, *Native identity*).
- An identity names a contract. It is **not** an authentication of the module: it does not prove where a module came
  from, that it is unmodified, or that its author is trusted.
- A version 12 module (no imports, so no identity for its natives) is refused by version and recompiled.

**Record with private fields (type-definition kind `3`).** A record that declares at least one private field is
written with kind `3` and the kind-`0` layout, except that each field carries a **flags byte** after its `TypeExpr`:

```text
record3 := kind: u8 = 3, name, n_params: u16, n_params × capability byte,
           n_fields: u16, n_fields × (name, TypeExpr, flags: u8)      flags bit 0 = private; bits 1–7 reserved
```

- A record without private fields is written as kind `0`, exactly as before, so every module whose records have no
  private field encodes byte for byte as without this kind. The encoder chooses the kind from the flags it writes,
  so the encoding stays canonical.
- Decoding: a reserved flag bit is `BadTag { what: "record field flags" }`; a kind-`3` record with no private field
  is `BadTag { what: "record field flags (kind 3 without a private field)" }` (it is not the canonical encoding of
  any record); an input that ends where a flags byte is due is `UnexpectedEof`. The field count and every other
  bound are those of kind `0`. Kinds `≥ 4` are `BadTypeDefKind`.
- In memory the flags are the record's `FieldVisibility`. It has no execution semantics: construction, field access,
  equality and hashing treat private fields like the others. The verifier only checks that the visibility describes
  the record's fields (a module built in memory may not); `print` renders the public fields followed by `..`
  (`vm-runtime.md`, *`print`*). Field privacy is a compile-time access rule of the declaring module; the flag in
  the module is not an access control and gives no protection against a module that reads the field by index.

## Format versions 9–12 (previous)

Each of versions 9 to 12 extends the previous one with new opcodes and leaves every existing encoding unchanged byte
for byte; a module headed by an earlier version is refused by version (`UnsupportedVersion`) and recompiled, never
reinterpreted. Version 12's header carried `format_version: u16 = 12`. Registers are `u32` and a `TypeRef` is encoded as in
version 4, as everywhere.

| Version | Opcode | Instruction | Operands, in wire order |
|---|---|---|---|
| 9 | 48 | `UpvalOpen` | `dst`, `src`, `ty: TypeRef` |
| 9 | 49 | `UpvalClose` | `reg` |
| 9 | 50 | `GetUpval` | `dst`, `idx: u16` |
| 9 | 51 | `SetUpval` | `idx: u16`, `src` |
| 10 | 52 | `CollKey` | `op: u8` (`0` `Map.contains_key`, `1` `Set.contains`, `2` `Set.insert`, `3` `Set.remove`, `4` `List.push` — the last since version 11; any other value is `BadTag`), `dst`, `coll`, `key` |
| 11 | 53 | `MapMatch` | `op: u8` (`0` `Map.get`, `1` `Map.remove`; any other value is `BadTag`), `map`, `key`, a flag byte (`0` no destination, `1` followed by `dst`; any other value is `BadTag`), `val: u8` (the primitive tag of `Unit` `0`, `Bool` `1`, `Int` `2` or `Float` `3`; any other value is `BadTag`), `none: u32` |
| 12 | 54 | `MapSetInt` | `map`, `key`, `src`, `val: u8` (as `MapMatch`'s) |

(Version 13 adds opcode 55; see above.) The decoder's same-module well-formedness pass checks `UpvalOpen`'s `TypeRef` as
`CellNew`'s (a closed-table id in range; an open-table entry only in a generic function or as a cell element type, and
in range) and `MapMatch`'s `none` target (in range, `IndexOutOfRange { what: "map match target" }`); every other
operand is checked by the verifier (`bytecode-verification.md`).

## Format version 8 (previous)

Version 8 extends version 7 (whose rules carry over unless stated here) for the built-in collections and weak
references. Every encoding of version 7 is unchanged byte for byte; the additions are:

1. **Header:** `format_version: u16 = 8` (superseded by 9–12, which keep its encodings). Versions 1–7 were
   `UnsupportedVersion`; there is no dual decoder.
2. **`TypeExpr` collection tags:** `0x0C` `List<E>`, `0x0D` `Map<K, V>`, `0x0E` `Set<T>`, `0x0F` `Weak<T>`. The tag
   implies the argument count (1, 2, 1, 1), so no count is encoded and an arity mismatch cannot be represented; the
   arguments follow as `TypeExpr`s. A collection node charges one L5 node and 1 byte of L10, and adds one nesting level
   for L4 (shared with applications and function types), checked before its arguments are read. Tags `0x05`, `0x08`
   and `≥ 0x10` remain `UnknownTypeExprTag`.
3. **Closed type table:** kind `0x02` is a closed **collection or weak type**: a constructor byte (`0` `List`, `1`
   `Map`, `2` `Set`, `3` `Weak`; any other value is `BadTag { what: "collection constructor" }`) followed by exactly
   that constructor's number of closed arguments (a primitive, or `0x08` + `u32` naming an **earlier** entry, as for
   the other kinds). The header charges 2 bytes of L10 and one L5 node before the arguments are read; each argument
   is charged as read (primitive: 1 byte and one node; reference: 5 bytes). Whether a `Weak` entry names a list, map
   or set entry, and the capability admissibility of the arguments, are checked by the verifier.
4. **Instructions (opcodes 38–47).** Registers are `u32`, as everywhere; a `TypeRef` is encoded as in version 4
   (`0x00` + `u32` closed-table id, or `0x01` + `u32` open-table entry).

   | Opcode | Instruction | Operands, in wire order |
   |---|---|---|
   | 38 | `CollNew` | `dst`, `ty: TypeRef`, `reserve: u32` |
   | 39 | `CollExtend` | `coll`, `base`, `count: u16` |
   | 40 | `IndexGet` | `dst`, `coll`, `key` |
   | 41 | `IndexSet` | `coll`, `key`, `src` |
   | 42 | `Len` | `dst`, `coll` |
   | 43 | `IterInit` | `state`, `coll`, `mode: u8` (`0` elements, `1` enumerate, `2` keys, `3` values, `4` entries; any other value is `BadTag`) |
   | 44 | `IterNext` | `state`, `dst`, a flag byte (`0` no second destination, `1` followed by `dst2`; any other value is `BadTag`), `exit: u32` |
   | 45 | `MakeWeak` | `dst`, `src` |
   | 46 | `Upgrade` | `dst`, `src`, `ty: TypeRef` |
   | 47 | `CallNativeT` | `native: u32`, `base`, `argc: u16`, `dst`, `ret: TypeRef` |

   In version 8, opcodes `≥ 48` were `BadOpcode`. The decoder's same-module well-formedness pass does not resolve these operands:
   the `TypeRef`s, the `IterNext` exit target, the window ranges and the native index are checked by the verifier
   (`bytecode-verification.md`).

The parametric signatures of the generic collection natives are part of the host's native registry, not of the
encoded module; a module names those natives by index only.

## Format version 7 (previous)

Version 7 keeps version 6's byte layout and instruction set unchanged and changes only the calling convention: call
windows overlap, so arguments are passed in place (`bytecode-instruction-set.md`, "Overlapping call windows"). Its
header carried `format_version: u16 = 7`. The decoder also admits the module's total instruction count against the
supported module-wide cap (2^22) before allocating any function's code, and a host refusal of memory it needs is the
controlled `StorageUnavailable` error; both rules carry over to version 8.

## Format version 6

Version 6 extends version 5 (described below, whose rules carry over unless stated here) for errors and native
resources:

1. **Header:** `format_version: u16 = 6` (superseded by 7, whose layout is identical).
2. **Leaves:** tag `0x0A` is the primitive `Error`; tag `0x0B` followed by a `u16` handle-type id is a native
   **handle** leaf. Both are valid wherever a primitive is (a `TypeExpr` and a closed-table argument). A handle leaf
   costs 3 metadata bytes (L10) and, where a primitive counts a node, one L5 node. Tags `0x05`, `0x08` and `≥ 0x0C`
   are `UnknownTypeExprTag`; a closed-table argument with another unknown tag is `MalformedClosedArg`.
3. **Type definitions:** kind `2` is an **intrinsic** enum: a marker byte (`1` `Option`, `2` `Result`; any other value
   is `BadTag { what: "intrinsic marker" }`) followed by the layout of kind `1`. Kinds `≥ 3` were `BadTypeDefKind`
   (format 13 defines kind `3`, the record with private fields).
   The decoder checks only the encoding; the exact shape of an intrinsic definition is the verifier's.
4. **Instructions:** opcodes 34–37 — `CleanupPushClosure` (`func: u32`, `n_targs: u16` + `TypeExpr`s, `n_caps: u16`
   + registers), `CleanupPushDispose` (`handle`, `ty: u16`), `CleanupRun` (`dst`, a context flag byte `0`/`1`, then
   the context register when the flag is `1`; any other flag value is `BadTag`), `ErrAppend` (`dst`, `primary`,
   `secondary`). Opcodes `≥ 38` are unknown.

The format-v5 seed corpus is kept as rejection seeds: every v5 module is `UnsupportedVersion { found: 5 }`.

## Format version 5 (previous)

Version 5 extends version 4 (described below, whose rules carry over unless stated here) for function types and
function values:

1. **Header:** `format_version: u16 = 5`. Versions 1–4 are `UnsupportedVersion`.
2. **Closed type table** (replaces the instance table, same position): `u32` count, then each entry starts with a
   **kind** byte: `0x00` instance (`base: u32`, `n_args: u16`, arguments — as in version 4) or `0x01` function
   type (`n_params: u16`, the parameters, then the return), every argument being a primitive tag or `0x08` +
   `u32` (a reference to an **earlier** entry, instance or function type). Unknown kinds are
   `UnknownClosedKind`; a type-parameter tag is `OpenClosedType`; a forward or self reference is `ClosedCycle`; a
   repeated entry is `DuplicateClosedType`; a function type with more than `max_function_type_params` parameters is
   `TooManyFunctionTypeParams`, checked before its parameters are read. Every entry adds one nesting level for
   L4. Only instances that apply a generic definition count toward L3.
3. **Functions:** after `num_registers`, a **kind** byte — `0` plain function, `1` closure body (anything else is
   `MalformedFunctionKind`); after the return `TypeExpr`, `n_captures: u16` (at most `max_captures_per_closure`,
   `TooManyCaptures`, checked before any slot is read) and the capture slots, each a kind byte (`0` value, `1`
   cell; otherwise `MalformedCaptureSlot`) plus a `TypeExpr`. A plain function with captures is
   `MalformedFunctionKind`.
4. **`TypeExpr`:** tag `0x09` is a function type — `n_params: u16` (checked against `max_function_type_params`
   before any child is read), the parameters, then the return; it adds one nesting level for L4, shared with
   applications. Tags `0x05`, `0x08` and `≥ 0x0A` are `UnknownTypeExprTag`.
5. **Instructions:** opcodes 26–33 — `MakeFunc` (`dst`, `func: u32`, `n_targs: u16` + `TypeExpr`s), `MakeClosure`
   (`dst`, `func`, type arguments, `n_caps: u16` + registers), `CallIndirect` (`base`, `argc: u16`, `callee`; the
   result lands in `base`), `GetCapture` (`dst`, `idx: u16`), `CellNew` (`dst`, `src`, `TypeRef`), `CellGet`
   (`dst`, `cell`), `CellSet` (`cell`, `src`), `LoadSelf` (`dst`). Opcodes `≥ 34` were unknown in version 5.

**Accounting (exact, aggregate per module, checked before the structure is stored).** L5: one node per serialized
`TypeExpr` node, plus `1 + p` per closed **function type** (`p` = primitive parameters and return; a reference names
an entry already counted). A serialized closed **instance** counts no node, as in format v4: it is bounded by L3
(applications of generic definitions) and L10. L10: the exact encoded size — `TypeExpr` primitive 1, parameter 3,
application header 7, function header 3, each child by its own rule; closed instance `7 + Σ args`, closed function
type `3 + Σ params + ret`, with a primitive argument 1 byte and a reference 5. The closed-table count itself is
checked against the remaining L10 budget before any entry is read (every entry header costs at least 3 bytes); no
storage is reserved from the declared count.

## Format version 4 (previous)

All integers are little-endian. Strings are a `u32` byte length followed by UTF-8 bytes. Sections appear in
this order:

1. **Header:** `b"PURb"` + `format_version: u16 = 4`.
2. **Constant pool:** `u32` count, then tagged constants (unchanged from version 1).
3. **Type definitions:** `u32` count, then each definition: `kind: u8` (`0` record, `1` enum), `name`,
   `n_params: u16` (L1) followed by one **capability byte** per parameter (its declared bounds), then
   - record: `n_fields: u16`, then per field `name` + a `TypeExpr`;
   - enum: `n_variants: u16`, then per variant `name` + `n_payloads: u16` + that many `TypeExpr`s.
4. **Instance table:** `u32` count, then each closed canonical instance: `base: u32` (a type definition),
   `n_args: u16`, and per argument a primitive tag (`0x00`–`0x04`) or `0x08` + `u32` (a reference to an
   **earlier** instance). A type-parameter tag here is `OpenInstance`; a forward or self reference is
   `InstanceCycle`; a repeated entry is `DuplicateInstance`. Compiler output lists the trivial entry
   `App(d, [])` of every non-generic definition first, then the generic instances (the format itself only
   requires a canonical, topologically ordered table).
5. **Functions:** `u32` count, then each function: `name`, `arity: u16` (the parameter count; at most
   `max_params`), `num_registers: u32`, `n_generic_params: u16` (L1) + one capability byte per generic
   parameter, `arity` parameter `TypeExpr`s, the return `TypeExpr`, the function-owned open-type table
   (`u32` count + `TypeExpr`s), then `n_code: u32` + instructions. In a function without type parameters the
   table may hold only **closed** types (it names cell element types for `CellNew`): an entry mentioning a type
   parameter is `OpenTableInNonGeneric`, reported as soon as it is read. Every entry is decoded and charged to L5
   and L10 like any other, whether an instruction names it or not.

**`TypeExpr`** (open type expression): a primitive tag `0x00` Unit, `0x01` Bool, `0x02` Int, `0x03` Float,
`0x04` String; `0x06` + `u16` = type parameter `k` of the enclosing declaration; `0x07` + `base: u32` +
`n_args: u16` + arguments = application. `0x05` and every tag `≥ 0x08` are `BadTag`. Application depth is
checked against L4 before descending; every node is charged to L5 and L10 before it is built.

**Capability byte:** bit 0 Equatable, bit 1 Hashable, bit 2 Comparable, bit 3 Printable; bits 4–7 must be zero
(`MalformedCapabilityBits`).

**Instructions** keep the version-1 encoding (one opcode byte + operands) with these additions: `Call`
(opcode 13) is followed by `n_targs: u16` and that many `TypeExpr`s (its type arguments, in the caller's
scope); `NewRecord` (16) and `NewEnum` (19) carry a **`TypeRef`** — `0x00` + `u32` (an instance-table id) or
`0x01` + `u32` (an entry of this function's open-type table; only in a generic function, `OpenInNonGeneric`
otherwise) — and an explicit
`u16` operand count; `CompositeEq` (23), `ValueEq` (24, `ne` flag + 3 registers) and `ValueCmp` (25, comparison
operator + 3 registers) are the equality and ordering opcodes. `CellNew` carries the same `TypeRef` for its element
type; in a non-generic function it may name the function's (closed) table. Unknown `TypeRef` tags are
`UnknownTypeRefTag`; unknown opcodes are rejected.

**Staged validation.** Stage 1 is structural (tags, widths, counts, L1/L4/L5/L10, no truncation). References
that need a later section — instance-table bases and references, construction `TypeRef`s, call targets — are
resolved after their sections close; a reference out of range is a controlled `DecodeError` there, or a
`VerifyError` for checks owned by the verifier (application base range, arity, parameter scope). Decoder
limits (`DecodeLimits`) include the generic budgets L1, L3 (applications of generic definitions; the
declared table size is bounded first), L4 (configured value at most `MAX_SUPPORTED_INSTANTIATION_DEPTH`;
applied to inline type expressions and to instance-table entries, whose depth is one more than their deepest
referenced entry), L5 and L10, all checked before the work they guard.

## Safe decoding (NORMATIVE, §7/§11)

`decode(&[u8]) -> Result<BytecodeModule, DecodeError>` treats input as **untrusted** and **never
panics or triggers UB**:

- A bounds-checked reader: every read verifies the remaining length first; truncation →
  `UnexpectedEof`.
- Length-prefixed fields are validated against the remaining bytes **before** the data is consumed,
  and the decoder never pre-reserves capacity from an attacker-controlled count beyond what the remaining
  input can hold (a function's code reservation is clamped to the remaining bytes divided by the smallest
  instruction size) — so a bogus length cannot drive an oversized read or allocation.
- Unknown instruction opcodes → `BadOpcode`; invalid small-enum tags → `BadTag`; invalid UTF-8 in a
  string → `BadUtf8`; an incompatible `format_version` → `UnsupportedVersion`; leftover bytes →
  `TrailingBytes`.

All failures are a typed `DecodeError` (implements `Display` + `Error`).

### Resource bounds

The decoder does no work and holds no memory out of proportion to its input. Every count and length
is validated **incrementally**: each pool entry, function, and instruction consumes **at least one
byte** before the next is read, and each read is checked against the remaining input, so a loop
`for _ in 0..declared_count` stops at the first missing byte with `UnexpectedEof`. A declared count
of `u32::MAX` with an empty body therefore fails immediately — it never allocates billions of
entries, never spins, and never hangs. Work and resident memory are **O(input size)**.

The one residual is a **bounded, constant-factor amplification** intrinsic to any deserializer: a
decoded `Const`/`Instr` occupies more memory than its smallest on-wire form (e.g. a `Unit` constant
is one byte on the wire but `size_of::<Const>()` in the `Vec`). This is linear in the input and
requires a proportionally large input to matter — it is **not** a tiny-input amplification attack.
**Linear complexity is not, by itself, acceptable memory:** a large but valid input can still build a
large module, so explicit **decoder load limits** are warranted (layer 2 below). They are **implemented**:
`decode` applies conservative, provisional-for-M0 defaults and `decode_with_limits` lets embedders tune
them; see *Resource-limit layers*.

### Encoder representability — fallible encoder

The format caps every count and length at `MAX_FORMAT_FIELD` (`u32::MAX`). The public contract is

```
encode(&BytecodeModule) -> Result<Vec<u8>, EncodeError>
```

For every module the M0 compiler can build, encoding **succeeds** and produces the **same bytes as a
plain serializer would** — the fallible signature does not change the output for representable
modules (the independent v1 byte fixtures prove this). The **only** failure is a model whose
counts/lengths cannot fit a `u32` field: every length/count passes through the **pure** helper
`field_u32(usize, &str) -> Result<u32, EncodeError>`, which returns `EncodeError::FieldTooLarge`
instead of truncating, wrapping, `unwrap`/`expect`, or panicking. On failure the partially filled
buffer is dropped and **never returned** — no partially serialized artifact escapes.

Register / constant / function / native / offset operands and `arity` / `argc` / `num_registers` are
already held at the format's width in the in-memory model (`u32`/`u16`), so they need **no** narrowing
conversion and cannot overflow in the encoder; only collection **lengths and counts** are fallible.

`EncodeError` categories (typed, `Display` + `Error`):

| Variant | Meaning |
|---------|---------|
| `FieldTooLarge { what, value, max }` | A count or length (`what`) exceeds `max` = `MAX_FORMAT_FIELD`. |

Because `field_u32` is pure over its numeric argument, representability is unit-tested directly —
zero, an ordinary value, the exact maximum (`u32::MAX`), the first non-representable value
(`u32::MAX as usize + 1`), and `usize::MAX` — **without** allocating billions of elements.

## Resource-limit layers

Four **distinct** limit responsibilities must not be conflated. Layers 1 and 2 are implemented here
(format representability in the encoder; decoder load limits enforced by `decode`); layers 3 (verifier
admissibility) and 4 (VM execution) are implemented in their respective crates. The **numeric thresholds
are **ratified provisionally for M0** (revisable per milestone), and nothing here anticipates the verifier or VM internals.

1. **Format representability limits — what the container can express.** Fixed by field widths: every
   count/length ≤ `MAX_FORMAT_FIELD`. Enforced by the **encoder** (`field_u32` → `EncodeError`) and
   symmetric on decode (a `u32` field cannot exceed it). Not configurable — it is the format
   contract. **(Implemented.)**
2. **Decoder load / admission limits — how much untrusted input a single `decode` may accept and
   allocate.** Needed because representability alone permits a large valid module (see the bounded
   amplification above). **Must be enforced *during* decode** — checked incrementally as counts are
   consumed and allocation grows — and **must not** rely solely on a post-decode check, since the
   allocation happens while the `Vec`s are built. The implemented shape is a `DecodeLimits` policy with
   **individual** caps (max input length; max constants; max functions; max code length per
   function, 2^20 instructions by default; max string-constant bytes) and one **cumulative** cap on the
   string bytes of the whole module, with **conservative defaults** and an opt-in `decode_with_limits` for
   embedders to tune. The decoder also admits the **total** instructions of a module against the supported
   module-wide cap (2^22, the verifier's maximum `max_total_instructions`) **before** allocating each function's
   code: a module over the cap is refused at decode time (`LimitExceeded { what: "total instructions" }`), before
   any later decoding error in the same input. Each function's code storage is reserved for at most the
   instructions the remaining input can hold (every instruction is at least 2 bytes), so a short input declaring a
   long function does not reserve storage out of proportion to it. A host refusal of that reservation is
   `DecodeError::StorageUnavailable { what: "code storage" }` — a resource failure, not a format or limit error. Decoded memory remains bounded only through
   these caps together with the input-length cap (per-instruction register lists and allocator overhead are linear
   in the input, not in the instruction count). Thresholds ratified provisionally for M0 (revisable per milestone). **(Implemented; thresholds provisional for M0.)**
3. **Verifier admissibility limits — step 7.** Semantic bounds that decide whether an already-loaded,
   well-formed module may *execute*: registers referenced below `num_registers`, arity against the
   callee's signature, control-flow validity, the native registry. Distinct from load limits.
   **(Implemented at step 7; resource thresholds provisional for M0.)**
4. **VM execution limits — M0.4.** Runtime budgets bounding *execution*, not loading: call/stack
   depth, allocation during execution, and the optional finite step budget (ordinary execution has no cumulative
   instruction limit; see [vm-runtime.md](vm-runtime.md)). **(Implemented in M0.4; thresholds provisional for M0.)**

**Responsibility map:** encoder → layer 1; decoder → layer 1 (symmetric) + layer 2; verifier → layer
3; VM → layer 4. A successful `decode` means *structurally sound and within load limits*, **not**
*admissible for execution* (that is the verifier) and **not** *safe to run unbounded* (that is the
VM).

## Well-formedness vs. the verifier (scope boundary)

After structural decoding, `decode` runs a **lightweight well-formedness check** of same-module
references: every `ConstIdx` points into the pool, every jump target points into its own function's
code, and every `Call` names an existing function (`IndexOutOfRange` otherwise).

The **full semantic verifier is step 7** and is intentionally *not* done here: register
initialization on all paths, control-flow validity, arity against the callee's signature, type
consistency, and the native-function registry (`NativeIdx`, resolved at runtime). A decoded module
is therefore *well-formed as a container*, not yet *verified as executable*.

## Invariants

- Round-trip identity: `decode(encode(m)) == m` for any module the compiler produces (tested on real
  M0 programs: `print`, arithmetic, functions, recursion, `if`/`while`, short-circuit).
- `-0.0` and `NaN` survive (floats encoded by bit pattern); strings keep exact UTF-8.
- Decoding malformed bytes yields a controlled `DecodeError`, never a panic/UB/uncontrolled
  allocation.
- Encoding is deterministic.

## Binary-format fixtures

Beyond round-trip tests, the suite pins the wire format with **hand-authored byte vectors** written
from this spec (format version 1), **not** produced by the encoder under test. Each fixture is
checked both ways — the encoder must emit exactly those bytes, and the decoder must accept exactly
those bytes and rebuild the model — covering magic, version, endianness, constant tags, opcode
identity, operand order/width, length/count fields, and the `Float` (incl. `-0.0`), `Bool`, `Unit`
and UTF-8 representations. These fixtures are tied to **format version 1**; they are **not** a
promise of permanent M0 format stability (the version field exists precisely to allow change).

## Testing

`pura-bytecode` unit tests: round-trip over every instruction and constant kind; determinism;
`-0.0`/`NaN` preservation; independent binary fixtures (empty and full modules, exact bytes);
encoder representability (`field_u32`: zero / representable / max / first non-representable /
extreme, pure, no giant allocation) and the fallible `encode` (`Ok` for valid modules, `EncodeError`
on overflow, `Display`); resource bounds (declared `u32::MAX` constant/function/code
counts and an over-long string all fail fast with `UnexpectedEof`, no OOM/hang); and negative inputs
(empty, bad magic, unsupported version, truncation at every prefix, trailing bytes, unknown opcode,
invalid UTF-8, out-of-range constant/jump/function index, exhaustive deterministic single-byte
mutations that never panic). `pura-compile` integration test (`tests/encode_roundtrip.rs`): real
compiled M0 programs round-trip, and encoding is deterministic end to end.

Finite tests are **not** a proof of total robustness; broader coverage-guided **fuzzing** of `decode`
is a tracked work item for homologation.

## References

`MILESTONE_0.md` §7/§11, [bytecode-instruction-set.md](bytecode-instruction-set.md),
[lowering-and-registers.md](lowering-and-registers.md).
