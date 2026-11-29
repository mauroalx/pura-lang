# RFC-0014 — Serialization, deserialization, and data interoperability

- **Identifier:** RFC-0014
- **Status:** Draft
- **Date:** 2026-11-27
- **Prerequisites:** RFC-0003 (types/Decimal), RFC-0010 (std.io/streams), RFC-0013 (errors)
- **Invariants:** I3 (null safety), I8 (semantics), I5/I11 (resources/streams)

## Maintainer review (2026-11-27) — direction approved, Draft

**Typed serialization and security**
- **(C)** **Compiler metadata** = the preferred approach (no advanced reflection for Beta); evaluate per-type
  descriptors/codecs (size/perf/security). Serializable: primitives, strings, collections, records, nullables,
  compatible generics, **explicitly authorized classes**. Do **not** automatically serialize functions/closures/
  workers/subscriptions/internal reactive state/sockets/connections/native handles. **Reactive state:**
  serialize the **observed value**, never the dependency graph/subscriptions.
- **(C)** **Explicit field authorization**; do **not** expose private/credential/sensitive data.
  Deserialization respects invariants/visibility/null-safety/construction; **no arbitrary instantiation** of
  types chosen by an external document; distinguish **validated construction** from arbitrary execution; **no**
  partial/invalid object.

**Fields, schema, duplicates**
- **(C)** Required/optional/defaults/absent/explicit-null; **absence ≠ null**. Unknown fields: **Ignore
  (default)** / Strict / Capture (explicit + memory limits). **Reject duplicate JSON fields** by default. Schema
  evolution (rename/aliases/defaults/compat); **no** full schema registry for Beta.

**Decimal and numbers (critical)**
- **(C)** **Decimal** serialized **without** an intermediate Float conversion; offer a **JSON numeric**
  representation and a **canonical textual** one (explicit/contract choice). **No** silent number↔string
  conversion. Round-trip (precision/scale/trailing zeros/sign/scientific/limits/overflow/underflow/rounding);
  distinguish preserving the **value** from preserving the **textual representation**. Document that external
  consumers may lose precision reading as **Float64**. Untyped JSON: avoid silent loss of large integers/
  decimals (intermediate representation). **Reject NaN/Infinity** in conventional JSON (unless an authorized
  extension).

**Determinism, cycles, streaming**
- **(C)** Deterministic property ordering/output when needed (**≠** cryptographic canonicalization). Cycles/
  shared refs/identity: **no** promise to preserve identity in tree formats. Integrate **Reader/Writer
  (RFC-0010)**. Distinguish full parse × incremental × record streaming × typed materialization; **not every
  document** deserializes in constant memory. Limits (depth/size/elements/strings/allocation/expansion/
  processing). Error after a partial emission in streaming: **no rollback** of already-sent data. **(OF)** Direct
  parse to the VM = a later optimization.

**Specific formats**
- **(C)** Base64/Hex/percent-encoding = **encoding, not cryptography** (variants/padding/invalid/URL vs form).
  **CSV:** delimiters/quoting/escapes/headers/encoding/line endings/invalid records + **protection against
  formula injection** on export. **TOML:** standard version/dates/numbers/duplicates/interop with project
  config. **XML (Beta-desirable, ERP/integrations):** parse/serialization/namespaces/attributes/streaming/
  security; **XXE disabled by default**; no XPath/XSD/XMLSignature initially.
- **(EI)** Internal Rust libraries, substitutable; the API does not expose serde. Incremental: basic JSON →
  collections/values → TOML/CSV/encodings → typed → Decimal → streaming → optimization → XML. **No** full OOP/
  reflection/FFI/concurrency for basic JSON. **Status: Draft.**

## Summary

Official support for data formats: JSON/TOML/CSV/Base64/Hex/URL required for Beta; **typed** serialization
respecting the type system; lossless numeric precision; incremental streaming; internal implementation via
`serde` & co. (substitutable).

## Goals (to formalize — C/EI/OF)

- **(C)** Modules `std.json`, `std.toml`, `std.csv`, `std.encoding.{base64,hex,url}` (names per RFC-0009); **no**
  additional dependencies for the developer.
- **(C)** **JSON** (RFC 8259): parse/serialization/pretty/compact; explicit handling of duplicate fields,
  Unicode, escapes, out-of-range numbers, max depth, invalid input.
- **(C)** **Typed serialization** (`encode<T>`/`decode<T>`): respect **nominal typing, null safety, required/
  optional/default fields, numerics, generics, unknown fields, nesting**. Do **not** bypass type invariants or
  produce a partially initialized invalid object (RFC-0005). **No** advanced reflection initially; evaluate
  **compiler metadata**.
- **(C)** **Numeric precision** (coordinate with RFC-0003/0008): Int/Float/**Decimal**; overflow/underflow/
  rounding/scientific; **no silent financial loss**; Decimal round-trip.
- **(C)** **Streaming/incremental** (RFC-0010): incremental parse/serialization, batches, backpressure,
  cancellation; **avoid** loading large documents in full.
- **(C)** **Security:** depth/size/allocation limits; malformed; cycles; invalid Unicode; duplicate fields;
  overflow; CPU; XXE (when XML). **Deserialization does not execute arbitrary code** or instantiate unauthorized
  types.
- **(EI)** Internally via **serde/serde_json/toml/csv/quick-xml/base64/hex/percent-encoding** (evaluate
  security/license/maintenance/deps/size); the **public API does not expose** these types; substitutable.

## Non-goals / scope

- **(desirable)** XML (ERP) — Beta-desirable, not required without approval.
- **(future)** YAML/MessagePack/CBOR/BSON/Protobuf. Do **not** require full OOP for basic JSON.

## Dependencies

RFC-0003 (types/Decimal), RFC-0010 (io), RFC-0013 (recoverable errors), RFC-0008 (JSON in columns), RFC-0006
(async streaming). Interop: fs/http/SQLite/Desktop SDK.

## Testing strategy · Acceptance criteria

Standards conformance; round-trip; negatives; **fuzzing**; numeric precision; null safety; typed
deserialization; large documents; depth; memory; interop. Beta: JSON/TOML/CSV without deps, consume JSON from
HTTP, typed, null safety, recoverable errors, encodings. **Explicit approval required.**

## Open questions

1. The **typed-serialization** mechanism — compiler metadata vs limited reflection.
2. **Decimal in JSON** (number vs canonical string) — round-trip/precision.
3. The **unknown-fields** policy (ignore/error/capture).
4. The boundary with `std.io` (direct parsing to the VM's native representation).

## References

Data-access research; RFC-0003/0008/0010/0013.
