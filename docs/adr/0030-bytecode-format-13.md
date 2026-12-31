# ADR-0030 — Bytecode format 13

- **Status:** Accepted — 2026-12-31. Format contract; maintainer acknowledgement of the incompatibility with previously
  serialized formats. *Accepted is not the same as integrated or conformant.*
- **Supersedes (format only):** format 12. Modules of formats 1–12 are refused (`UnsupportedVersion`) and must be
  recompiled.
- **Language:** English (canonical).

## Context

Format 12 identified a native operation only by its index in the host's catalog, and verification compared contracts
(arity, parameter and result types). Two operations with the same signature (for example `Map.get` and `Map.remove`) were
indistinguishable, so a module could be bound to a different operation in a different catalog without detection. The
native vocabulary also needed opaque value types and composite results, records needed per-field visibility for printing,
and the language gained bitwise operators.

## Decision

Format 13 keeps every format-12 encoding and adds:

1. **Imports section** (between the closed type table and the function table). For every native index a module calls, it
   records the catalog's qualified name and a contract version; for every catalog type it relies on (handle types, then
   opaque value types, with a kind byte), the same.
   - Verification binds the imports to the host's registry **before any function is verified**.
   - Refused cases: a different operation or contract version, an index the catalog lacks, a call to an index that is not
     imported, or a type named without an import.
   - Choosing one operation rather than another of the same signature remains an ordinary program.
   - A contract identity names a contract; **it does not authenticate a module**.
2. **Opaque value leaf** in type expressions and closed arguments (tag `0x10` + `u16` catalog id). Its capabilities come
   only from the registry.
3. **Record type kind 3**: the layout of kind 0 plus one flags byte per field (bit 0 = private). Unknown bits, and a kind 3
   without a private field, are refused. Records without private fields keep kind 0 and their previous bytes.
4. **`IntBits`** (opcode 55, sub-operation byte): bitwise and shift operations on `Int`. Operands and result are `Int`;
   one step under a finite step budget.

## Consequences

- No byte-for-byte equality is claimed between a module serialized in format 12 and the same program in format 13: the
  header, the imports section and the version differ by design.
- Programs that use none of the new features compile to the same functions, register counts and instruction
  sequences as with format 12 (checked on the repository's example and runtime conformance programs); the serialized
  modules differ by the version and the imports section.
- Identity binding happens at verification and adds no work to native calls at run time.
