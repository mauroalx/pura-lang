# CHANGELOG — Pura-Lang

> Changes actually made between versions. Follows "Keep a Changelog" + SemVer (ADR-0017).
> Phase 0 (Zero Code): **no releases** — specification only. Decisions and research live in
> `docs/adr`, `docs/rfcs`.

## [Unreleased]

### Changed (implementation candidate — branch `feat/alpha-a1-generics`, not yet merged)

- **`Unit` is `Equatable`.** `() == ()` is `true` and `() != ()` is `false`; operand evaluation order and
  side effects are preserved. Direct, generic (a parameter bounded `Equatable`), and structural equality
  (a `Unit` field/payload) are now consistent. `Unit` remains **not** `Hashable` and **not** `Comparable`.
  (Normative: RFC-0003 "Equality and hashing".)

### Added (implementation candidate — branch `feat/alpha-a1-composite-types`, not yet merged)

- **Composite types (Alpha A1.1 + A1.2)** on **bytecode v3**:
  - **Records** — declaration, named construction, field access, `var`-rooted field mutation with
    copy-on-write value semantics; recursive composites rejected (D-5).
  - **Enums** — declaration with positional typed payloads, `Name::Variant(args)` construction.
  - **Pattern matching** — `match` with variant/literal/binding/wildcard and nested patterns,
    payload-aware **fail-closed exhaustiveness**, first-match, single scrutinee evaluation.
  - **Structural equality** — `==` / `!=` on records/enums (nominal, IEEE `NaN`, allocation-independent,
    resource-bounded) via the v3 `CompositeEq` opcode (A1.2/CP6).
  - Structural `print` for composites.

  See [docs/language-reference.md §11](language-reference.md), [docs/feature-matrix.md](feature-matrix.md),
  and [docs/known-limitations.md](known-limitations.md) (KL-A1-01..05). Specifications: RFC-0001/0003/0005.
