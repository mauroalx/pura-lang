# RFC-0003 — Type system, inference, and null safety

- **Identifier:** RFC-0003
- **Status:** Draft · **M0 subset Accepted (granular, 2026-11-27)** — the normative source for M0 is
  `docs/architecture/MILESTONE_0.md`; the rest of the RFC remains Draft.
- **Author(s):** Pura-Lang maintainers (proposal); pending maintainer approval.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0005 (gradual + sound null safety), ADR-0014 (immutable by default), ADR-0002
  (bytecode specialization), ADR-0006 (typed errors), ADR-0007 (cross-worker), ADR-0015 (objects/generics)
- **Prerequisites (RFCs):** RFC-0001 (grammar)

## Maintainer review (2026-11-27) — direction approved, kept Draft

Gradual + local inference + sound null safety approved, **conditional on formalizing the guarantees**.
Guidelines (**C**/**EI**/**OF**):

- **(C)** **`Dynamic` is an explicit type**; the absence of an annotation does **not** make a value dynamic.
  Inferred variables **preserve** their type, unless explicitly `Dynamic`.
- **(C)** Formalize the dynamic↔static boundary, **blame**, diagnostics, conversions, assignments,
  parameters, returns, generics, mutable objects, aliases, and FFI.
- **(C)** Checks **preserve the static guarantees after** the boundary (not only the initial value).
  (Invariant I7.)
- **(C)** **Flow typing** that accounts for mutability, aliases, closures, and invalidation of refinements.
- **(EI)** Generics are **invariant** initially for mutable structures; variance only when formalized (**OF**).
- **(C)** **Nominal** typing predominates.
- **(C)** Distinguish immutable binding / immutable object / transitive immutability. **`let` is NOT a
  guarantee of safe sharing between workers** (I4; consistent with RFC-0004).
- **(C)** Formalize numerics: integer width, overflow, division, NaN, infinity, rounding, conversions.
  **Prohibit silent precision loss in financial operations**; define the semantics of **Decimal**.
- **(C)** Bytecode specialization **preserves exactly** the generic semantics (including errors/overflow) —
  I8.
- **(C)** A comparison with static-typing-by-inference is a **requirement** before finalization. **Do not**
  require an excessively complex type system in the first implementation. **Status: Draft.**

## Summary

Defines **gradual** typing with **local inference** and **sound null safety**, **immutable-by-default**
mutability, the boundaries between dynamic and static code, generics, coercions, and the contract with
bytecode specialization.

## Motivation

ADR-0005/0014 fixed the direction; this RFC formalizes the guarantees and boundaries — the point of greatest
risk of being "neither dynamic nor static" if poorly specified.

## Problem

Reconcile productivity (a dynamic on-ramp) with safety/tooling (static) and **sound null safety**, without
ambiguous implicit coercions, and define what holds at the dynamic↔static boundaries and across FFI.

## Goals

- Gradual typing: dynamic and static coexist with an **explicit, verified** boundary.
- **Local inference** without redundant annotations.
- **Sound null safety**: non-null by default; `T?` explicitly nullable; flow typing.
- **Immutability** (ADR-0014): distinguish binding / object / transitive.
- Justifiable generics; **explicit** coercions; conversions without silent loss (monetary precision,
  ADR-0011).

## Non-goals

- Full Hindley-Milner global inference (deferrable; inference is **local**).
- Type metaprogramming / dependent types.
- Reproducing Rust's type system (we are not an "interpreted Rust").

## Specification (Draft)

```
let n = 10            // inferred: Int (immutable — ADR-0014)
var s = "x"           // inferred: String (mutable)
let m: Int? = nil     // explicitly nullable; use requires a check
fn f(x: Int) -> Int { x * 2 }
dyn anything = get()  // explicit dynamic region (keyword to be defined)
```

- **Gradual boundary:** values crossing dynamic→static pass a **runtime check** (contract); violations
  produce a typed error (ADR-0006), not corruption.
- **Null safety:** access to `T?` requires unwrapping (flow typing / safe operator).
- **Transitive immutability:** specify when `let` freezes the graph vs only the binding.
- **Bytecode specialization:** known types allow specialized opcodes (contract with RFC-0002), with a
  *fallback* to the generic/dynamic path.

## Examples

Valid and invalid (with diagnostics) in the conformance corpus (ADR-0016). Invalid example:
```
let m: Int? = nil
let y = m + 1      // error: 'Int?' may be nil; unwrap it first
```

## Alternatives considered

- **Static-by-inference** (no dynamic): more guarantees, a higher initial barrier — **to be compared
  formally** (ADR-0005, condition 5) before finalization.
- **Pure dynamic:** rejected (weak tooling/refactoring).

## Dependencies

RFC-0001; enables RFC-0005 (objects/generics), RFC-0002 (specialization), RFC-0004 (immutability/
cross-worker), RFC-error-model.

## Architectural impact

Defines the semantic checker and the gradual boundary; the specialization contract affects the VM design
(RFC-0002).

## Security impact

Sound null safety + explicit coercions eliminate whole classes of bugs; the gradual boundary must **fail
safe** (an error, not UB). FFI is an untrusted boundary.

## Performance impact

Boundary checks have a cost; type specialization mitigates it. Measure the overhead of runtime checks.

## Compatibility

Versioned by edition (ADR-0017). Hardening gradual→static must be evolutionary.

## Testing strategy

Conformance (valid/invalid), property-based (null-safety soundness), gradual-boundary and FFI tests, golden
inference tests.

## Acceptance criteria

- Formal rules for inference, the gradual boundary, and null safety published.
- A documented comparison with static-typing-by-inference (ADR-0005, condition 5).
- The specialization contract with RFC-0002 defined.
- Explicit maintainer approval.

## Open questions

1. **Blame**/error semantics at the gradual boundary (gradual guarantee?).
2. **Variance** of generics (covariance/contravariance) and constraints.
3. **Structural vs nominal** typing (or hybrid).
4. The keyword/mechanism for explicit dynamic regions.
5. Transitive immutability: depth and opt-out.
6. Allowed vs prohibited numeric coercions (the exact rule, monetary precision).

## References

ADR-0005/0014/0002/0006/0007/0015; developer-familiarity research; Dart/Kotlin null-safety research.

## Alpha subset — ratified and adopted (2026-11-29; ADR-0024)

> **Authoritative and self-contained.** Normative Alpha contract for composite types, generics, equality and hashing.
> **Ratified/adopted ≠ implemented ≠ conformant.** The whole RFC remains Draft; only this subset is adopted.

**Records.** Nominal type identity. **Value semantics** with **shallow copy** on assignment/pass: reference-bearing
fields are **shared** (aliasing is explicit; independence requires an explicit copy) — there is **no implicit deep
copy**. Mutability comes from the **binding** (`let` = read-only, `var` = mutable) plus the transitive-immutability
opt-in; there is **no per-field mutability keyword**. Construction arity and field types are checked by the semantic
analyzer; field-access validity by the verifier; dynamic tag checks at runtime.

**Enums.** Payload-bearing variants; **exhaustive** `match` (a non-exhaustive match without `_` is a diagnostic);
value semantics.

**Generics (closed subset).** Capability bounds are the **closed set** `{ Equatable, Hashable, Comparable, Printable }`
— **no other bound** (e.g. `Numeric`) is introduced. A capability is available only under its bound; an unconstrained
type parameter supports **only identity-agnostic operations** — binding, assignment, passing as an argument, returning,
and storing it; it supports **no** operation that requires a capability (no `==`, ordering, hashing, printing, or field/
method access) until the corresponding bound is declared. Representation is **uniform** with capability dictionaries
(primitive generic values are **not** force-boxed on the heap); the concrete encoding is an internal implementation
choice provided the semantic and verifier guarantees hold. Generics are **invariant**. Instantiation depth is bounded
(verifier) with a controlled error.

**Type inference (contract, not an algorithm mandate).** Inference is **local** — expression- and statement-local,
**within a function body** — and does **not** cross function boundaries. This is a **behavioral contract with defined
boundaries, not a mandate to implement the full Hindley–Milner algorithm or unrestricted polymorphism**; an
implementation may choose any algorithm that satisfies the adopted semantic, safety, and performance contracts.
Specifically **excluded**: unrestricted let-polymorphism, higher-ranked types, higher-kinded types, unapproved
generalization rules, and any capability bound beyond the closed set. Every **public/exported function signature is
fully explicit** — parameter and return types are written, never inferred across a module boundary — so a module's
public API is determined without inferring from its body or its callers. Inside a body, generic type arguments may be
inferred (so `identity(10)` needs no turbofish); where inference is insufficient, explicit arguments use the turbofish
(RFC-0001 §Alpha subset). This is the "cross-module boundary": **inference stays within a function body; module-exported
signatures are explicit.**

**Direct generic function declarations, calls, and execution are A1** (RFC-0001 §Alpha subset); first-class function
values and closures are A2. Specialization is deferred and evidence-gated.

**Equality and hashing (three categories — composite hashing IS adopted).**
- **Equatable primitives:** every primitive is `Equatable` — `Int`, `Float`, `Bool`, `String`, and `Unit`. For
  `Unit`, `() == ()` is `true` and `() != ()` is `false` (the type has a single value); operand evaluation and side
  effects are preserved. `Equatable` is consistent across **direct**, **generic** (a parameter bounded `Equatable`),
  and **structural** (a `Unit` field or payload) equality. `Unit` is **not** `Hashable` and **not** `Comparable`
  (no ordering).
- **Initially hashable primitives:** `Int`, `Bool`, `String`. `Float` is **not** `Hashable` in Alpha (NaN/−0.0
  semantics); **`Char` is not introduced** as a type here.
- **Derived eligible composites:** a **record** is `Hashable` **iff every field type is `Hashable` and stable**
  (derived automatically, recursive); an **enum** is `Hashable` **iff every variant payload is `Hashable`** (the tag
  participates). Hashing is **consistent with structural equality** and **unaffected by copying**.
- **Ineligible:** mutable or reference-bearing categories that cannot preserve stable hashing — mutable collections
  (`List`/`Map`/`Set`), and any record/enum containing a reference-bearing or non-stable field. A mutable value is
  **never** permitted as a structural key as a "documented runtime hazard"; using a non-`Hashable` value where a key
  is required is a **compile-time diagnostic**.

**Printable derivation (structural; ratified 2026-11-30).** The `Printable` capability is derived
**structurally**: a composite is `Printable` **iff all its components are `Printable`** (record fields; every
variant payload of an enum; recursively). Printable primitives are `{ Int, Bool, String, Float, Unit }`. The
rendered form is **normative**, not an incidental implementation detail:
- **Record:** `TypeName { field1: <value1>, field2: <value2> }` — fields in **declaration order**, `, `
  separator, literal field names.
- **Enum:** `TypeName::Variant` (no payload) or `TypeName::Variant(<p1>, <p2>)` — payloads positional, in
  declaration order.
- A `String` **inside** a composite is rendered **quoted and escaped** (`"..."`, with quote/backslash/control
  escapes); a top-level `String` passed to `print` keeps the existing unquoted behavior. Nested values render
  recursively with this same formatting.
- **Resource limits** (depth and total-traversal-work, as for equality/hashing) apply → a **controlled error**
  on exceed, never silent truncation presented as complete.
- This is **not** JSON and **not** a persistent interchange format — a textual representation for
  debugging/CLI/logs. A type with a non-`Printable` component is **not** `Printable`; the declaration stays
  valid and the diagnostic fires only at a **use-site** that requires `Printable`. **`Comparable` is NOT
  auto-derived** for records/enums (no ratified structural-ordering rule); it remains available only as an
  explicit generic bound.

User-facing `List`/`Map`/`Set` **implementation** is owned by a later batch (A5); `Set` remains **ALPHA_REQUIRED**.
Null safety (`T?`, ADR-0005) is unchanged and is **not** part of the A1 composite-types/generics syntax.

**Identity axes.** Identity is layered on distinct axes: **type identity is nominal** (two structurally identical
records declared under different names are different types); a **generic instantiation**'s identity is the generic type
together with its type arguments (`Pair<Int>` and `Pair<String>` are distinct types, equal to themselves). **Value
equality is separate from type identity** (equal values of the same type compare equal structurally). **Module/package
and declaration identity** (resolver-independent compilation inputs, no universal runtime identity registry) are owned
by **RFC-0007**; this RFC owns **type** and **generic-instantiation** identity only.

**Structural operations over cyclic graphs.** Reference-bearing values can form cycles. Every structural operation that
traverses such a graph is **bounded** and **fails controllably** — never unbounded recursion, native-stack exhaustion,
or a silent wrong answer:
- **Structural equality (`==`)** encountering a cycle during comparison is a **controlled failure** (consistent with
  its `Bool` signature); the Alpha does **not** provide co-inductive equality. **IEEE float semantics are preserved**
  (`NaN != NaN`), and an identity fast-path must not change a value-level result.
- **Printing** of a cyclic graph renders an explicit cycle marker and terminates. **Shallow copy** does not traverse
  the graph (reference-bearing fields are shared, as above). **General deep copy** is deferred.
- **Traversal limits (both required).** Structural traversal is bounded by **(a) a depth limit and (b) a total
  traversal-work (node/step) limit** — a very wide graph can exhaust resources without being deep — and exceeding
  either yields a **controlled error**. These limits are distinct from host allocation failure. The memory basis
  (reference counting, deferred cycle collector, no universal leak-freedom) is owned by **RFC-0004**.
