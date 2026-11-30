# Pura-Lang language reference (Milestone 0)

> **Scope.** This reference consolidates the language surface defined by **Milestone 0 (M0)**,
> the minimal executable core. It is a reader-facing consolidation of already-approved material;
> the **normative source** is [`architecture/MILESTONE_0.md`](architecture/MILESTONE_0.md), with the
> relevant RFCs referenced inline. Where this document and the normative source differ, the
> normative source prevails.
>
> **Maturity.** M0 is **specification-first** (Phase 0, Zero Code). A construct listed here is part of
> the approved M0 contract; "specified" does not mean "implemented," "implemented" does not mean
> "conformant," and "conformant" does not mean "stable." Feature status is tracked in
> [`feature-matrix.md`](feature-matrix.md); gaps in [`known-limitations.md`](known-limitations.md).
>
> **Out of M0 scope** (diagnosed, not silently partial): objects, modules, concurrency, reactivity,
> SQLite, GUI, regex, serialization, package manager, public FFI, advanced optimizations, `Dynamic`,
> generics, and full flow typing. See [`language-directions.md`](language-directions.md) and the RFCs
> for the planned evolution.

## 1. Program structure

A program consists of top-level **function** and **constant** declarations only — there are no
executable statements at the top level. Execution begins at **exactly one** `fn main()` (no arguments,
returning `Unit` initially). A missing or duplicate `main`, or an incompatible signature, is a
diagnostic. Normal termination yields **exit code 0**; any compilation, validation, or execution
failure yields a non-zero exit code. (MILESTONE_0 §1; RFC-0001.)

## 2. Lexical structure

- **Identifiers (M0.1):** `( "_" | ASCII letter ) { "_" | ASCII letter | ASCII digit }`. This is an
  authorized subset of RFC-0001, which anticipates Unicode identifiers as a later evolution (recorded
  as a known limitation) — not a divergence.
- **Unicode** is allowed in **string literals and comments**.
- **Strings** are **valid, immutable UTF-8**; equality is by **exact content** (no Unicode
  normalization).
- Comments, escapes, and literals are as defined by the M0 grammar. Statement terminator `;` is
  **optional**, with **deterministic** termination rules (no ASI-style ambiguity).
- **Source spans** (explicit unit: bytes) are preserved for diagnostics. (MILESTONE_0 §2, §6.)

## 3. Types

| Type | Definition |
|------|------------|
| `Int` | signed 64-bit integer (`i64`) |
| `Float` | IEEE 754 binary64 |
| `Bool` | `true` / `false` |
| `String` | valid, immutable UTF-8 |
| `Unit` | semantic absence of a return value — **distinct from `nil`** (which does not exist in M0) |

Omitting a function's return annotation means it returns `Unit`. There is **no silent coercion**
between `String`, `Bool`, and numeric types; `Int`↔`Float` conversion is **explicit only**.
(MILESTONE_0 §2; RFC-0003.)

## 4. Variables, scopes, and constants

- `let` — immutable binding.
- `var` — mutable binding.
- `const` — **evaluated at compile time**, restricted to supported constant expressions; it does not
  execute arbitrary functions.

Scopes are **lexical**; shadowing/redeclaration follow defined rules. A binding must be **initialized
before use** (no access to an uninitialized value; `nil` does not represent "uninitialized").
(MILESTONE_0 §5.)

## 5. Operators

M0 defines a complete precedence/associativity table for arithmetic, comparison, and logical
operators. Evaluation order is **deterministic, left→right**. `&&` and `||` **short-circuit**.
(MILESTONE_0 §4; RFC-0001.)

### Numeric semantics

- **Overflow is checked by default**, producing a **controlled panic** (identical behavior in debug
  and release). This covers addition, subtraction, multiplication, **negation**, division, and
  remainder, as well as **constant folding**. `Int.MIN / -1` is treated as a controlled overflow.
- **Integer division** returns `Int` and truncates toward zero; **division by zero is a controlled
  panic**; the sign of the remainder is formalized.
- **Float division** follows IEEE 754 (÷0 → ±Inf/NaN); negative zero and NaN comparisons are
  formalized.
- **Constant folding equals runtime**: the same result and the same error category. (MILESTONE_0 §3.)

## 6. Control flow

`if` and `while` require a `Bool` condition — there is **no implicit truthiness** and no silent
coercion. (MILESTONE_0 §3, §4.)

## 7. Functions

Functions support parameters, **explicit return**, calls, **recursion**, and **references to a
function declared later** (forward references). A value-returning function **must** return on every
path. **Unreachable code** is diagnosed: merely unreachable code is a **non-blocking warning**
(`semantic:E0019`) and does not fail compilation, but unreachable code remains subject to the semantic
rules — type errors and invalid references within it are still errors. Warnings do not block later
phases (no warnings-as-errors in M0). (MILESTONE_0 §5.)

## 8. `print`

`print(...)` is **variadic** (zero or more arguments) and returns `Unit`. This is a native-only
capability; it does **not** introduce user-defined variadic functions. Printable M0 types: `Int`,
`Float`, `Bool`, `String`.

- Arguments are **separated by one space** and the line ends with a **newline** (`\n`); `print()` with
  no arguments emits a single empty line. Destination is **stdout**.
- Argument evaluation is **left→right**.
- **Formatting is deterministic and locale-independent:**
  - `Bool` → `true` / `false`
  - `String` → exact UTF-8 content (no quotes, no escapes)
  - `Int` → signed decimal
  - `Float` → shortest round-trippable decimal; special cases `NaN` → `NaN`, `+∞` → `inf`,
    `-∞` → `-inf`, negative zero `-0.0` → `-0` (distinct from `0`); no thousands separators; decimal
    point `.`

Reserved native names: in M0's global namespace, native-function names are **reserved** — an
`fn`/`const` with such a name is a diagnostic (`semantic:E0022`). A local binding may use the name, but
then calling it resolves to the local value and is a "not a function" error (`semantic:E0007`) — it
never silently falls back to the native. (MILESTONE_0 §9, §9.1.)

## 9. Errors

M0 errors are **structured** (category, code, message, location, minimal context). The runtime
distinguishes a **controlled Pura panic** (a controlled VM failure — not necessarily a Rust `panic!`)
from compilation diagnostics, bytecode-validation errors, and execution errors. A public `Result` type
is **not an M0 requirement** (arithmetic errors are controlled panics in M0) and is deferred to a later
milestone. Errors are never silently discarded. (MILESTONE_0 §10; RFC-0013.)

## 10. Execution model (summary)

Programs compile to a **register-based bytecode** that a validator checks before execution. The M0
contract **requires** that invalid bytecode never cause invalid memory access, an uncontrolled Rust
panic, or arbitrary execution (MILESTONE_0 §7 — a **normative obligation**); within the M0 scope this is
enforced by the validator and was assessed as met at homologation for the tested input classes. It is a
normative and tested guarantee, **not** a universal proof of defect absence (see
[ADR-0023](adr/0023-m0-bytecode-type-contract-clarification.md) and the
[security model](architecture/security-model.md)). The runtime is **not** a security sandbox. For the
engineering detail, see the
[internals documentation](internals/README.md); for the bytecode type-contract scope, see
[ADR-0023](adr/0023-m0-bytecode-type-contract-clarification.md). (MILESTONE_0 §7, §11; RFC-0002.)

## 11. Composite types — records, enums, pattern matching (Alpha A1.1–A1.2)

> **Scope.** This section documents the **Alpha** composite-type surface (batches A1.1 + A1.2), built on
> bytecode **v3**. Normative sources: RFC-0001 (§Alpha grammar), RFC-0003 (C-ALPHA-TYPE-1..5), RFC-0005
> (object model: records are values with structural equality), RFC-0004 (memory). Only the behavior
> described here is implemented; unimplemented directions are listed under **Limitations** below (not
> silently partial).

### 11.1 Records

A **record** is a nominal product type with named, typed, ordered fields:

```pura
record Point { x: Int, y: Int }
record Server { name: String, status: Status }   // a field may be another composite
```

- **Construction is named only** (D-6): `Point { x: 10, y: 20 }`. Every declared field must appear
  exactly once with a value of its type; unknown/missing/duplicate fields are diagnostics. Field
  initializers may be written in any order; they are **evaluated in source (left-to-right) order**, and
  only the storage slots are arranged into declaration order.
- **Field access:** `p.x`.
- **Field mutation:** `p.x = v` requires `p` to be rooted in a **`var`** binding (a `let`/`const`/parameter
  root is rejected). Mutation has **value (copy-on-write) semantics** — see 11.4.
- Records are **nominal**: two structurally identical declarations are different types.

### 11.2 Enums

An **enum** is a nominal tagged union; each variant may carry **positional, typed payloads** (D-2):

```pura
enum Status { Offline, Online(Int) }
enum Shape  { Dot, Rect(Int, Int) }
```

- **Construction:** `Status::Offline`, `Status::Online(65001)`, `Shape::Rect(3, 4)`. Payload arity and
  types are checked.
- Enums are nominal values (same semantics as records).

### 11.3 Pattern matching

`match` is an expression selecting the **first** matching arm (source order); the scrutinee is evaluated
**once**:

```pura
fn code(s: Status) -> Int {
    return match s {
        Offline      => 0,
        Online(c)    => c,       // binds the payload
    }
}
```

- **Pattern kinds:** wildcard `_`; a bare identifier (resolved by the precedence **variant → constant →
  binding** — a name matching a nullary variant of the scrutinee's enum is that variant, a name that is a
  `const` matches by value, otherwise it is a fresh binding that shadows); a constructor pattern
  `Variant(sub, …)` with **nested** sub-patterns; and literal patterns (`Int`, `Bool`, `String`, `Float`,
  including a leading `-` for numeric literals).
- **Exhaustiveness** is checked and **fail-closed** (payload-aware): a `match` that does not cover every
  possible value is a diagnostic. `Bool` is covered by `true` **and** `false` (or a wildcard); an enum by
  all its variants (recursively through payloads); any other type requires a wildcard/binding. For
  example, for `enum S { Offline, Online(Bool) }`, `Online(true) | Offline` is **not** exhaustive
  (`Online(false)` is uncovered) and is rejected.
- **Result type:** as an expression, all arm bodies must agree on one type; a block arm `=> { … }` has
  type `Unit`. A `match` used in statement position with block arms yields `Unit`.
- Arm bodies may be an expression or a `{ … }` block.

### 11.4 Value semantics, copy-on-write, equality, printing

- **Value semantics (copy-on-write):** records/enums are **values**. Binding or passing a composite shares
  the underlying storage until a mutation; a field write **copies on write** so other bindings are
  unaffected:

  ```pura
  var a = Point { x: 1, y: 2 }
  let snapshot = a
  a.x = 99          // a is now { x: 99, y: 2 }; snapshot stays { x: 1, y: 2 }
  ```

- **Structural equality:** `==` / `!=` compare composites **structurally** — same nominal type, same enum
  variant, and all fields/payloads equal (recursively). Allocation identity is **never** a shortcut, so
  two equal values in different allocations are equal. Operands of **different nominal types** are not
  comparable (diagnostic). Floating-point fields follow IEEE semantics, so a value containing `NaN` is
  **not** equal to itself. (Equality is resource-bounded: an extreme comparison fails with a controlled
  runtime error rather than exhausting host resources.)

  ```pura
  Point { x: 10, y: 20 } == Point { x: 10, y: 20 }   // true
  ```

- **Printing:** `print` renders a record as `Type { field: value, … }` and an enum as `Type::Variant` or
  `Type::Variant(p0, p1)`, recursively; nested strings are quoted.

### 11.5 Limitations (Alpha; see [`known-limitations.md`](known-limitations.md))

- **No generics / type parameters** on records or enums (D-1).
- **No recursive composite types** (direct or indirect) — a value-typed cycle is rejected (D-5); a finite
  representation needs an indirection/memory contract introduced later.
- Records use **named construction only** (no positional record literals) (D-6).
- `match` **deferred** in this batch (D-3): guard clauses, or-patterns, range patterns, `@`-bindings,
  named-field (record) destructuring, binding-mutability modifiers.
- Hashing of composites is not yet a surface feature (no map/set types in Alpha).

## References

- Normative: [`architecture/MILESTONE_0.md`](architecture/MILESTONE_0.md)
- Grammar: [`spec/grammar-m0.ebnf`](spec/grammar-m0.ebnf)
- RFCs: [`rfcs/README.md`](rfcs/README.md) · ADRs: [`adr/README.md`](adr/README.md)
- Status: [`feature-matrix.md`](feature-matrix.md) · [`known-limitations.md`](known-limitations.md) ·
  [`conformance.md`](conformance.md)
