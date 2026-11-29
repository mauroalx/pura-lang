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

## References

- Normative: [`architecture/MILESTONE_0.md`](architecture/MILESTONE_0.md)
- Grammar: [`spec/grammar-m0.ebnf`](spec/grammar-m0.ebnf)
- RFCs: [`rfcs/README.md`](rfcs/README.md) · ADRs: [`adr/README.md`](adr/README.md)
- Status: [`feature-matrix.md`](feature-matrix.md) · [`known-limitations.md`](known-limitations.md) ·
  [`conformance.md`](conformance.md)
