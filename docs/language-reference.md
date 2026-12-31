# Pura-Lang language reference (Milestone 0)

> **Scope.** This reference consolidates the implemented language surface: the **Milestone 0 (M0)** core
> and the Alpha subsets added since (see [MILESTONES.md](MILESTONES.md)). It is a reader-facing consolidation of already-approved material;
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
> for the planned evolution. Several of these have since been added by the Alpha (sections 11–16); modules are
> section 16.
>
> **Alpha additions.** Sections 11 (composite types) and 12 (minimal generics) document Alpha batches that are
> EXPERIMENTAL and not stable; section 12 (generics) is technically homologated. Section 16 (modules and imports) is
> EXPERIMENTAL.

## 1. Program structure

A program consists of top-level **function** and **constant** declarations only — there are no
executable statements at the top level. Execution begins at **exactly one** `fn main()` (no arguments,
returning `Unit` initially). A missing or duplicate `main`, or an incompatible signature, is a
diagnostic. Normal termination yields **exit code 0**; any compilation, validation, or execution
failure yields a non-zero exit code. (MILESTONE_0 §1; RFC-0001.)

Since Alpha A4 a program may span several source files (modules): `main` is then required only in the **entry**
module, each module starts with its import declarations, and top-level items may be marked `pub` (§16).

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
- **Numeric literals:** an `Int` literal must fit in `i64` (`lexical:L0004` otherwise; the magnitude of `i64::MIN` is
  accepted only after a unary minus). A `Float` literal denotes the nearest IEEE 754 binary64 value (ties to even). A
  literal that rounds to infinity is a lexical error (`lexical:L0008`), so `1e400` and `-1e400` are rejected; the
  largest finite value, `1.7976931348623157e308`, is accepted, and so is any literal that rounds down to it. A literal
  smaller than the smallest positive subnormal value keeps its nearest representable value: a subnormal, or `0.0`
  (`1e-400` is `0.0`; `-1e-400` is the negation of `0.0`, that is `-0.0`). The sign is never part of a literal: `-x`
  is the unary minus applied to `x`, in expressions and in patterns. This is a rule about literals only: arithmetic
  on `Float` values still follows IEEE 754 and can produce infinities (`1.7976931348623157e308 * 10.0` is `inf`, the
  same whether it is folded in a `const` or computed at run time).
- **Integer literals in other radixes:** `0x` (hexadecimal, digits `0-9`, `a-f`, `A-F`), `0o` (octal) and `0b`
  (binary), lowercase prefixes only (`0X1F` is `0` followed by the identifier `X1F`). Their value is the magnitude their
  digits denote, under the same rule as decimal literals: it must fit in `Int` (`lexical:L0004`), `0x8000_0000_0000_0000`
  only after a unary minus; it is never reinterpreted as a negative two's-complement bit pattern (so
  `0xffff_ffff_ffff_ffff` is out of range, and `-1` is written `-1`). A prefix without digits, or a character that is not a
  digit of the radix (`0x1G`, `0b102`), is `lexical:L0009`. There are no radix floats: a `.` ends the literal.
- **Digit separators:** `_` may stand between two digits of any numeric literal, in the integer part, the fraction and
  the exponent (`1_000_000`, `0xDEAD_BEEF`, `6.022_140_76e23`); it does not change the value. A separator that does not
  stand between two digits (`1_`, `1__0`, `1_.5`, `0x_1`, `1e_5`) is `lexical:L0009`. A leading `_` makes an identifier.
- **Escapes** in ordinary and multi-line strings: `\n`, `\t`, `\r`, `\\`, `\"`, `\0`, and `\u{H...}` with 1 to 6
  hexadecimal digits naming a Unicode scalar value (`\u{41}` is `A`, `\u{1F600}` is 😀). A value above `10FFFF` or in the
  surrogate range `D800`-`DFFF`, no digits, more than six digits or a missing brace is `lexical:L0003`, like any other
  invalid escape.
- **Raw strings:** `r"..."`, or `r#"..."#` with any number N of `#` on both sides, hold their text exactly as written:
  no escapes, and line breaks are part of the value (`r"C:\dir"` is the 6 characters `C:\dir`). The literal ends at the
  first `"` followed by N `#`, so `r#"say "hi""#` contains `say "hi"`.
- **Multi-line strings:** `"""` ... `"""` may contain line breaks and the escapes of ordinary strings; a line break right
  after the opening `"""` is not part of the value, and nothing else is removed (no indentation stripping). The first `"""`
  ends the literal (write `\"` for a quote just before it). An ordinary `"..."` string still may not contain an unescaped
  line break (`lexical:L0002`).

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

Precedence, from the tightest to the loosest binding (every binary operator is left-associative):

| Level | Operators | Operands |
|-------|-----------|----------|
| prefix | `-` `!` `~` | `-`: `Int` or `Float`; `!`: `Bool`; `~`: `Int` |
| 1 | `*` `/` `%` | numeric |
| 2 | `+` `-` | numeric |
| 3 | `<<` `>>` `>>>` | `Int` |
| 4 | `&` | `Int` |
| 5 | `^` | `Int` |
| 6 | `\|` | `Int` |
| 7 | `<` `<=` `>` `>=` | comparable |
| 8 | `==` `!=` | equatable |
| 9 | `&&` | `Bool` |
| 10 | `\|\|` | `Bool` |

The bitwise operators bind tighter than the comparisons, so `x & 1 == 0` means `(x & 1) == 0`, and the shifts bind
looser than `+` and `-`, so `1 + 2 << 3` is `24`.

### Bitwise operators and shifts (EXPERIMENTAL)

Defined on `Int` only, on its 64-bit two's-complement representation; any other operand type is `semantic:E0016`.
There is no non-short-circuit `Bool` form: `&&` and `||` remain the logical operators.

- `a & b`, `a | b`, `a ^ b`: bitwise and, or, exclusive or. They never fail.
- `~a`: bitwise complement (`~a` is `a ^ -1`, so `~0` is `-1`).
- `a << n`: shift left; the bits shifted out are discarded (a shift is a bit operation, not a multiplication: it never
  overflows, and `1 << 63` is `-9223372036854775808`).
- `a >> n`: arithmetic shift right; the sign bit is replicated (`-16 >> 2` is `-4`).
- `a >>> n`: logical shift right; zeros are shifted in and the result is the bit pattern read as an `Int`
  (`-1 >>> 60` is `15`).
- The shift count `n` must be in `0..=63`. Any other count (`64`, `-1`, …) is a **controlled panic** ("shift count out of
  range") at run time, and `semantic:E0065` when the shift is evaluated in a `const`. The count is never reduced to its
  low six bits.
- `<<`, `>>` and `>>>` are written without spaces between their characters: `a > > b` is two comparisons (a syntax
  error), not a shift. Type arguments are unaffected: `List<List<Int>>` and `f::<List<Int>>(x)` close with separate `>`.
- There are no compound assignments (`<<=`, `&=`, …).

### Numeric semantics

- **Overflow is checked by default**, producing a **controlled panic** (identical behavior in debug
  and release). This covers addition, subtraction, multiplication, **negation**, division, and
  remainder, as well as **constant folding**. `Int.MIN / -1` is treated as a controlled overflow.
- **Integer division** returns `Int` and truncates toward zero; **division by zero is a controlled
  panic**; the sign of the remainder is formalized.
- **Float division** follows IEEE 754 (÷0 → ±Inf/NaN); negative zero and NaN comparisons are
  formalized.
- **Constant folding equals runtime**: the same result and the same error category. (MILESTONE_0 §3.) This includes the
  bitwise operators and shifts: an invalid shift count is `semantic:E0065` in a `const` and a controlled panic at run
  time.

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
    point `.`; positional notation, never an exponent, and no `.0` for integral values (`2.0` prints `2`, `1e300` prints
    `1` followed by 300 zeros)

Reserved native names: in M0's global namespace, native-function names are **reserved** — an
`fn`/`const` with such a name is a diagnostic (`semantic:E0022`). A local binding may use the name, but
then calling it resolves to the local value and is a "not a function" error (`semantic:E0007`) — it
never silently falls back to the native. (MILESTONE_0 §9, §9.1.)

## 9. Errors

Diagnostics are **structured** (category, code, message, location, minimal context). The runtime
distinguishes a **controlled Pura panic** (a controlled VM failure — not necessarily a Rust `panic!`)
from compilation diagnostics, bytecode-validation errors, and execution errors. Arithmetic errors (overflow,
division by zero, a shift count outside `0..=63`) are controlled panics. Recoverable failures are ordinary values: a function that can fail
returns the prelude `Result<T, E>` (or `Option<T>` for an absent value) and the caller handles it with `match` or
propagates it with `?` (§14); the prelude `Error` type describes a failure (§15.1). A `Result` or `Option` left
unused in an expression statement is reported (warning `E0036`). A controlled panic runs the registered cleanups
before the run ends (§15.5). Errors are never silently discarded. (MILESTONE_0 §10; RFC-0013.)

A compilation reports at most 100 diagnostics. Warnings never stop a program from compiling and running: at most 50
are shown, and any others are counted (`note: N more warnings not shown`). If the errors do not fit, the last one
shown is `semantic:E0098` (the diagnostic budget is exhausted and the compilation is incomplete) and nothing runs.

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

A program runs until it finishes, fails or is stopped: by default there is no limit on the number of instructions it
executes. A finite step budget can be requested (`pura run --max-steps N`); exhausting it stops the program with the
runtime code `R0001`. Memory and per-operation work stay bounded by the VM's limits in both cases. See
[cli-reference.md](cli-reference.md#execution-policy).

## 11. Composite types — records, enums, pattern matching (Alpha A1.1–A1.2)

> **Scope.** This section documents the **Alpha** composite-type surface (batches A1.1 + A1.2), introduced
> with bytecode v3 and carried by the current bytecode **v4**. Normative sources: RFC-0001 (§Alpha grammar), RFC-0003 (C-ALPHA-TYPE-1..5), RFC-0005
> (object model: records are values with structural equality), RFC-0004 (memory). Only the behavior
> described here is implemented; unimplemented directions are listed under **Limitations** below (not
> silently partial).

### 11.1 Records

A **record** is a nominal product type with named, typed, ordered fields:

```pura
record Point { x: Int, y: Int }
record Server { name: String, status: Status }   // a field may be another composite
```

- **Construction is named only**: `Point { x: 10, y: 20 }`. Every declared field must appear
  exactly once with a value of its type; unknown/missing/duplicate fields are diagnostics. Field
  initializers may be written in any order; they are **evaluated in source (left-to-right) order**, and
  only the storage slots are arranged into declaration order.
- **Field access:** `p.x`.
- **Field mutation:** `p.x = v` requires `p` to be rooted in a **`var`** binding (a `let`/`const`/parameter
  root is rejected). Mutation has **value (copy-on-write) semantics** — see 11.4.
- Records are **nominal**: two structurally identical declarations are different types.

### 11.2 Enums

An **enum** is a nominal tagged union; each variant may carry **positional, typed payloads**:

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
  `Variant(sub, …)` with **nested** sub-patterns; a **type-qualified** variant pattern `Type::Variant` or
  `Type::Variant(sub, …)` (also `m.Type::Variant` for an imported enum), which is always a variant pattern, never a
  constant or a binding, and whose `Type` must be the scrutinee's own enum (an unknown or non-enum `Type` is
  `semantic:E0027`; another enum — even one with the same name or variants, from another module — is
  `semantic:E0030`); and literal patterns (`Int`, `Bool`, `String`, `Float`, including a leading `-` for numeric
  literals, so the full `Int` range is expressible). A `Float` pattern matches under IEEE-754 equality, the
  language's `==`: `0.0` and `-0.0` match each other, and NaN matches no literal pattern (only a wildcard or
  binding). A variant payload pattern may end with a trailing comma. A unit variant may be written with empty
  parentheses, `A()` or `E::A()`, in a pattern or a constructor expression; that is equivalent to `A` or `E::A`
  (unit variants are still declared without parentheses). A `match` has at least one arm. In this Alpha a type
  name takes at most one qualifier, an import alias (`alias.Type`); that is a current limit, not a permanent
  restriction. Qualified and unqualified patterns may be mixed in one `match` and compile to the same code.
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
  `Type::Variant(p0, p1)`, recursively; nested strings are quoted. A record with private fields (§11.7) shows only
  its public fields, followed by `..`: `Date { label: "x", .. }`, or `Counter { .. }` when every field is private.
  A private field's value is never printed nor visited, in any module (the declaring one included). A record
  without private fields prints every field.

### 11.5 Limitations (Alpha; see [`known-limitations.md`](known-limitations.md))

- Composite declarations in this section are monomorphic; type parameters are documented in §12.
- **No recursive composite types** (direct or indirect) — a value-typed cycle is rejected; a finite
  representation needs an indirection/memory contract introduced later.
- Records use **named construction only** (no positional record literals).
- `match` **deferred** in this batch: guard clauses, or-patterns, range patterns, `@`-bindings,
  named-field (record) destructuring, binding-mutability modifiers.
- Hashing of composites is not yet a surface feature (no map/set types in Alpha).
- **Sizes:** an enum has at most 65,535 variants, a variant at most 65,535 payloads and a record at most 65,535
  fields (the same limit applies to the parameters of a function or closure); a larger declaration is rejected with
  `semantic:E0053`, because the bytecode stores these counts in 16 bits. A `match` whose exhaustiveness check would
  exceed its work budget (2^22 units) or its depth limit (512 nested pattern columns) is rejected with
  `semantic:E0054`, never assumed exhaustive.

### 11.6 Members: methods and associated functions (EXPERIMENTAL)

A record or enum may declare **member functions** in its body, after its fields or variants:

```pura
pub record Point {
    x: Int,
    y: Int,

    pub fn new(x: Int, y: Int) -> Point {      // associated function: Point::new(1, 2)
        return Point { x: x, y: y }
    }

    pub fn moved(self, dx: Int, dy: Int) -> Point {   // method: p.moved(1, 0)
        return Point { x: self.x + dx, y: self.y + dy }
    }
}

record Box<T> {
    value: T,

    fn get(self) -> T { return self.value }                       // T comes from the receiver's type
    fn pair<U>(self, other: U) -> Pair<T, U> { return Pair { a: self.value, b: other } }
}
```

Grammar (in addition to §11.1–§11.2):

```ebnf
record_decl = "record" IDENT [ generic_params ] "{" [ fields ] { member } "}" ;
enum_decl   = "enum" IDENT [ generic_params ] "{" [ variants ] { member } "}" ;
member      = [ "pub" ] "fn" IDENT [ generic_params ] "(" [ member_params ] ")" [ "->" type ] block ;
member_params = "self" [ "," [ params ] ] | params ;
method_call = postfix "." IDENT [ "::" type_args ] call_suffix ;
assoc_call  = IDENT [ "::" type_args ] "::" IDENT [ "::" type_args ] call_suffix ;
```

- A member whose first parameter is `self` (written without a type) is a **method**; any other member is an
  **associated function**. `self` has the type that declares the member, applied to its own type parameters
  (`Box<T>`), and is an immutable parameter. `self` is special only in that position: elsewhere it is an ordinary name.
- Members can only be declared in the body of their type, so they always belong to the module that declares the type.
  There are no extension members.
- **Calls are resolved statically.** `recv.name(args)` is a field call when the receiver's type has a field `name`;
  otherwise it calls the method `name` of the receiver's type. `Type::name(args)` names a variant of an enum first,
  otherwise an associated function. A call is a direct call of the member: nothing is dispatched at run time.
- **Evaluation order:** the receiver is evaluated exactly once, before the arguments, which are evaluated left to right
  (also for the built-in members of §17.3).
- **Receivers are values.** A method works on a copy of a record or enum receiver; it cannot change the caller's
  binding (assigning to a field of `self` is `semantic:E0012`). Return a new value instead.
- **Generic members.** The type parameters of a generic type are in scope in its members and, in a method call, come
  from the receiver's type. A member may declare its own type parameters; they are inferred from the arguments as for
  generic functions (§12.2), or written explicitly after the member name: `b.empty::<String>()`,
  `Maker::none::<Int>()`. On a path, `Box::<Int>::new(1)` gives the type's own type arguments, and
  `Box::<Int>::wrap::<Bool>(1, true)` gives both; when a generic type's member takes explicit type arguments, the
  type's own are written too (`Box::wrap::<Bool>(…)` is `semantic:E0031`). Explicit type arguments are only for a
  generic member and require the call (`b.empty::<Int>` alone is `syntax:S0003`); on a non-generic member, a
  collection member, a field of function type or an enum variant they are `semantic:E0031`, as is a wrong number of
  them. A type argument list closes with separate `>` tokens, so `b.empty::<List<Int>>()` needs no space.
- **Visibility.** A member is private to its module unless declared `pub fn`. Using a private member from another
  module is `semantic:E0043`. A public member of a public type cannot expose a non-public type in its signature
  (`semantic:E0045`).
- **Names.** Members are not bound in any scope: a member is reachable only through a value or its type, a top-level
  function with the same name is unrelated, and local bindings never affect member lookup. A member named like a field
  or variant of its type, two members with the same name, or a member type parameter that repeats one of the type's
  are `semantic:E0021`. A member named without a call (`p.moved`, `Point::new`) is `semantic:E0062`: members are not
  values. Calling a method through the type path (`Point::moved(p, 1, 0)`), an associated function on a value, or a
  member the receiver's type does not have is `semantic:E0061`: a call `recv.name(…)` on a record or enum that has
  neither a field nor a member `name` is `semantic:E0061` ("no field or method"), whether or not the type declares any
  members. The same name without a call (`p.name`) is `semantic:E0025` ("has no field"), as is a call on a receiver
  that is not a record, an enum or a collection (`n.name()` on an `Int`). On the type path, a name that is neither a
  member nor a variant (`Point::nope()`) is `semantic:E0027`, also whether or not the type declares members.
- **Syntax errors** (`syntax:S0022`): a type written on `self`, `pub` before anything but `fn` in a type body, a field
  or variant after a member, `priv` before a member function.

### 11.7 Private fields (EXPERIMENTAL)

A record field is public unless it is declared with the marker `priv`, which makes it **private to the module that
declares the record**:

```pura
pub record Date {
    priv days: Int,          // private to this module
    label: String,           // public

    pub fn new(days: Int, label: String) -> Date { return Date { days: days, label: label } }
    pub fn day_count(self) -> Int { return self.days }   // a member cannot share a field's name
}
```

```ebnf
field = [ "priv" ] IDENT ":" type ;
```

- `priv` is a contextual marker, not a reserved word: it marks a field only when a field name follows it, so
  `priv: Int` is a field named `priv` and `let priv = 1` is an ordinary binding.
- **Access.** Only the declaring module may read a private field, write it (`d.days = 1`), or call it when it has a
  function type (`h.run(1)`). In that module every function may, members and top-level functions alike. From another
  module each of these is `semantic:E0043`; public fields of the same record stay usable.
- **Construction.** A record literal of a type that has a private field may be written only in the declaring module;
  elsewhere it is `semantic:E0043`, whichever fields it names. Other modules obtain such values from functions of the
  declaring module, typically an associated function (`Date::new(…)`). A record without private fields is
  constructed anywhere, as before.
- **Patterns.** There are no record patterns; a binding pattern names the whole value, and a field access on it is
  checked as above.
- **Generics.** Privacy belongs to the declaration: a private field of `record Cell<T>` is private under every type
  argument, including inside a generic function of another module.
- **Signatures.** A private field may have a type that is not public; a public field of a public record still cannot
  (`semantic:E0045`).
- **Not a sandbox.** Privacy is a compile-time rule about which modules may *name* a field. It does not hide the
  value: structural equality (§11.4) compares private fields too, and the bytecode and the running program contain
  them. `print` shows a record's public fields followed by `..` (§11.4), so program output neither exposes nor fixes
  a type's private representation; this is a rule about output, not a confidentiality guarantee. Enum payloads have
  no privacy.

## 12. Generics — minimal subset (Alpha A1.3)

> **Scope.** Minimal generics, compiled to bytecode **v4** with shared generic bodies (no monomorphization, no
> erasure, no implicit coercions). Technically homologated (EXPERIMENTAL,
> not stable). Normative sources: RFC-0003 and RFC-0002 (§Alpha subset). Only what is listed here is
> implemented; everything else is rejected with a diagnostic.

### 12.1 Declarations and bounds

Records, enums and functions may declare type parameters, each with an optional bound made of one or more
**capabilities** joined by `+`:

```pura
record Box<T> { v: T }
record Pair<A, B> { first: A, second: B }
enum Opt<T> { None, Some(T) }
fn max<T: Comparable>(a: T, b: T) -> T {
    if a > b { return a }
    return b
}
fn show<T: Printable + Equatable>(x: T) { print(x) }
```

The capabilities are `Equatable` (`==`, `!=`), `Comparable` (`<`, `<=`, `>`, `>=`), `Printable` (`print`) and
`Hashable` (accepted as a bound; there is no hashing surface yet). Inside a generic body, an operation on a
type parameter is allowed only if its bound provides the capability; otherwise it is a compile-time error.
Higher-kinded parameters (`T<U>`) are not supported (`syntax:S0006`).

**What each type provides:** `Int` and `String` — all four; `Bool` — Equatable, Hashable, Printable; `Float` —
Equatable, Comparable, Printable; `Unit` — Equatable. A record, enum or generic instance provides Equatable,
Hashable and Printable when every field/payload provides it, and is never Comparable. A type parameter provides
exactly its declared bound.

### 12.2 Using generic types and functions

- **Type applications** name concrete instances: `Box<Int>`, `Pair<Int, Opt<Bool>>`.
- **Type arguments** are inferred from the construction (`Box { v: 1 }`, `Opt::Some(3)`) or, for a generic
  function, from the arguments (`max(1, 2)` with `fn max<T: Comparable>(a: T, b: T)`), or written explicitly with
  the turbofish: `max::<Int>(1, 2)`, `Box::<Int> { v: 1 }`, `Opt::<Int>::None`.
- **Local structural inference.** Each argument's type is matched against the declared type of its position (a
  parameter, field or payload type), descending into generic applications and function types with the same
  constructor and arity: `p: Pair<A, B>` against `Pair<Int, Bool>` gives `A = Int` and `B = Bool`; `xs: List<T>`
  against `List<String>` gives `T = String`; `f: fn(T) -> U` against `fn(String) -> Int` gives both. Positions are
  matched left to right; the first binding of a parameter wins and a different later one is `semantic:E0031`
  (“conflicting types for type parameter”). A mismatch of constructor or arity binds nothing; the argument is then
  checked against the declared type with the parameters substituted (`semantic:E0009`). The inference is **local**:
  it uses only the arguments of the call or construction, never how the result is used later, so a type parameter
  that appears only in the result (`fn none<T>() -> List<T>`) needs the turbofish (`semantic:E0031`). A nullary
  variant (or any constructor whose payloads do not fix every type argument) takes the missing arguments from its
  expected type (§14.2) or needs the turbofish when nothing else determines them. Inferred type arguments are
  checked against their bounds like explicit ones.
- **Inference work is bounded.** Every inference is charged its declaration's structural size before it runs,
  against a per-program inference work budget (2^20 units); a program that exhausts the budget is rejected with
  `semantic:E0031`, never accepted with a partial inference.
- Every type argument must satisfy the parameter's bound (`semantic:E0031` otherwise); the number of type
  arguments must match. The check applies wherever a type is written: in a generic function's parameter and return
  types (including inside function types such as `fn(Set<K>) -> Int`), it is made at the declaration, whether or not
  the function is ever called, with the type parameters standing for their declared bounds. So
  `fn size<K>(s: Set<K>) -> Int` is rejected (a set element must be `Hashable`, and `K` has no bound), while
  `fn size<K: Hashable>(s: Set<K>) -> Int` is accepted; likewise `Keyed<U>` with `record Keyed<T: Hashable>` needs
  `U: Hashable`.
- Equal applications are one type (`Pair<Int, String>` built twice); `Pair<Int, String>` and
  `Pair<String, Int>` are distinct.
- Generic values keep the value semantics of §11.4: copy-on-write field mutation, structural equality, and
  printing.
- `match` works on concrete generic enum instances (`Opt<Int>`) and, inside a generic function, on open
  applications such as `Opt<T>` or `Result<A, B>`: payload bindings take the symbolic payload types (`v: T`) and
  exhaustiveness is checked the same way.

### 12.3 Limits and staged checks

- At most 16 type parameters per declaration; application nesting depth at most 32; at most 4,096 distinct
  concrete instances of generic definitions per program (non-generic records and enums do not count); at most
  65,536 type-expression nodes in the compiled program, counted after expansion (a type that reuses another,
  such as nested `Pair<T, T>`, can grow quickly). Exceeding a limit is `semantic:E0031`.
- A record or enum definition, generic or not, that refers to itself — directly, through other definitions, or
  through a type argument (`record List<T> { head: T, tail: List<T> }`, `record Node { b: Box<Node> }`) — is
  rejected (`semantic:E0024`), whether or not it is ever instantiated. Recursive generic **functions** are
  unaffected (see the growth check below).
- Generic recursion that would create ever-deeper instantiations (e.g. `f<T>` calling `f::<Box<T>>`) is
  rejected when the bytecode is verified; this check is conservative and may reject some programs that would
  terminate.
- A generic entry point (`fn main<T>()`) is refused at run time.
- At run time each generic call carries its own type environment; type resolution only looks up instances the
  verifier established, and all of it is bounded by the runtime resource limits.

### 12.4 Limitations

No classes, no default type arguments, no variance annotations, no hashing surface, no higher-kinded types, and no
inference from how a result is used (§12.2). Generic members are described in §11.6. The collection types `List`, `Map`, `Set` and `Weak` are described in §17; `using`
and `defer` are described in §15; function values, closures and indirect calls are described in §13, optional and fallible values and
the `?` operator in §14. A runnable example is
[`examples/generics.pr`](../examples/generics.pr). See [`known-limitations.md`](known-limitations.md)
(KL-A1-06).

## 13. Function types, function values, closures and indirect calls (Alpha A2, in progress — EXPERIMENTAL)

This section describes functions as values: function types, the values of top-level functions (generic ones
included), closure literals and their captures — in generic functions too — and calls through a function value.

### 13.1 Function types

`fn(P₁, …, Pₙ) -> R` is a type. It is **structural**: two function types are the same type exactly when their
parameter types and their return types are the same, in order. There is no subtyping or variance: a function type
matches only an identical one. The return type is mandatory (`fn() -> Unit`), and the arrow associates to the right:
`fn(Int) -> fn(Int) -> Int` is a function returning a function. A function type may appear anywhere a type may —
parameters, results, bindings, record fields, enum payloads and type arguments (`Box<fn(Int) -> Int>`).

Inside a generic declaration a function type may mention its type parameters: `fn apply<T>(f: fn(T) -> T, x: T) ->
T`, `record Handler<T> { run: fn(T) -> T }`, `enum Step<T> { Next(fn(T) -> T), Done(T) }`. Each use substitutes the
type arguments, so `Handler<Int>` has a field of type `fn(Int) -> Int`.

A function type has at most **255** parameters (`E0033` above that). A record cannot contain itself through a
function type (`record R { f: fn(R) -> Int }` is `E0024`, like any other recursive composite).

### 13.2 Function values

A top-level function's name in value position is its **function value**:

```
fn inc(x: Int) -> Int { return x + 1 }
fn apply(f: fn(Int) -> Int, x: Int) -> Int { return f(x) }
fn main() {
    let f = inc
    print(apply(f, 41))      // 42
}
```

A generic function becomes a value with its type arguments: `ident::<Int>` has type `fn(Int) -> Int`. Inside a
generic function the arguments may mention its own type parameters (`ident::<T>`, `ident::<Box<T>>`).

Without type arguments, a generic function name in value position takes them from the **expected type** of the
place it appears in, when that is a function type: the type of an annotated `let`/`var`, the parameter of a call to a
function value or to a non-generic function, the return type of the enclosing function or closure, a field of a
non-generic record, a payload of a non-generic enum's variant, or the variable or field being assigned. The
function's signature is matched exactly against the expected type, and every type parameter must be fixed by that
match:

```
fn ident<T>(x: T) -> T { return x }
fn apply(f: fn(Int) -> Int, x: Int) -> Int { return f(x) }
fn main() {
    let a: fn(Int) -> Int = ident     // ident::<Int>
    print(apply(ident, 5))           // 5
}
```

It is `E0031` when there is no expected function type (`let g = ident`), when the signature does not match it,
when it would give one type parameter two different types, or when a type parameter is not fixed by it — in
particular one that does not occur in the signature; there is no default. Inferred type arguments must satisfy the
declared bounds, like explicit ones. A generic record's fields and a generic enum's payloads take their type
arguments from the values, so a generic function used there needs explicit type arguments. A native function such
as `print` is not a value (`E0006`). A function value is not a constant expression (`const C = inc` is `E0020`).

### 13.3 Calls and name resolution

The callee of a call is any postfix expression: a name, the result of a call, a field, or a parenthesized
expression — `pick(true)(10)`, `handler.run(9)`, `(inc)(1)`. Calls chain to the left (`f(a)(b)` calls the result
of `f(a)`), and a postfix chain binds tighter than unary operators (`-f(x)` is `-(f(x))`). Each call, index or `?`
suffix of a postfix chain counts one level of syntactic depth (limit 256), so one expression can hold a chain of about
250 calls; chains of field accesses, binary operators and `else if` are not limited by syntactic depth. The callee is
evaluated first, then the arguments from left to right. Calling a value whose type is not a function type is
`E0007`; the argument count and types must match the function type (`E0008`, `E0009`).

A bare name in call position is resolved **lexically** first: the innermost local or parameter wins. A local or
parameter of a function type is called through its value, and it shadows a top-level function of the same name;
a local or parameter of any other type is **not callable** (`E0007`) even when a top-level function has the same
name. Without such a binding, a call resolves to a top-level function, then a top-level constant (never callable:
`E0007`), then a native. In value position, a top-level constant comes before a top-level function. The only
top-level names that can coincide are a constant and a generic function; then `id(1)` calls the function and `id`
is the constant. A name with explicit type arguments, `id::<Int>`, called or not, resolves like a call: a local or
parameter named `id` takes no type arguments (`E0031`); otherwise the function comes before the constant.

A `(` on the line after a bare function name — with or without type arguments — still calls it (`f` + newline +
`(41)` is the call `f(41)`, as before). After any other postfix expression, a `(` on the next line starts a new
statement: a call suffix on a call result, a field or a parenthesized expression must begin on the same line. A
`.field` suffix may continue on the next line.

### 13.4 Equality and printing

Function types are `Equatable` and `Printable`, never `Hashable` or `Comparable`. Two function values are
equal when they are the **same value**: the same function with the same type arguments. A copy is the same
value. Different functions are unequal even when their types match. Instantiations of a generic function with
different type arguments are unequal even when their types are the same (`answer::<Int>` and `answer::<Bool>`
of `fn answer<T>() -> Int` both have type `fn() -> Int`; they compare unequal). Values of different function
types cannot be compared (`E0016`). Equality never inspects anything but the function and its type arguments.

A function value prints as its static type, inside angle brackets: `print(inc)` writes `<fn(Int) -> Int>`. No
name or address is shown. Records and enums holding function values print and compare structurally, with the
function leaves treated as above.

### 13.5 Closures

A **closure literal** is `fn(params) -> R { body }` in expression position; without `-> R` it returns `Unit`, and
every parameter type is written. Its type is `fn(param types) -> R`, and it is called like any function value:

```
fn make_adder(n: Int) -> fn(Int) -> Int {
    return fn(x: Int) -> Int { return x + n }
}
fn main() {
    let add5 = make_adder(5)
    print(add5(10))          // 15
}
```

A name used in the body that is a local or parameter of an enclosing function or closure is **captured**. A `let`
binding or a parameter is captured by value: the closure keeps a copy taken when it is created, and it cannot be
assigned in the body (`E0012`). A `var` binding is captured by reference: the enclosing function and every closure
that captures it share one variable, so an assignment anywhere is seen everywhere:

```
fn make_counter() -> fn() -> Int {
    var n = 0
    return fn() -> Int {
        n = n + 1
        return n
    }
}
```

A `var` declared inside a loop body is a new variable on each iteration, so closures created in different iterations
do not share it. A closure may capture a `var` only if its type is **function-free**: no function type in it,
directly, through the fields or payloads of a record or enum (at any depth), or through a type argument —
`var f: fn() -> Int` or a record holding a function cannot be captured (`E0032`). Values are still values: a copy of a
captured record is unaffected by later assignments through the variable. A closure nested in another captures through it, so a name may come from any enclosing level.
Top-level functions and constants, and local constants, are not captured; they are used directly. `return` in
the body returns from the closure. Each evaluation of a literal creates a **new closure**: two evaluations are
unequal under `==` even when nothing is captured, a copy of a closure equals it, and a closure never equals a
top-level function value. A closure prints like any function value (`<fn(Int) -> Int>`).

A literal may name itself, `fn name(params) -> R { body }`: inside the body only, `name` is an immutable binding
whose value is the closure being called, so the closure can call itself (`let fact = fn f(n: Int) -> Int { … f(n -
1) … }`). Outside the body the name is not bound (`E0006`).

A literal directly followed by `(` on its line is a syntax error (`S0012`): parenthesize it to call it,
`(fn(x: Int) -> Int { return x * 2 })(21)`. A statement cannot start with `fn` (`S0013`); a local function is a
binding of a literal, `let helper = fn(…) { … }`. A literal is not a constant expression (`E0020`).

A closure may appear inside a generic function. It is generic like the function: it may use the function's type
parameters in its parameter and return types and capture values of those types, and each closure created by an
instantiation works with that instantiation's types:

```
fn twice<T>(f: fn(T) -> T) -> fn(T) -> T {
    return fn(x: T) -> T { return f(f(x)) }
}
```

A `var` whose type mentions a type parameter (`T`, `Box<T>`, `fn(T) -> T`) cannot be captured (`E0032`): the parameter
may stand for a function type, so the type is not known to be function-free. A captured `var` of a closed
function-free type (`var n = 0`) is shared as anywhere else.

Limits: a closure captures at most 256 bindings, and at most 64 literals may enclose one another (`E0033`).

### 13.6 Compatibility note

Before this change, a call `f(…)` reached the top-level function `f` even when a local or parameter named `f`
was in scope. It now resolves to the binding: a non-function binding is `E0007`; a binding of a function type is
called. This is the only behavior change for previously accepted programs.

### 13.7 Limitations

`|x|` is not closure syntax (a syntax error, `syntax:S0004`; `|` is the bitwise or). Type arguments of a generic function value are inferred only from an
expected type as listed in §13.2, never from later uses of the value. Very long
expressions and assignment paths are bounded by the register, instruction and verifier budgets. See
[`known-limitations.md`](known-limitations.md) (KL-A2-01 to KL-A2-07).

## 14. Optional and fallible values (Alpha A3, in progress — EXPERIMENTAL)

### 14.1 The prelude types

Every program can use two generic enums without declaring them:

```
enum Option<T> { None, Some(T) }
enum Result<T, E> { Ok(T), Err(E) }
```

They are ordinary generic enums (equality, printing and `match` as in §11–§12; the usual generic limits apply).
`Option` represents an absent value, `Result` an operation that can fail; they do not convert into each other
implicitly. The prelude is the outermost scope: a top-level declaration (record, enum, function or `const`) named
`Option`, `Result`, `Some`, `None`, `Ok` or `Err` shadows the prelude item in that program and is reported with a
warning (`semantic:E0041`); a user type named `Result` also hides `Ok` and `Err`. A local binding shadows a
constructor name lexically. A program that does not use the prelude compiles exactly as if it did not exist.

### 14.2 Constructors and expected types

`Some(x)`, `None`, `Ok(x)` and `Err(e)` construct the prelude variants without qualification; the qualified form
`Option::<Int>::Some(1)` remains valid. A constructor whose type arguments are not all fixed by its payloads takes
the missing ones from the **expected type** of its position: an annotated `let`/`var`, an assignment, a `return`
value, a call argument whose parameter type is known (a non-generic function, a binding of function type, or a
generic function called with explicit type arguments), a record field or enum payload of known type, and the
payload of an enclosing constructor that itself has an expected type. This applies to every generic enum, not only
the prelude:

```
fn half(x: Int) -> Option<Int> {
    if x % 2 == 0 { return Some(x / 2) }
    return None
}
let r: Result<Option<Int>, String> = Ok(None)
```

An argument fixed by the payloads is never overridden by the expected type (`let x: Option<Int> = Some(true)` is a
type mismatch). Without an expected type, `None` and `Err(e)` need the turbofish (`semantic:E0031`).

### 14.3 The `?` operator

`expr?` takes a prelude `Result<T, E>` or `Option<T>` and yields `T`. On `Err(e)` (or `None`) it returns from the
enclosing function or closure with `Err(e)` (or `None`) of that function's own return type:

```
fn parse(x: Int) -> Result<Int, String> {
    if x < 0 { return Err("negative") }
    return Ok(x)
}
fn double(x: Int) -> Result<Int, String> {
    let v = parse(x)?
    return Ok(v * 2)
}
```

- A `Result` operand requires the enclosing function or closure to return `Result<U, E>` with the **identical**
  error type `E`; an `Option` operand requires it to return `Option<U>`. `U` may differ from `T`. There is no
  implicit conversion of error types and no conversion between `Result` and `Option` (`semantic:E0035`); convert
  explicitly with `match`. An operand that is not a prelude `Result` or `Option` is `semantic:E0034`.
- Inside a closure, `?` exits the closure, as `return` does. Inside a generic function the error type may be a type
  parameter.
- `?` is a postfix operator, written on the same line as its operand, binding tighter than prefix and binary
  operators: `-x?` is `-(x?)`, `a + b?` is `a + (b?)`, `f()?.field` reads the field of the success value, and on
  `Option<Option<T>>` `x?` yields `Option<T>` while `x??` yields `T`. Each `?` counts one level of syntax depth.
- `?` is not a constant expression (`semantic:E0020`).

### 14.4 Unused values and explicit discard

An expression statement whose value is a prelude `Result` or `Option` is reported (warning `semantic:E0036`).
Discard it explicitly with `let _ = expr`. `_` is an ordinary name in a `let`: the value is bound and may be read,
and `let _` may be repeated in one scope (each declares a fresh `_`).

### 14.5 Limitations

No declared error conversion at `?`; no `T?` type syntax, no `?.` or `?:` operators and no helper functions
(`unwrap_or`, `map`, …) — use `match`; `match` arms and generic calls without explicit type arguments do not pass
an expected type to constructors. See [`known-limitations.md`](known-limitations.md) (KL-A3-01 to KL-A3-03); cleanup is
§15.

## 15. Errors and cleanup (Alpha A3, in progress — EXPERIMENTAL)

### 15.1 The `Error` type

`Error` is a prelude type for failures: an immutable value holding a message, the secondary errors attached to it,
and a count of secondary errors that were not stored. It is `Printable` and nothing else (no `==`, no ordering). It
is built and inspected with natives:

| Native | Signature | Meaning |
|---|---|---|
| `error` | `fn(String) -> Error` | a new error with this message |
| `error_message` | `fn(Error) -> String` | its message |
| `error_secondary_count` | `fn(Error) -> Int` | the number of stored secondary errors |
| `error_secondary` | `fn(Error, Int) -> Option<Error>` | the `i`-th stored secondary error, `None` out of range |
| `error_omitted_count` | `fn(Error) -> Int` | secondary errors counted but not stored (limits) |

Secondary errors are attached by cleanups that fail while an error is in flight (§15.4). `print` renders an error as
its message, then ` (also: s1; s2)` for its stored secondaries and ` (and N more)` for omitted ones. A top-level
declaration named `Error` shadows the prelude type (warning `semantic:E0041`); the native names above are reserved
like `print` (`semantic:E0022`).

### 15.2 `defer`

`defer { statements }` or `defer expression` registers a **cleanup** of the innermost enclosing block. It runs when
that block is left — by reaching its end, by `return`, by `?`, or by a panic (§15.5) — after the cleanups registered
later in the same block (last registered, first run).

```
fn main() {
    let name = "report"
    defer print("closed", name)
    defer { print("flushing") }
    print("working")
}
```

prints `working`, `flushing`, `closed report`. The body is a closure created when the `defer` statement executes:
a `let` or parameter it uses is copied at that moment; a `var` is shared, so the cleanup sees its value at exit (and,
as for closures, must be function-free, `semantic:E0032`).

- A block body is an infallible cleanup. An expression body has type `Unit` (infallible) or `Result<Unit, Error>` (a
  **fallible** cleanup); any other type is `semantic:E0017`.
- No `return` and no `?` may leave a `defer` body (`semantic:E0037`); closures inside it are unrestricted.
- A fallible cleanup is allowed only in a function or closure returning `Result<T, Error>`, so its failure can be
  reported (`semantic:E0038`); otherwise handle the failure inside the cleanup (for example with `match`).

### 15.3 `using` and resources

A **resource** is a value of a native handle type: an opaque reference to something the runtime must release (a file,
a lock). Resource types and the natives that acquire and release them come from the native catalog; **the language
catalog of this build declares none yet** (the conformance suite uses a test-only catalog).

`using name = initializer { body }` acquires a resource for `body` and releases it when `body`'s scope is left, by
any exit, after the cleanups registered in `body`. Illustratively (`open_file` and `write` stand for natives of a
catalog that provides a `File` resource; this build's language catalog has none):

```
fn save(name: String) -> Result<Unit, Error> {
    using f = open_file(name)? {     // an acquisition native returning Result<File, Error>
        write(f, "hello")?           // `f` is borrowed by a parameter of type `File`
    }
    ...
}
```

- The initializer must be a call of an acquisition native: one returning the resource directly, or returning
  `Result<R, Error>`/`Option<R>` immediately followed by `?` (`semantic:E0039`). If the acquisition fails, nothing is
  registered.
- The binding is immutable. A resource value may only be passed, by its binding, as an argument whose parameter type is
  exactly its resource type (a **borrow**). It cannot be bound by `let`/`var`, assigned, returned, stored in a
  record, enum or cell, captured by a closure or a `defer`, compared, printed, or passed where a type parameter is
  expected (`semantic:E0040`). A resource type cannot be the type of a field, a payload, a binding annotation, a
  function or closure return, or a type argument (`semantic:E0042`).
- A resource whose release can fail needs an enclosing function or closure returning `Result<T, Error>`
  (`semantic:E0038`).
- Releasing a resource twice is harmless: the runtime invalidates it before the release runs, so a second release (for
  example, an explicit release through a borrow, then the end of the scope) does nothing, and a later use reports a
  closed resource.

### 15.4 Leaving a scope

When a block is left, its cleanups run last first; leaving several blocks at once (a `return` or `?` from nested
blocks) runs them innermost block first. A `return` value is evaluated **before** any cleanup runs. Every registered
cleanup runs, even when an earlier one failed:

- a fallible cleanup that returns `Err(c)` while the function was completing normally (or returning `Ok`) makes the
  function return `Err(c)` instead — `Ok` is never returned when one of its cleanups failed;
- while an error is in flight (a returned `Err(e)`, a `?` propagating `e`, or a cleanup that already failed), each
  further failure is attached to it as a secondary error, so the caller receives the first error with the others
  attached (§15.1).

### 15.5 Panics and unwinding

A controlled panic (§9) **unwinds**: functions are left from the innermost outward, and the cleanups registered in
each run as on any other exit. A cleanup that fails or panics while unwinding is recorded and the remaining cleanups
still run. The run then ends with exit status 1 and a report on stderr: the panic (with its source location), the
error that was being handled if a cleanup on an exit path panicked, and the cleanup failures recorded while unwinding
(at most `max_report_secondaries`; the rest are counted).

**Not guaranteed:** no cleanup runs after a **resource-limit** termination (a finite step budget, call depth, memory limits, the
cleanup-entry limit, an exhausted resource table) or an internal integrity failure, and nothing runs if the process
is killed or crashes; unwinding stops if a limit is exhausted while a cleanup runs. Output already written is not
rolled back. Resources still held when a run ends are released by the runtime without running Pura code.

### 15.6 Limits

| Limit | Default | Maximum | Exceeding it |
|---|---|---|---|
| cleanups registered in one function's frame at once | 256 | 4096 | the program is rejected before it runs (bytecode verification) |
| live cleanups in the whole run | 65,536 | 1,048,576 | resource-limit termination |
| secondary errors stored in one `Error` | 64 | 4,096 | counted as omitted |
| weight of one `Error` (errors it contains, with repetitions) | 4,096 | 1,048,576 | counted as omitted |
| secondary failures in a panic report | 64 | 4,096 | counted |
| simultaneously held resources | 65,536 | 1,048,576 | an `Err`/`None` acquisition, or a resource-limit termination for a native returning the resource directly |

### 15.7 Limitations

See [`known-limitations.md`](known-limitations.md) (KL-A3-04 to KL-A3-11).

## 16. Modules and imports (Alpha A4 — EXPERIMENTAL)

A program can span several source files. Modules are a **compile-time** mechanism: `pura run` resolves every module
the entry file reaches, analyzes them together and compiles them into **one** bytecode module. Nothing happens per
module at run time (there are no top-level statements, no module initialization and no runtime loader). The
normative contract is the Alpha subset of [RFC-0007](rfcs/0007-modules.md) (adopted by
[ADR-0026](adr/0026-alpha-module-system.md)).

### 16.1 Files and module paths

A module is one `.pr` file. Its **logical path** is written with `.` separators: `geo.shapes` is the file
`geo/shapes.pr` beneath a package root. Directories are not modules (no index file, no search order), and a missing
file is `module:M0001`.

| Form | Example | Resolves from |
|---|---|---|
| absolute | `geo.shapes` | the root of the importing module's own package |
| relative | `.shapes`, `..geo.shapes` | the importing module's directory: one dot is that directory, each further dot climbs one level |
| rooted | `@mathlib.stats` | the root of the library package that the alias `mathlib` names (§16.5) |

- Path segments and aliases are lowercase: `[a-z][a-z0-9_]*`, at most 64 bytes, and not a Windows device name (`con`,
  `prn`, `aux`, `nul`, `com1`–`com9`, `lpt1`–`lpt9`); otherwise `module:M0002`. The **entry file's** name is not
  restricted (`Teste.pr`, `hello-world.pr` and `Main-Program.pr` all work as entry files).
- A path is written without spaces (`geo.shapes`, not `geo . shapes`); a path with spaces is `syntax:S0017`.
- A relative path that climbs above its package root is `module:M0011`. The entry module's directory is its
  directory relative to the application root; if that directory name is not a valid segment, relative imports from
  the entry are `module:M0013`.
- `@std` is reserved for the standard library, which is not available yet (`module:M0003`).
- The entry file cannot be imported (`module:M0012`).

### 16.2 Import forms

Imports come first in a module, before every declaration (`syntax:S0016` otherwise).

| Form | Binds |
|---|---|
| `import geo.shapes` | the module alias `shapes`; use `shapes.area(…)`, `shapes.Point { … }` |
| `import text.format as fmt` | the module alias `fmt` |
| `from geo.shapes import Point, area as rect_area` | the names `Point` and `rect_area` (a trailing comma is allowed) |
| `from geo.util import *` | every **public** name of `geo.util`, as wildcard names (§16.4) |
| `pub from .shapes import area as surface` | a named re-export (§16.3) |

`pub import …`, `pub from … import *`, `import *`, string paths and `@alias` without a module are `syntax:S0017`.

A qualified name `m.x`, where `m` is a module alias, names a public item of that module: `m.f(…)`, `m.f` as a
function value, `m.K`, the types `m.T` and `m.T<A>`, the record literal `m.T { … }`, the enum constructor
`m.E::V(…)` and the constant pattern `m.K`. Enum-variant patterns stay bare (`Circle(r) => …`) and are resolved
against the matched value's enum type, wherever that enum is declared.

Example — a project whose root is `shop/`:

```
// shop/geo/shapes.pr — a reusable module: no `main`, two public items and one private helper.
pub record Point { x: Int, y: Int }

pub fn area(w: Int, h: Int) -> Int {
    return checked(w) * checked(h)
}

fn checked(n: Int) -> Int {
    if n < 0 {
        return 0
    }
    return n
}
```

```
// shop/geo/util.pr — relative imports: `.shapes` is a sibling of this file.
from .shapes import Point
pub from .shapes import area as surface

pub fn origin() -> Point {
    return Point { x: 0, y: 0 }
}
```

```
// shop/text/format.pr
pub fn label(name: String, n: Int) {
    print(name, n)
}
```

```
// shop/app/main.pr — the entry module.
import geo.shapes
import text.format as fmt
from geo.shapes import Point, area as rect_area
from geo.util import *

fn main() {
    let p = Point { x: 2, y: 3 }
    print(shapes.area(p.x, p.y))
    print(rect_area(4, 5))
    let o = origin()
    print(surface(o.x + 1, 7))
    fmt.label("total", shapes.area(1, 1))
}
```

From `shop/`, `pura run app/main.pr --package-root .` prints `6`, `20`, `7` and `total 1`. Without
`--package-root`, the root is the entry file's directory `app/`, so `geo.shapes` is not found (`module:M0001`).

### 16.3 Visibility and re-exports

- Every top-level declaration is **private to its module** unless marked `pub` (`pub fn`, `pub const`, `pub record`,
  `pub enum`). The fields of a `pub record` and the variants of a `pub enum` are public.
- Naming another module's private declaration, by import or by qualified name, is `semantic:E0043`; naming an item a
  module does not have or export is `semantic:E0044`:

  ```
  import geo.shapes
  from geo.shapes import checked      // E0043: `checked` is private to module `$app:geo.shapes`

  fn main() {
      print(shapes.volume(1))         // E0044: module `$app:geo.shapes` has no public item `volume`
  }
  ```
- A `pub` declaration may not expose a private type in its resolved signature (parameters, result, a constant's
  type, fields, payloads, nested type arguments): `pub fn open() -> Secret`, where `Secret` is a private record, is
  `semantic:E0045`.
- **Named re-exports.** `pub from P import x [as y]` makes `y` (or `x`) a public name of this module that denotes
  the **same declaration** as `x` in `P`. `x` must itself be public in `P` (`semantic:E0043` otherwise). There are no
  wildcard re-exports and no default exports.

Modules are told apart by identity, not by spelling: a module is its package plus its logical path, so `geo.shapes`
imported absolutely and `.shapes` imported from `geo/util.pr` are the same module, and its declarations exist once.
Same-named declarations of different modules are different (two records `P` in two modules are two types). In
diagnostics a module is shown by its canonical name: `$entry`, `$app:geo.shapes`, or `mathlib:stats` for a library.

### 16.4 Name resolution and precedence

A module's **strong** names are its own declarations, its explicitly imported names, its module aliases and its
re-exports. **Wildcard** imports add weaker names. The prelude (`Option`, `Result`, `Error`, `Some`, `None`, `Ok`,
`Err`) is an outer scope.

- **Strong names must be unique** in a module (per namespace: types; functions and constants). Binding one twice is
  `semantic:E0046`, as is importing the same module twice as a whole module or twice by wildcard (whatever the
  spelling). A whole import, selective imports and one wildcard import of the same module may be combined.
- **Explicit beats wildcard.** A strong name always wins over a wildcard name. When it hides a *different*
  declaration, the warning `semantic:E0051` is reported once; the result never depends on the order of the imports.
- **Wildcard conflicts are reported where they matter.** If two wildcard imports provide different declarations of
  one name, or a wildcard name equals a prelude name, using that name is `semantic:E0047` at the use site (at most 8
  candidates are listed, then `… and N more`). The same declaration reached through several imports is one
  candidate. A program that never uses the name is valid.
- **Module aliases cannot be shadowed.** A declaration, parameter, local, pattern binding or closure named like a
  module alias of the same module is `semantic:E0048`.

Example — `colors.pr` and `sizes.pr` each declare `pub fn name() -> String` (returning `"colors"` and `"sizes"`) and
a public constant (`RED`, `LARGE`):

```
// main.pr
from colors import *
from sizes import *
from sizes import name

fn main() {
    print(RED, LARGE, name())
}
```

prints `1 3 sizes`, with the warning `E0051` (``wildcard-imported `name` from `$app:colors` is hidden by a strong
name of this module``). Without the line `from sizes import name`, the call `name()` is
`E0047` (`` `name` is ambiguous here: `name` from `$app:colors`, `name` from `$app:sizes` ``), while `RED` and
`LARGE` still resolve. A local `fn name()` would also win over both wildcard names.

**Prelude shadowing is per module.** A strong name equal to a prelude item shadows it in that module only (warning
`semantic:E0041`); other modules keep the prelude item. In a module that shadows the prelude type `Option`, `Result`
or `Error`, a value whose type contains the prelude type of that name — for example one returned by an imported
function — is `semantic:E0050`, because that module could not name its type.

### 16.5 Packages and `@` aliases

The **application package** is the root directory of the program: the directory given by `--package-root DIR`, or the
entry file's directory. A **library package** is another root directory, given as `--root ALIAS=DIR`, and imported
from the application as `@ALIAS.path`:

```
// vendor/mathlib/stats.pr — inside a library, bare paths resolve in the library itself.
import internal.sum

pub fn mean2(a: Int, b: Int) -> Int {
    return sum.add(a, b) / 2
}
```

```
// vendor/mathlib/internal/sum.pr
pub fn add(a: Int, b: Int) -> Int {
    return a + b
}
```

```
// app/main.pr
import @mathlib.stats
from @mathlib.stats import mean2 as avg

fn main() {
    print(stats.mean2(4, 8))
    print(avg(10, 20))
}
```

`pura run app/main.pr --root mathlib=vendor/mathlib` prints `6` and `15`. Without `--root`, `@mathlib` is an unknown
alias (`module:M0004`).

- An alias belongs to the **importing** package and is never part of a module's identity.
- An alias has the segment form (`[a-z][a-z0-9_]*`); `std` is reserved. An invalid or repeated alias is
  `module:M0010` (invalid resolver input), reported before any source is read.
- In this release only the application has aliases: a library cannot import the application or another library.

### 16.6 Entry module and `main`

The file given to `pura run` is the **entry module**. It must contain exactly one `fn main()` taking no parameters,
not generic, returning `Unit`: missing is `semantic:E0001`, duplicated `semantic:E0002`, any other signature
`semantic:E0003`. Other modules are reusable and need no `main`; a `main` declared in another module is an ordinary
function (`greet.main()` can be called like any other). Running a module without `main` directly — for example
`pura run geo/shapes.pr` — is `E0001`.

The virtual machine independently admits only one plain, non-generic `fn main() -> Unit` as entry point; a bytecode
module with two plain `main` functions is refused as ambiguous.

### 16.7 Cycles

Imports must not form a cycle. A cycle, including a module that imports itself, is `module:M0007`, reported before
semantic analysis with the import sites that form it:

```
// main.pr: import orders · orders.pr: import customers · customers.pr: import orders
error[M0007] (module): import cycle of 2 module(s): customers.pr imports orders.pr (customers.pr:1:8); orders.pr imports customers.pr (orders.pr:1:8)
```

A report shows at most 16 edges of one cycle (the first 8, `… N more …`, the last 8) and at most 16 cycles; the
truncation is always marked. Move the shared declarations into a third module that both import.

### 16.8 Limits

Module resolution charges every cost before doing the work; exhausting a limit is `module:M0008` (naming the limit)
and the compilation fails. The values are **provisional defaults** that may be revised; `pura run` uses them
unchanged.

| Limit | Default |
|---|---|
| packages (application and libraries) | 256 |
| package aliases | 1,024 |
| modules in one program, entry included | 4,096 |
| bytes of one source file | 16 MiB |
| bytes of all source files together | 64 MiB |
| import declarations in all modules | 65,536 |
| segments of one module path (as written and after resolving dots) | 32 |
| distinct module lookups that failed | 64 |
| import binding work (names bound by imports, wildcard expansion) | 1,048,576 |
| name-binding bytes (bytes of imported names hashed, compared or bound in other modules) | 64 MiB |
| declaration-name bytes (the qualified names of the declarations of imported modules, counted per copy, checked before analysis) | 64 MiB |
| resolution work (paths, lookups, graph, lookups of ambiguous names) | 4,194,304 |

An entry file over the per-file limit is an input error (exit status 66); an imported file over it is
`module:M0008`. The compilation-wide limit of 100 diagnostics covers the whole program (§9). See RFC-0007 for the
supported ceilings. The import binding work limit bounds two phases separately (finding the imports and binding their
names), so the work a program's imports may cost is at most twice the value shown.

### 16.9 Reading source files

`pura run` reads every source file, the entry file included, through a Linux **source provider**: only beneath its
package root, never through a symbolic link, never across a mount point, only regular files, at most the size limit.
A module rejected by the provider is `module:M0005` with the reason (for example `symbolic link`). This is path
confinement, not a sandbox. The command line, exit codes and platform requirements are in the
[CLI reference](cli-reference.md); the guarantees are in [internals/source-provider.md](internals/source-provider.md).

### 16.10 Compatibility

A single-file program without imports behaves as before, except:

- `import`, `from`, `as` and `pub` are reserved words (`let from = 1` is now a syntax error);
- an entry file larger than 16 MiB is rejected (exit status 66);
- a `record` or `enum` named `Int`, `Float`, `Bool`, `String` or `Unit` is `semantic:E0021`;
- a `const` named like a generic function is `semantic:E0005`;
- a generic `main` is `semantic:E0003`, and the virtual machine refuses a generic entry point;
- prelude-shadowing messages say "module" instead of "program" (codes unchanged);
- the virtual machine refuses a bytecode module with two plain `main` functions (ambiguous entry point) instead of
  running the first;
- a symbolic-link entry file is rejected (exit status 66); if the link's target is a regular source file, run it by its
  own path. Every other non-regular entry is rejected too (exit status 66): a directory reads `source file rejected:
  directory`, and a FIFO, a socket, a device, `/dev/stdin`, `/dev/fd/N` or a process substitution `<(…)` is refused
  instead of being read; a spelling that requires a directory (`main.pr/`, `main.pr/.`, `.`, `..`) or an empty path is
  refused before anything is opened;
- on systems without a source provider — anything other than Linux on x86-64 or 64-bit ARM, for example macOS or
  Windows — `pura run` refuses to load source files (exit status 66) instead of reading them unconfined.

### 16.11 Limitations

No package manager, manifests, lockfiles, versions or registries; library roots are passed with `--root`. No
`@std` modules yet. No remote, dynamic or file-path imports. No cycles. No unused-import diagnostic (`E0049` is
reserved). Libraries cannot import other packages. Module identity is logical: two paths reaching one file through a
hard link are two modules, and on case-insensitive file systems the stored case of a file name is not checked (use
lowercase file names). See [`known-limitations.md`](known-limitations.md) (KL-A4-01 to KL-A4-06).

## 17. Collections (EXPERIMENTAL)

The prelude provides three typed collections and a weak reference type. They are reference types: assignment and
argument passing share one collection, and `clone()` is the only copy (shallow). They need no import; a declaration
with one of these names shadows the prelude type in its module (warning `semantic:E0041`).

| Type | Contents | Order |
|------|----------|-------|
| `List<T>` | elements by position | index order |
| `Map<K, V>` | one value per key | insertion order (replacing a value keeps the position) |
| `Set<T>` | distinct elements | insertion order |
| `Weak<C>` | a non-owning reference to a `List`, `Map` or `Set` | — |

A map key and a set element must be `Hashable`: `Int`, `Bool`, `String`, and records and enums made only of
`Hashable` values; `Float`, `Unit`, function values, collections and weak references are not. A collection type argument cannot be a resource type (`semantic:E0042`), and a
record or enum cannot contain itself through a collection type argument (`semantic:E0024`). A collection is `Equatable`
and `Printable` as far as its type arguments are, and is never `Hashable` or `Comparable`; a weak reference is
`Equatable` (by identity) and `Printable`.

### 17.1 Literals and construction

```
let xs: List<Int> = [1, 2, 3]
let ages = ["ana": 31, "bo": 27]       // Map<String, Int>
let none: List<String> = []
let empty: Map<String, Int> = [:]
let s: Set<String> = Set::of("a", "b")
let t = Set::from([1, 1, 2])            // Set<Int>: duplicates dropped, first occurrence kept
let n: Map<Int, Bool> = Map::new()
```

The first entry decides whether a literal is a list or a map; mixing them is `syntax:S0018`, and the empty map is
written `[:]` (`syntax:S0019`). A literal takes its type from the expected type (an annotated binding, a parameter, a
return, a field), otherwise from the first entry whose type does not need one; entries of other types are
`semantic:E0055`, and a duplicate constant map key is `semantic:E0056`. `List::new()`, `Map::new()`, `Set::new()` and
`Set::of()` need an expected type or a turbofish (`List::<Int>::new()`), else `semantic:E0031`. There is no set literal.

A literal admits its storage for all entries before evaluating any entry; entries are then evaluated and inserted in
order.

### 17.2 Index steps

`xs[i]` reads element `i` of a list (`Int` index; out of range is the runtime error `IndexOutOfBounds`), and `m[k]` the
value of key `k` (absent key: `KeyNotFound`). `xs[i] = v` replaces an element (no append); `m[k] = v` inserts or
replaces. The receiver, then the index, then the value are evaluated, then the write happens. An index step on another
type, or with an index of the wrong type, is `semantic:E0063`. The `[` of an index step must be on the same line as its
operand; a line starting with `[` starts a new statement. Assigning to a field of an indexed element (`xs[i].f = v`) is
`semantic:E0064` — records are values: write the element instead (`xs[i] = P { … }`).

### 17.3 Members

| Member | `List<T>` | `Map<K, V>` | `Set<T>` |
|--------|-----------|-------------|----------|
| `len() -> Int`, `is_empty() -> Bool` | ✓ | ✓ | ✓ |
| `clear()`, `clone()` | ✓ | ✓ | ✓ |
| `push(x: T)` | ✓ | | |
| `remove(i: Int) -> T` (out of range: `IndexOutOfBounds`) | ✓ | | |
| `get(i: Int) -> Option<T>` | ✓ | | |
| `get(k: K) -> Option<V>`, `contains_key(k: K) -> Bool` | | ✓ | |
| `insert(k: K, v: V) -> Option<V>` (the replaced value) | | ✓ | |
| `remove(k: K) -> Option<V>` | | ✓ | |
| `insert(x: T) -> Bool` (whether it was absent), `remove(x: T) -> Bool`, `contains(x: T) -> Bool` | | | ✓ |

A weak reference has `upgrade() -> Option<C>`. `weak(c)` creates one from a list, map or set. Any other member name is
`semantic:E0061`; a member named without a call (`xs.len`) is `semantic:E0062`. The receiver of a member call is evaluated exactly once, before the
arguments.

### 17.4 Iteration

```
for x in xs { … }                  // a list in index order, a set in insertion order
for i, x in xs.enumerate() { … }   // (Int, T)
for k in m.keys() { … }
for v in m.values() { … }
for k, v in m.entries() { … }
```

A map is iterated only through `keys()`, `values()` or `entries()` (`semantic:E0059`), and these views and
`enumerate()` are valid only as the whole iterable of a `for` header (`semantic:E0060`). The collection is evaluated
once, and the loop holds a reference to it until the loop ends (by exhaustion, `break`, `return`, `?` or a runtime
error). Adding or removing entries of the collection during the loop — through any alias — is the runtime error
`CollectionModifiedDuringIteration` at the next step; replacing a value (`xs[i] = v`, `m[k] = v` for an existing key)
is allowed. `break` leaves the innermost `while` or `for`, `continue` starts its next iteration; both take no value
(`syntax:S0020`), are valid only inside a loop of the same function (`semantic:E0057`), and cannot leave a `defer`
body (`semantic:E0058`). `for`, `in`, `break` and `continue` are reserved words.

### 17.5 Equality, printing and weak references

`==` compares collections of the same type by contents (maps and sets regardless of order); weak references compare
by identity. Lists print as `[1, 2]`, maps as `["a": 1]` (empty: `[:]`), sets as `Set::of(1, 2)`, weak references as
`<weak>` (printing never upgrades). `upgrade()` returns `None` once no strong reference to the collection remains; a
collection is released at the latest when the last variable, entry or loop holding it lets it go, or when the function
holding it returns. An upgraded reference is itself strong while it is held.

### 17.6 Limits

Every collection operation is bounded: collections count toward the heap byte and object limits (admitted before
storage is allocated), each insertion or lookup of a key is bounded by a per-operation key-work limit (runtime error
`KeyWorkLimitExceeded`), a collection has at most 2^32 − 2 entries (`CollectionLengthExceeded`), and under
`--max-steps` collection work is charged in steps before it is done. A refused operation leaves the collection
unchanged.

### 17.7 Limitations

A generic function's type arguments are not inferred from a collection argument (`fn size<T>(xs: List<T>)` is called
as `size::<Int>(xs)`), nor from an expected return type. List `pop`, positional `insert` and `contains` are not
provided yet. There are no first-class iterators. See [`known-limitations.md`](known-limitations.md) (KL-A5-01 to
KL-A5-05). Runnable examples: [`examples/collections.pr`](../examples/collections.pr),
[`examples/word_count.pr`](../examples/word_count.pr), [`examples/weak_references.pr`](../examples/weak_references.pr),
[`examples/inventory/`](../examples/inventory/).

## References

- Normative: [`architecture/MILESTONE_0.md`](architecture/MILESTONE_0.md)
- Grammar: [`spec/grammar-m0.ebnf`](spec/grammar-m0.ebnf)
- RFCs: [`rfcs/README.md`](rfcs/README.md) · ADRs: [`adr/README.md`](adr/README.md)
- Status: [`feature-matrix.md`](feature-matrix.md) · [`known-limitations.md`](known-limitations.md) ·
  [`conformance.md`](conformance.md)
