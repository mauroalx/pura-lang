# RFC-0001 — Grammar and base syntax of Pura-Lang

- **Identifier:** RFC-0001
- **Status:** Draft · **M0 subset Accepted (granular, 2026-11-27)** — the normative source for M0 is
  `docs/architecture/MILESTONE_0.md`; the rest of the RFC remains Draft.
- **Author(s):** Pura-Lang maintainers (proposal); pending maintainer approval.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0013 (C-like syntax), ADR-0014 (mutability), ADR-0005 (gradual types),
  ADR-0006 (errors), ADR-0015 (objects), ADR-0002 (bytecode)
- **Prerequisites (RFCs):** — (foundational)

## Maintainer review (2026-11-27) — direction approved, kept Draft

The direction is approved, **conditional on the normative grammar**. Incorporated guidelines (categories:
**C** = contract, **EI** = initial strategy, **OF** = future optimization):

- **(EI)** Formalism: **EBNF** for documentation; **recursive descent + Pratt parser** as the
  implementation strategy — to be compared with PEG (diagnostics / recovery / maintenance / performance).
- **(C)** `;` is **optional**, with **deterministic** termination/continuation rules; it must **not**
  reproduce the ambiguities of JavaScript's ASI.
- **(C)** `let` (immutable binding), `var` (mutable), `const` (compile-time constant).
- **(C/EI)** String interpolation `${expression}` (conditional on grammatical validation).
- **(C)** UTF-8, Unicode identifiers, reserved words, numeric literals, escapes, comments,
  **doc-comments**, precedence and associativity.
- **(C)** Declarative UI blocks use the **same language**, preferably as **sugar with a formal lowering**
  onto the core; **no GTK dependency in the frontend**.
- **(OF)** Lossless CST (formatter/LSP) — not required in the first stage.
- **(C)** Syntactic depth limits, error recovery, and protection against excessive resource consumption.
- **(C)** Editions: prepare the architecture; **without requiring multiple editions for Beta**.
- **Status: Draft** until the grammar and the conformance cases are formalized.

## Summary

Defines Pura-Lang's base syntax and formal-grammar strategy: a C-like family with braces, **a single
language** for conventional code and declarative UI blocks, immutable by default, with null safety and
error handling via result + `?`.

## Motivation

The whole toolchain (lexer, parser, formatter, LSP, disassembler) depends on a formal, unambiguous, and
stable grammar. ADR-0013 fixed the direction; this RFC formalizes it.

## Problem

We need a grammar that is: (a) familiar (reduces friction); (b) consistent between logic and UI;
(c) unambiguous; (d) capable of high-quality error recovery; (e) compatible with gradual typing and a
register-based bytecode.

## Goals

- A formal grammar (EBNF/PEG — see Open questions) with conformance examples.
- A single syntax for code and the Desktop SDK (no second language).
- Clear rules for: declarations (immutable/mutable), functions, types, modules, errors, declarative
  blocks, comments/doc-comments.

## Non-goals

- Defining the complete semantics of types/memory/concurrency (left to their own RFCs).
- Metaprogramming/macros (deferrable/experimental).
- Excessive syntactic sugar (ADR-0013) or multiple ways to express the same operation.

## Specification

> **Proposal (Draft).** Examples are **conceptual**, not implementation.

**Declarations (ADR-0014 — immutable by default):**
```
let title = "Pura"           // immutable binding
var counter = 0              // mutable binding
const MAX: Int = 100         // compile-time constant (to be decided vs let)
```

**Functions and errors (ADR-0006 — result + `?`):**
```
fn load(path: String) -> Result<Text, IoError> {
    let data = fs.read(path)?      // propagates a recoverable error
    return Ok(data)
}
```

**Types / null safety (ADR-0005 — sound):**
```
let name: String = "ok"      // non-null by default
let middle: String? = nil    // explicitly nullable
```

**Objects (ADR-0015 — hybrid, composition over inheritance):**
```
interface Drawable { fn draw() }
class Button : Drawable { fn draw() { ... } }   // limited single inheritance
```

**Declarative UI blocks (same language):**
```
window {
    title: "Pura Desktop"
    state message = "Hello"
    column {
        text(message)
        button("Ok") { on click { message = "clicked" } }
    }
}
```

**Items to formalize in the grammar:** tokens/lexemes; operator precedence and associativity; optional
`;` plus the statement termination/insertion rule; multi-line expressions; trailing commas; literals
(numbers, strings, interpolation); comments and **doc-comments** (feeding the documentation generator);
declarative blocks as sugar over expressions.

## Examples

Valid and **invalid** examples (with the expected diagnostic) will be part of the conformance suite
(ADR-0016). Invalid example:
```
let x =            // error: expression expected after '='  (recovery: synchronize at end of line)
```

## Alternatives considered

- Significant indentation (rejected in ADR-0013: whitespace-sensitive).
- Pascal/VB `begin/end` (rejected: verbose, less familiar).
- A separate DSL for UI (rejected per ADR-0013: avoid a second language).

## Dependencies

Foundational. Enables the VM RFC (0002), the type-system RFC, the object-model RFC, and the toolchain.

## Architectural impact

Defines the lexer↔parser↔AST boundary; the declarative blocks require an AST that unifies UI and logic
without an isolated grammatical branch.

## Security impact

An unambiguous grammar plus robust error recovery reduce the attack surface of malicious parsing
(parser fuzzing in ADR-0016).

## Performance impact

The choice of PEG vs LL(k)/LALR affects parse speed and error quality — to be measured. The optional `;`
must not require expensive backtracking.

## Compatibility

First version of the grammar; versioned by **edition** (ADR-0017). Post-1.0 syntactic changes follow the
edition policy.

## Testing strategy

Golden AST tests; a conformance corpus (valid/invalid) bound to this RFC; lexer/parser **fuzzing**;
error-recovery tests; property-based round-trip parse→print→parse.

## Acceptance criteria

- A complete, unambiguous formal grammar published.
- A conformance corpus (valid + invalid with diagnostics) defined.
- Reference examples covering all constructs.
- Explicit maintainer approval.

## Open questions

1. Formalism: **PEG** vs **LL(k)/LALR**? (affects tooling and error messages)
2. Optional `;`: the exact termination rule (ASI-like? newline-sensitive?).
3. `const` vs `let` (is a distinct compile-time constant needed?).
4. String interpolation syntax.
5. Reserved keywords (`let/var/fn/class/interface/...`) — the canonical list.
6. Declarative blocks: pure sugar or a first-class construct?

## References

ADR-0013/0014/0005/0006/0015; developer-familiarity and language-precedent research; the conceptual
example from the project foundation document.

## Alpha subset — ratified and adopted (2026-11-29; ADR-0024)

> **Authoritative and self-contained.** This section is the normative grammar for the Alpha composite-type and
> generics syntax. It is **additive** to the M0 grammar and does **not** change M0 byte-level rules. **Ratified and
> adopted ≠ implemented ≠ conformant** — no lexer/parser changes are made by adopting this grammar, and A1
> implementation has not begun. The whole RFC remains **Draft**; only this precisely identified subset is adopted.

> **Ratified syntax (2026-11-29).** Explicit type arguments in **expression position** (record/enum construction and
> function calls) use the **turbofish** form `name::<Args>`, e.g. `Point::<Int> { … }`. This is the **ratified**
> notation — a deliberate, observable choice over bare-angle-bracket construction `Point<Int> { … }` — adopted to make
> generic arguments unambiguous against comparison operators under a recursive-descent + Pratt parser. Type
> **annotations** keep bare angle brackets (`let p: Point<Int>`), and type arguments are **inferred** in the common
> case (so explicit construction-site arguments are rare).

### Grammar (EBNF)

> Nonterminals `block`, `expr`, `params`, `ident`, and the literal lexemes (`int_lit`, `bool_lit`, `string_lit`) are
> inherited from the base M0 grammar (this RFC's body and `docs/spec/grammar-m0.ebnf`). Pattern matching is an Alpha
> addition, so its sub-productions (`pattern`, `nominal_pat`, `literal_pat`, `wildcard`) are **defined here** — they
> are **not** inherited from M0, which has no pattern matching.

```ebnf
(* ---- Type position: angle brackets are type-argument brackets here ---- *)
type        = type_ref ;                                   (* nullable "T?" is NOT part of the A1 composite/generics scope — see note *)
type_ref    = type_name , [ type_args ] ;                  (* the ONLY place type arguments attach in type position *)
type_name   = ident , [ "." , ident ] ;                   (* primitive (Int/Bool/String/Float/Unit) or nominal; the current Alpha subset
                                                        supports one qualifier, an import alias; deeper qualification is not
                                                        supported now and is not a permanent restriction *)
type_args   = "<" , type , { "," , type } , ">" ;         (* nested args allowed: Map<String, List<Int>> *)

(* ---- Declarations ---- *)
record_decl   = "record" , ident , [ generic_params ] , "{" , [ field_decls ] , "}" ;
field_decls   = field_decl , { "," , field_decl } , [ "," ] ;
field_decl    = ident , ":" , type ;                      (* NO per-field mutability keyword *)
enum_decl     = "enum" , ident , [ generic_params ] , "{" , variant_decls , "}" ;
variant_decls = variant_decl , { "," , variant_decl } , [ "," ] ;
variant_decl  = ident , [ "(" , type , { "," , type } , ")" ] ;   (* a unit variant is declared without parentheses *)
fn_decl       = "fn" , ident , [ generic_params ] , "(" , [ params ] , ")" , [ "->" , type ] , block ;
generic_params= "<" , type_param , { "," , type_param } , ">" ;
type_param    = ident , [ ":" , bound , { "+" , bound } ] ;
bound         = "Equatable" | "Hashable" | "Comparable" | "Printable" ;   (* CLOSED set *)

(* ---- Postfix expression chain (defines precedence for access / call / construction) ---- *)
postfix_expr  = primary_expr , { postfix_op } ;
postfix_op    = "." , ident                                (* field access *)
              | [ turbofish ] , "(" , [ args ] , ")" ;     (* direct call; turbofish only right before "(" *)
primary_expr  = record_lit | enum_ctor | qualified_ident | literal | "(" , expr , ")" ;
turbofish     = "::" , type_args ;                         (* explicit type args, expression position only *)
record_lit    = type_name , [ turbofish ] , "{" , [ field_inits ] , "}" ;  (* SINGLE record-literal production *)
field_inits   = field_init , { "," , field_init } , [ "," ] ;
field_init    = ident , ":" , expr ;
enum_ctor     = type_name , [ turbofish ] , "::" , ident , [ "(" , [ args ] , ")" ] ;
qualified_ident = ident , { "." , ident } ;
args          = expr , { "," , expr } , [ "," ] ;

(* ---- Pattern matching (Alpha; all pattern sub-productions defined here) ---- *)
match_expr  = "match" , expr , "{" , match_arm , { match_arm } , "}" ;   (* at least one arm *)
match_arm   = pattern , "=>" , ( expr | block ) , [ "," ] ;
pattern     = nominal_pat | literal_pat | wildcard ;
nominal_pat = type_name , [ "::" , ident ] , [ "(" , [ pattern , { "," , pattern } , [ "," ] ] , ")" ] ;
                                                       (* empty "()" is allowed only for a unit variant and is equivalent to
                                                          the form without parentheses *)
literal_pat = [ "-" ] , int_lit | [ "-" ] , float_lit | bool_lit | string_lit ;
                                                       (* the full i64 range is expressible, including -9223372036854775808;
                                                          a float pattern matches under IEEE-754 equality (the language's ==):
                                                          0.0 and -0.0 match each other and NaN matches no literal pattern *)
wildcard    = "_" ;
```

### Deterministic disambiguation rules (observable syntax — not left to the parser)

- **Single attachment of type arguments.** Type arguments attach in **exactly one** place in type position
  (`type_ref` via `type_args`) and, in expression position, **only** through `turbofish`. No production attaches a
  second generic-argument list to a construct that already has one; `record_lit` is a **single** production reusing
  `type_name` (+ optional `turbofish`).
- **`<`/`>` vs. generic construction.** In **type position**, `<…>` are type brackets. In **expression position**,
  bare `<` and `>` are **always comparison operators**; explicit type arguments in expression position use **only**
  the turbofish `::<…>`. So `a < b` is comparison; `id::<Int>(x)` is a generic call; `Point::<Int> { … }` is generic
  construction — no ambiguity, no backtracking. (The turbofish construction form is the *ratified* notation above.)
- **Bare-identifier pattern resolution (deterministic; independent of outer lexical bindings; no capitalization
  convention).** A bare unqualified identifier in pattern position (a `nominal_pat` with no `::variant`, no payload) is
  parsed into the AST as an **unresolved nominal pattern**; the **semantic analyzer** classifies it against the
  **scrutinee's type**, in this fixed order:
  1. If the name is a **no-payload variant of the scrutinee's enum type**, it is a **variant pattern**.
  2. Otherwise, if the name is a **module-level compile-time constant** of a compatible type, it is a **constant
     pattern** (compared by value).
  3. Otherwise, it **introduces a fresh binding** of that name, scoped to the arm body.
  This resolution is determined **only** by the scrutinee's enum variants / module constants — it is **NOT** affected
  by whether an ordinary outer **lexical value binding** of the same name happens to be in scope (an outer variable
  never turns a variant pattern into a binding, and never changes a binding into a variant). There is therefore **no
  dependence on undocumented implementation/resolution order and no shadowing-based ambiguity.** A bare name that is
  **both** a no-payload variant of the scrutinee enum **and** a module constant of a compatible type (a real
  collision) is a **diagnostic** requiring the qualified form `Type::Variant`. No upper/lower-case convention is
  imposed. Duplicate bindings within one pattern are a diagnostic.
- **Qualified variant patterns & payloads.** `Type::Variant(p, …)` matches a payload-bearing variant; `Type::Variant`
  matches a no-payload variant unambiguously; nested patterns recurse. Wildcard `_` matches anything and binds nothing.
  Exhaustiveness is checked semantically over the enum's variants (a non-exhaustive `match` without `_` is a
  diagnostic).
- **Record literal vs. block.** A record literal always has a type-name prefix; a bare `{ … }` is a **block**. In a
  **condition or scrutinee** position (`if`/`while` condition, `match` scrutinee) a leading `{` is the **block**, so a
  record literal there must be **parenthesized** (`(Type { … })`).
- **Postfix precedence.** Field access, direct call, and turbofish bind as `postfix_op` on a `primary_expr`
  (left-associative chain), so `a.b.c`, `f(x).y`, and `id::<Int>(x).z` parse deterministically.
- **Nested generics.** `Map<String, List<Int>>` closes with single `>` tokens; the lexer does **not** emit a `>>`.
- **Qualified names vs. turbofish.** Paths use `.`; `::` is used only for the turbofish and enum-variant selection,
  never as a module-path separator, so there is no collision.
- **`match` in statement vs. expression position.** `match` is an expression and **all arms must agree on one result
  type** (semantic check) in **both** positions. In **statement** position the agreed result value is simply
  **discarded** (the statement has type `Unit`); arm-type agreement is **still required** (it is not relaxed).
- **Nullable `T?` is deferred (not A1).** The nullable type syntax `T?` (ADR-0005 null safety) and optional/`Result`
  values (RFC-0013) are **not** part of the A1 composite-types/generics syntax; they are owned and delivered by their
  own batches. The A1 `type` production above therefore does **not** include `?`.
- **Optional semicolons.** Statement termination follows the base M0 rule (newline-terminated; `;` optional); the
  Alpha additions introduce no new terminator and require no backtracking over `;`.

### Direct generic calls are A1

**Direct (named) generic function declarations, calls, and execution are part of A1** — `postfix_op` call on a named
callee, generic or not (`identity::<Int>(10)` or inferred `identity(10)`), is A1 scope and must be demonstrable by
actual direct generic execution. Only **first-class function values, indirect calls through a function value,
closures, capture environments, escaping closures, and upvalues are A2**. Direct generic calls are **not** deferred to
A2 merely because indirect calls and closures are A2.

### Examples

**Positive (valid under this grammar):**
```
record Pair<T: Comparable> { a: T, b: T }          // bound is in the closed set
let p = Pair { a: 1, b: 2 }                        // type arguments inferred
let q = Pair::<Int> { a: 1, b: 2 }                 // explicit args via turbofish (ratified construction form)
let d = p.a
enum Shape { Circle(Int), Rect(Int, Int), Empty }
let area = match s { Circle(r) => r, Rect(w, h) => w, Empty => 0 }   // Empty = unit variant; Circle(r)/Rect(w,h) = payload variants binding r/w/h
let any = match t { 0 => "zero", other => describe(other) }          // 'other' is a BINDING (not a variant of t's type)
let col = match s { Circle => 1, _ => 0 }                            // 'Circle' resolves to the variant even if an outer 'let Circle = ...' exists
let qv  = match s { Shape::Empty => 0, _ => 1 }                      // explicitly qualified variant
let m: Map<String, List<Int>> = make_map()         // type position: angle brackets
let id = identity::<Int>(10)                        // DIRECT generic call (A1), explicit args
let n  = identity(10)                               // DIRECT generic call (A1), inferred args
let less = a < b                                    // expression '<' = comparison
```
**Negative (each shows the stated diagnostic):**
```
let x = if Point { x: 1, y: 2 }.x > 0 { 1 } else { 0 }
                                                   // the '{' after 'Point' in the CONDITION starts the if-block, leaving
                                                   // '.x > 0' dangling → parse error; fix: if (Point { x: 1, y: 2 }).x > 0 { ... }
match Config { debug: true } { _ => () }           // '{' in the SCRUTINEE starts a block → parse error;
                                                   // fix: match (Config { debug: true }) { ... }
let g = identity<Int>(10)                           // NOT a parse error: parses as comparisons ((identity < Int) > (10)),
                                                   // which is not the intended generic call and is a type error; use identity::<Int>(10)
let bad = match s { Circle(r) => r, Rect(w,h) => "x", Empty => 0 }   // arms disagree on type → semantic error
let ne  = match s { Circle(r) => r, Rect(w,h) => w }                 // non-exhaustive (Empty missing, no '_') → diagnostic
let amb = match v { Pending => 0, _ => 1 }                           // if 'Pending' is BOTH a unit variant of v's enum AND a module
                                                                    // constant of compatible type → ambiguity diagnostic; use Status::Pending
let k: Map<Float, Int> = ...                        // Float is not Hashable → diagnostic (see RFC-0003)
record R { f: List<Int> }   // then: Map<R, Int>    // R has a reference-bearing field → not Hashable → diagnostic (RFC-0003)
```
> These illustrate the **grammar**. Executable conformance fixtures that require user-facing `List`/`Map`/`Set`, or
> `?`/`using`, belong to their owning batches (A5/A3); A1 validates the grammar by parse tests and validates **direct
> generic execution** at runtime. Examples that cannot run on the current M0 implementation are **proposed/adopted
> future-language** examples, not passing runtime tests.

**Associated semantics (authoritative owners):** types/hashing → **RFC-0003**; memory/weak/cycles → **RFC-0004**;
verifier/call-boundary → **RFC-0002**; errors/`?` → **RFC-0013**; resources/`using` → **RFC-0011**. Index:
**ADR-0024** + `docs/architecture/ALPHA_NORMATIVE_BASELINE.md`.
