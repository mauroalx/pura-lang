# Type System Internals

**Status:** PARTIAL — M0 local type checking and inference are IMPLEMENTED in `pura-sema`; the full
type system (RFC-0003: gradual typing, null safety, generics, objects) is PLANNED. This document
describes the M0 core. The Alpha composite types and minimal generics (implementation candidates) are described
in [language-reference.md](../language-reference.md) §11–§12 and, at the bytecode level, in
[bytecode-verification.md](bytecode-verification.md).

## Objective

Assign a type to every expression, enforce the M0 typing rules with no implicit coercion, and check
mutability, control-flow returns, and the entry point — producing diagnostics and the typed
`SemanticModel`.

## Types (NORMATIVE, MILESTONE_0 §2)

`Ty`: `Int` (i64), `Float` (IEEE-754 binary64), `Bool`, `Str` (UTF-8, immutable), `Unit` (absence of
a return value, distinct from any nil — nil does not exist in M0), plus an internal `Error` poison
type used to suppress cascading diagnostics (it is compatible with everything). An omitted function
return annotation means `Unit`.

## Typing rules (NORMATIVE, MILESTONE_0 §3) — no implicit coercion

- **Arithmetic** `+ - * / %`: both operands numeric and of the **same** type (`Int`+`Int`→`Int`,
  `Float`+`Float`→`Float`). Mixed `Int`/`Float` is an error (`E0016`) — there is no `Int`↔`Float`
  conversion in M0 (`KL-0002`).
- **Comparison** `< <= > >=`: numeric, same type → `Bool`.
- **Equality** `== !=`: same type (not `Unit`) → `Bool`.
- **Logical** `&& ||`: both `Bool` → `Bool`. **Both operands are type-checked** even though the
  operators short-circuit at runtime (checking is independent of runtime evaluation).
- **Bitwise and shifts** `& | ^ << >> >>>`: both operands `Int` → `Int` (any other type, `Bool` included, is `E0016`).
- **Unary** `-` requires numeric; `!` requires `Bool`; `~` requires `Int`.
- `if`/`while` conditions must be `Bool` (`E0015`) — there is no truthiness.

## Local inference

`let x = expr` infers `x`'s type from `expr`; an annotation, if present, must match (`E0010`).
Inference is local (no Hindley–Milner, no cross-statement unification): each expression's type is
computed bottom-up from its operands and recorded in `SemanticModel.expr_types`.

The type arguments of a generic call, record literal or enum constructor written without them are inferred by
**local structural inference** (`pura-sema/src/unify.rs`): each argument's already inferred type is matched against
the open declared type of its position (`FieldTy`), descending into applications and function types of the same
constructor and arity; a `Param(k)` position binds parameter `k` or compares with its first binding (a different one
is `E0031`). The walk is iterative (explicit stack), left to right and pre-order, and never iterates a hash map, so its
result and diagnostics are deterministic. It is driven by the declared types only, so it takes at most one step per
node of them: the declaration's precomputed structural cost, which counts those nodes, is charged to the aggregate
inference budget (`max_inference_work`) **before** the walk, and the walk receives the charged amount as its allowance,
counts its steps and fails closed (`E0031`) if they would exceed it. An exhausted budget is never a successful
inference.

## Names, scopes, mutability (MILESTONE_0 §5)

- `let` (immutable) / `var` (mutable) / `const` (compile-time constant expression) / parameter
  (immutable). Assignment is allowed only to a `var` (`E0012`/`E0013`/`E0014`).
- Lexical scopes with a scope tree; **initialization before use** (a name is visible only after its
  declaration); redeclaration in the same scope is an error (`E0021`); shadowing in an inner scope
  is allowed (distinct `SymbolId`).
- **Forward references to functions** are allowed (signatures are collected first); top-level consts
  resolve in source order (`KL-0003`). Functions are not first-class values (`KL-0006`).

## Calls

A call resolves to a Pura function (`FuncId`), a native (`NativeId`), or — through a function value — an indirect
call; arity and argument types are checked (`E0008`/`E0009`). A bare callee name resolves lexically, like a value
reference: a local or parameter shadows a top-level function, and a non-function binding is `E0007`. A function
type `fn(P…) -> R` is the structural, interned `Ty::Func`; a top-level function's name in value position is its
function value (a generic one needs explicit type arguments). Function types are `Equatable` and `Printable` only. `print` is the variadic native builtin (D1): zero or more printable
arguments (`Int/Float/Bool/String`), returns `Unit` (`MILESTONE_0.md` §9.1). Native names are
reserved in the global namespace (`E0022`).

## Control-flow return checking

A value-returning function must return on all paths (`E0018`). The analysis is **conservative**, not
a full control-flow graph: a `return`, or an `if` whose `then` and `else` branches both return,
counts as a definite return; a `while` does not (the condition may be false) — so a function may need
a redundant trailing `return` (`KL-0005`). Unreachable code after a definite return is a non-blocking
**warning** (`E0019`, decision D2) but is still type-checked.

## Entry point (MILESTONE_0 §1)

Exactly one `fn main()`, no parameters, returning `Unit` (`E0001`/`E0002`/`E0003`).

## Invariants

- No silent coercion anywhere; unsupported operand combinations are explicit diagnostics.
- A primary error poisons its result (`Ty::Error`) to avoid cascades (a single root error yields a
  single diagnostic).

## Collections

The built-in collections are prelude generic types: `List<T>`, `Map<K, V>`, `Set<T>` and `Weak<C>` (`C` a list, map
or set type). They are represented as generic applications over a built-in collection base (`GenericBase::Coll`), so
the existing type rules — application depth and count, handle confinement, function-freedom, capability derivation —
apply to them as to user generic instances. A declaration with the same name shadows the prelude constructor. A map
key and a set element must be `Hashable`; a collection type argument cannot be a resource type; a record or enum
cannot contain itself through a collection type argument. A list, map or set is `Equatable` and `Printable` as far as
its type arguments are, and is never `Hashable` or `Comparable`; a weak reference is `Equatable` and `Printable`.
Literals take their element types from their entries or the expected type; `xs[i]` on `List<T>` requires an `Int`
index and yields `T`, `m[k]` on `Map<K, V>` requires `K` and yields `V`. Member calls, associated functions
(`List::new`, `Map::new`, `Set::new`, `Set::of`, `Set::from`), `weak(…)` and `for` loops are resolved by `pura-sema` (module `collections`) and recorded
in the semantic model for lowering. The user-facing rules are in `docs/language-reference.md` §17.

## Known limitations

`KL-0002` (no `Int`↔`Float` conversion), `KL-0003` (const source-order), `KL-0005` (conservative
returns), `KL-0006` (no first-class functions), `KL-0001` (ASCII identifiers). Full RFC-0003 typing
(gradual/null-safety/generics/objects) is PLANNED.

## Testing

Unit tests in `pura-sema` plus `conformance/sema/` fixtures (one per rule, `OK/WARN/ERR`).

## References

RFC-0003, `MILESTONE_0.md` §1/§2/§3/§5/§9.1, `docs/known-limitations.md`,
[ast-and-semantic-model.md](ast-and-semantic-model.md), [diagnostics.md](diagnostics.md).
