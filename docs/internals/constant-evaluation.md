# Constant Evaluation

**Status:** IMPLEMENTED (M0.3 step 3). Crate: `pura-compile` (module-level). Shared semantics:
`pura-bytecode::ops`. Spec: `MILESTONE_0.md` §3/§5. Lowering to bytecode (step 4) is IMPLEMENTED.

## Mandatory evaluation vs. optional folding (NORMATIVE distinction)

- **Constant evaluation (this step) is mandatory.** A `const` *must* have a value at compile time
  (MILESTONE_0 §5). The evaluator computes that value for every `const`.
- **Constant folding is an optional optimization** of ordinary (non-`const`) expressions. It is
  **not** implemented here and is deliberately deferred; it must never change observable behavior,
  anticipate a runtime failure, or evaluate an operation that would not execute.

These are kept distinct on purpose: evaluating a `const` is a semantic requirement; folding a normal
expression is a performance choice.

## Semantic equivalence (NORMATIVE, §3)

Compile-time evaluation and the VM must compute the **same** results and raise the **same**
kinds of error. This is achieved by **sharing one implementation** of the scalar semantics:
`pura-bytecode::ops` holds the checked integer arithmetic, the IEEE-754 float arithmetic, and the
comparisons. The constant evaluator calls `ops`; the VM (M0.4) will call the same `ops`. There is no
second copy of the arithmetic semantics (the explicit goal: minimal sharing, no VM anticipated).

Covered boundaries (tested):

- **Integer:** checked overflow (`+ - *`, negation of `i64::MIN`), division truncates toward zero,
  remainder takes the dividend's sign, `/ 0`, `% 0`, and `i64::MIN / -1` / `i64::MIN % -1` overflow.
- **Float:** IEEE-754 (`/0 → ±inf/NaN`), `NaN` equality is false, `-0.0` is preserved (distinct bit
  pattern — the constant pool keeps it distinct from `+0.0`).
- **No silent coercion:** `Int` and `Float` never mix (the semantic model already guarantees types).
- **Short-circuit and order:** `&&`/`||` evaluate the right operand only when needed; evaluation is
  left to right. So `false && (1 / 0 == 0)` is `false` with **no** division-by-zero error.

## Failures are controlled (not panics)

An arithmetic failure in `ops` is a typed `ArithError` (overflow / divide-by-zero /
remainder-by-zero). At runtime it will be a controlled Pura panic (M0.4); during constant evaluation
it is a **diagnostic** (the compiler never panics on user input):

- `E0023` integer overflow · `E0024` division by zero · `E0025` remainder by zero · `E0065` shift count outside
  `0..=63` (`<<`, `>>`, `>>>`) (category `semantic`). A `const` whose evaluation fails has no value and does not block the others.

## How it works

`evaluate_consts(program, model) -> ConstValues` evaluates top-level consts in source order, then
function-local consts, using the resolved `SemanticModel` to look up references to other constants
(`use_symbol`) — it never re-resolves names or types. It assumes a **valid** model (one is produced
only when sema has no errors). Output: a `SymbolId → Const` map plus any `E0023..E0025` / `E0065` diagnostics.

The produced values are the serialized constants (`pura_bytecode::Const`) that lowering (step 4) will
intern into the module's constant pool.

## Data structures

- `pura_bytecode::ops::{ArithError, int_arith, int_neg, float_arith, float_neg, int_cmp, float_cmp}`.
- `ConstValues { values: HashMap<SymbolId, Const>, diagnostics }`.

## Invariants

- One implementation of scalar semantics, shared with the VM.
- `const` evaluation is mandatory; folding of ordinary expressions is not done here.
- Failures surface as diagnostics at compile time, never as a compiler panic or silent wrong value.

## Testing

`pura-compile` unit tests cover int/float/bool evaluation, const→const references, `i64::MIN`,
overflow/div0/rem0 diagnostics, `i64::MIN / -1`, remainder sign, `-0.0` preservation, `&&`/`||`
short-circuit avoiding a failing operand, and `NaN` equality. `pura-bytecode` tests cover the `ops`
boundaries directly.

## References

`MILESTONE_0.md` §3/§5, [bytecode-instruction-set.md](bytecode-instruction-set.md),
[ast-and-semantic-model.md](ast-and-semantic-model.md), [diagnostics.md](diagnostics.md).
