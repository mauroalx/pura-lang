# AST and Semantic Model

**Status:** IMPLEMENTED (M0 subset). Crates: `pura-ast` (AST + `NodeId`), `pura-sema` (analysis +
`SemanticModel`). Spec: `MILESTONE_0.md` §2/§5/§12, RFC-0003. The `SemanticModel` is the M0.3
**semantic output contract** (step 1).

## 1. AST (`pura-ast`)

### Objective

A minimal tree for the M0 subset, carrying a `Span` (location) and, since M0.3, a `NodeId`
(identity) on every relevant node.

### Structure

- `Program { items }`; `Item::Func(FuncDecl) | Const(ConstDecl)`.
- `FuncDecl { name, params, ret, body, span }`, `Param { name, ty, span }`,
  `ConstDecl { name, ty, init, span }`, `Block { stmts, span }`.
- `Stmt`: `Binding{mutable,name,ty,init}`, `Const`, `Assign{target,value}`,
  `If{cond,then_block,else_branch}`, `While`, `Return`, `Expr`.
- `Expr`: `Int/Float/Bool/Str` literals, `Name(Ident)`, `Unary{op}`, `Binary{op}`, `Call{callee,args}`.
- `Ident { id: NodeId, name, span }`.
- Collections add `Expr::ListLit { elems }`, `Expr::MapLit { entries }` (each `MapEntry { key, value }`),
  `Expr::Index { base, index }`, `Stmt::SetIndex { target, value }` (the target is an `Expr::Index`),
  `Stmt::For(ForStmt { first, second, iterable, body })`, `Stmt::Break` and `Stmt::Continue`.

### Members of records and enums

A `RecordDecl` or `EnumDecl` holds its member functions (`MemberDecl`) after its fields or variants. The parser makes
each member an ordinary `FuncDecl`: a method's receiver becomes the first parameter `self`, typed as the owner applied
to its type parameters, and the owner's type parameters (with fresh node identities) are prepended to the member's
own. `Program::functions()` is the one canonical order of every function declaration (each top-level function at its
position, a type's members at the type's position); semantic analysis numbers functions in that order and lowering
emits them in it. Member functions are bound in no scope: the semantic model records, by call node, the direct target
of a method call (`is_member_call`) or of an associated-function call (`is_assoc_call`).

Explicit type arguments of a member call are kept on the call node: `Expr::Apply.type_args` for
`recv.name::<T>(args)` (empty for every other call) and `Expr::EnumCtor.member_type_args` for
`Type[::<A>]::name::<B>(args)` (empty for an enum constructor). They are the member's own type parameters; the owner's
come from the receiver's type or the path. A member call with type arguments is typed like one without, through the
same generic-call path (`infer_generic_call_at`), and lowering reads the recorded resolution as for any generic call.

### Private fields

`FieldDecl.vis` is `Public` unless the field is declared with the contextual `priv`. Semantic analysis keeps the
privacy of every field with the field list of `RecordDef`/`GenericRecordDef` (set together by `set_fields`, with the
first private field precomputed) and the declaring module in the record owner tables. Every read, write and call of a
field is typed by `infer_field`, which calls `check_field_visible`; every record literal goes through
`check_construction_visible` before its shape is checked. Both report `E0043` outside the declaring module. The E0045
check of public declarations skips private fields. Privacy is a compile-time rule. Lowering also carries each field's
flag into the record's bytecode type definition (`RecordDef::field_is_private` / `GenericRecordDef::field_is_private`,
format 13 kind `3`), where its only use is `print`, which shows the public fields followed by `..`; field access,
construction, equality and hashing in the VM are unchanged by it.

### `to_sexpr` (test oracle)

`to_sexpr(&Program) -> String` is a deterministic textual form used by the golden conformance tests.
It is **not** the language's syntax, and it **ignores `NodeId`** so the M0.1 golden output is
unchanged by the M0.3 additive change.

## 2. Node identity — `NodeId` (M0.3)

### Contract (approved, Option A)

- `NodeId(u32)` is **identity**; `Span` is **location**. A span is never used as node identity.
- Assigned **deterministically by the parser** (a monotonic counter), **unique within one
  compilation of one source**, and consistent across the phases that consume that AST.
- **Not** stable across compilations, source edits, or language versions; never persisted.
- A `Name` expression shares its inner `Ident`'s id (it does not consume a second id), so the use
  site and the expression have one identity.
- **Overflow is controlled by construction:** the node count is bounded by the token count, itself
  bounded by the `u32` byte-offset span invariant (source < 4 GiB), so the counter cannot overflow;
  the guard is an unreachable `checked_add`, never a silent wrap.

## 3. Semantic analysis (`pura-sema`)

Three passes over the AST (so forward references to functions work):

1. **Collect function signatures** → `FuncId` per function; reserved native names rejected (`E0022`). A generic
   function's parameter and return types are resolved into open type expressions; the bound obligations of the
   generic applications they contain (`Set<K>` needs `K: Hashable`) are validated right after every signature is
   collected, before any body is checked, so a signature that violates a declared bound is `E0031` whether or not the
   function is called. The same validation runs, earlier, for record fields and enum payloads once every
   declaration's members are resolved, and a last time at the end of the analysis, so a recorded obligation is never
   left unvalidated.
2. **Collect top-level consts** (source order) → `SymbolId` per global const; constant-expression
   check.
3. **Check function bodies** → lexical scopes, local inference, mutability, control-flow return
   checking, unreachable-code warning. Then the entry-point check (exactly one `fn main()`).

During these passes the analyzer **builds the `SemanticModel`**. See [type-system.md](type-system.md)
for the typing rules; this document covers the output contract.

## 4. The SemanticModel (semantic output contract)

### Purpose (NORMATIVE, MILESTONE_0 §12)

The model is the **sema → bytecode-compiler contract**: the compiler walks the ordered AST and
*looks up* per-node facts here, so it never re-resolves names, types, symbols, or calls. **Register
allocation is the compiler's responsibility, not the model's.**

### Strongly-typed identities (newtypes)

`NodeId` (AST), `SymbolId`, `FuncId`, `NativeId`, `ScopeId` — distinct newtypes, each valid only
within one analysis.

### Contents

| Table | Keyed by | Value | Meaning |
|-------|----------|-------|---------|
| `expr_types` | `NodeId` | `Ty` | type of each expression |
| `uses` | `NodeId` | `SymbolId` | a name use / assignment target → its symbol |
| `calls` | `NodeId` | `Callable::Func\|Native` | a call (and its callee ident) → target |
| `decls` | `NodeId` | `SymbolId` | a declaring ident → the symbol it introduces |
| `func_decls` | `NodeId` | `FuncId` | a function-name ident → the function |
| `symbols` | `SymbolId` (Vec) | `SymbolInfo` | name, type, kind, scope, decl node/span |
| `functions` | `FuncId` (Vec) | `FuncInfo` | name, params, ret, decl span |
| `natives` | `NativeId` (Vec) | `NativeInfo` | native identity (catalog seed, RFC-0019) |
| `scopes` | `ScopeId` (Vec) | `ScopeInfo` | scope tree (`ScopeId(0)` = global) |

`SymbolInfo` carries `kind: SymbolKind` (`Let/Var/Const/Param`) — i.e. mutability and nature — and
`scope: ScopeId`.

For the built-in collections the model also records, by node, the resolved **collection operation** of each member
call, associated-function path and `weak(…)` call (`coll_op`: a native of the catalog, `Len`, `Upgrade`, `MakeWeak`,
`New` or `Of`), and the **iteration** of each `for` statement (`for_loop`: the kind — elements, enumerate, keys,
values or entries — and whether the iterable is a view call whose receiver is the collection). Natives are
identified by their `pura_natives::Native` key: `native_catalog()` is the catalog the program was analysed against
and `native_index(native)` the index a native call instruction carries in it (`None` when that catalog lacks the
native); `coll_parts(ty)` gives the constructor and type arguments of a collection or weak type. `break`/`continue` are accepted only inside a `while` or `for` body
of the same function or closure, and never leave a `defer` body.

### Determinism (point 8)

The ordered tables (`symbols`, `functions`, `natives`, `scopes`) are `Vec`s indexed by their id, so
any iteration over them is deterministic. The lookup tables are `HashMap`s **queried by key only**;
they are never iterated to drive code generation, so hash-map iteration order cannot influence
bytecode.

### Validity (point 9)

```
analyze(program) -> Analysis { diagnostics, model: Option<SemanticModel> }
```

The `model` is `Some` **only when there are no errors**, so a partial/invalid model cannot be
consumed. A non-blocking **warning** (e.g. `E0019` unreachable code) does **not** suppress the model.

### Native identity

Native functions (M0: `print`) are identified by `NativeId` from a single catalog (`native_builtin`,
the RFC-0019 seed). A call resolves to `Callable::Func` or `Callable::Native`; the compiler lowers a
native call through the generic native-call path (M0.4), never a `print`-specific opcode.

## 5. Invariants

- Identity (`NodeId`/`SymbolId`/…) and location (`Span`) are separate axes.
- Every expression has a recorded type; every name use resolves to a symbol; every call resolves to
  a callable (verified by the `model_is_complete_for_lowering` test).
- Shadowed names get distinct `SymbolId`s in distinct `ScopeId`s.
- The model exists iff analysis is error-free.

### 5.1 `Name`/`Ident` shared identity is intentional, unambiguous, collision-free

A `Name` expression and its inner `Ident` are **one logical node**, so they deliberately share one
`NodeId` (the `Name` does not allocate a second id). This is an identity, not a coincidence: a name
use *is* an expression that also resolves to a symbol. There is **no collision**, because the model
tables answer different, orthogonal questions and their key **domains are disjoint**:

- `expr_types[id]` — "type of the expression at `id`" (includes the shared `Name` id).
- `uses[id]` — "symbol a **value** use at `id` resolves to" (bare `Name` idents, assignment targets).
- `calls[id]` — "callable a call (or its callee ident) at `id` resolves to".
- `decls[id]` / `func_decls[id]` — "symbol / function **declared** at `id`".

Invariant (checked by `node_id_domains_are_disjoint`): the key sets of `uses`, `calls`,
`func_decls`, and `decls` are pairwise disjoint — a node is never simultaneously a value use and a
call, a declaration and a use, etc. The only intentional overlap is across the orthogonal pair
`expr_types` × {`uses`|`calls`}: a `Name` node is both typed and resolved, a call node is both typed
and has a target. The parser allocates every `Ident` and `Expr` id exactly once (a call's callee
ident and the call expression itself get distinct ids), so within any single table no id repeats.

## 6. Evolution (not implemented now)

The model is intentionally **not** a full HIR. `FuncId`/`SymbolId` leave room for future
package+module+declaration-qualified identity (I17) without implementing modules or a package
manager. A later HIR, if ever justified, can be layered on; it is not anticipated here.

## 7. Testing

`pura-sema` unit tests cover: `NodeId` uniqueness and determinism, span preservation, shadowing,
name resolution, expression types, forward references, recursion, Pura-vs-native call distinction,
completeness for lowering, invalid-program-yields-no-model, and warning-only-still-yields-model.
Implementation-independent fixtures live in `conformance/sema/` (`OK/WARN/ERR`).

## Closures

A closure literal is the expression `Expr::Closure` (optional own name, parameters, optional return type, body).
Analysis keeps a stack of the literals whose bodies are being checked, each with the index of its first scope: a
reference to a local binding declared below that index is a **capture**, recorded — in first-use order — by every
literal between the use and the binding, so a nested literal captures through its parents. Local constants and
top-level items are never captured. For each literal the model records a `ClosureInfo`: the captured bindings
(capture-slot order), the binding of its own name, its parameter and return types, its function type, and the
places where its value escapes (returned, stored in a record or enum, passed as an argument), for later analyses.
Three limits are checked before the guarded work: captures per closure (256), lexical nesting (64, checked before
the body is entered) and the aggregate capture-analysis work of a compilation (2^20 units: `1 + b` per name
resolved inside a closure body, `b` being the boundaries crossed, plus 1 per capture recorded); each is `E0033`.

## References

`MILESTONE_0.md` §2/§5/§12, RFC-0001, RFC-0003, RFC-0019, `docs/known-limitations.md`.
