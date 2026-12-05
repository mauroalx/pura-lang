# CHANGELOG — Pura-Lang

> Changes actually made between versions. Follows "Keep a Changelog" + SemVer (ADR-0017).
> Phase 0 (Zero Code): **no releases** — specification only. Decisions and research live in
> `docs/adr`, `docs/rfcs`.

## [Unreleased]

### Changed (implementation candidate — branch `feat/alpha-a1-generics`, not yet merged)

- **`Unit` is `Equatable`.** Two `Unit` values compare equal (e.g. the results of two `Unit` functions:
  `==` is `true`, `!=` is `false`); operand evaluation order and side effects are preserved. (There is no `()`
  literal expression.) Direct, generic (a parameter bounded `Equatable`), and structural equality
  (a `Unit` field/payload) are now consistent. `Unit` remains **not** `Hashable` and **not** `Comparable`.
  (Normative: RFC-0003 "Equality and hashing".)
- **Bytecode verifier: generic (v4) modules are verified.** Generic type definitions and functions,
  open type expressions, the module instance table, `TypeRef::Open` constructions, call type arguments and
  `ValueEq`/`ValueCmp` are now checked instead of being rejected outright: bound entailment on every type
  application, a growth check against unbounded instantiation, a frozen canonical instance universe built
  from explicit roots, and a single verification of each generic function body with its type parameters
  abstract. All of it is bounded by aggregate budgets. The native contract (`NativeSig`) gained
  `arg_caps`, the capabilities an abstract-typed argument must provide.
- **VM: generic bytecode executes.** Each activation carries its own type environment, resolved by its
  caller. Open constructions, generic calls and generic return checks resolve types by **lookup only** in the
  verifier's frozen instance universe, which the `Verified` witness now carries
  (`frozen_instances`/`type_resolver`; `TypeResolver::lookup`). A miss is the controlled `InstanceNotFound`.
  Each resolution site is bounded by the new `Limits::max_resolve_work` (`ResolveLimitExceeded`), and its
  work is also charged to the step budget.
  - `ValueEq` executes through the structural-equality engine (IEEE `NaN != NaN`).
  - `ValueCmp` orders `Int` (signed), `Float` (IEEE: an ordered comparison with `NaN` is false) and `String`
    (by Unicode scalar value).
  - A generic entry point is refused (`UnsupportedGenerics`).
- **Compiler: generic source code compiles end to end.**
  - The lowering emits generic record/enum definitions (with their parameter bounds), the concrete
    instances resolved by semantic analysis (in interning order, after the non-generic definitions), and each
    generic function **once**, as a shared body with its bounds and open signature.
  - A generic call carries its resolved type arguments; a construction of an open generic type uses the
    function's open-type table.
  - `==`/`!=` on a type parameter or open application lowers to `ValueEq`, and ordering on a type parameter
    to `ValueCmp`.
  - Generic records, enums (including matching on concrete instances), functions, bounds and inferred or
    explicit type arguments now run from source.
  - Expanding generic recursion is rejected at verification.

- **Resource limits and accounting.**
  - The distinct-instantiation budget (L3, default 4,096) counts instances of **generic** definitions only;
    programs with more than 4,096 non-generic records/enums compile, verify and run again.
  - The configured application-depth limit (L4, default 32) of `DecodeLimits`/`VerifyLimits` may not exceed
    `MAX_SUPPORTED_INSTANTIATION_DEPTH` (256); a larger value is rejected with `UnsupportedLimit` before any
    work (supported minimum thread stack 2 MiB).
  - Comparisons charge their work to the step budget: a `StrEq`/`ValueCmp`/`ValueEq`/`CompositeEq` of `U`
    work units costs `max(1, ceil(U / 64))` steps.
  - `DecodeLimits::max_params` is enforced again on the signature arity.
- **Fixed.**
  - Deeply nested type applications (in a signature or a turbofish) no longer overflow the parser's stack;
    over-deep nesting is the controlled `syntax:S0007`.
  - Ordering on `String` (`<`, `<=`, `>`, `>=`) outside generic code compiled to an internal error; it now
    lowers to `ValueCmp` (lexicographic by Unicode scalar value).
  - The decoder reports a type parameter inside a closed instance entry as `OpenInstance`.
  - Lowering could expand a type that the semantic model shares (for example `dup(dup(…dup(1)…))` with
    `dup<T>(x: T) -> Pair<T, T>`) into a tree of about 2^n nodes before any limit applied, exhausting memory
    on small programs. Each type expression's expanded size is now computed without building it and charged
    against the type-expression node budget (65,536) first; such programs get `semantic:E0031`.
  - Calls and returns of non-generic functions re-resolved their closed parameter and return types on every
    execution, work proportional to the signature size that the step budget did not count. The VM now checks
    them against the signature verification resolved once (`Verified::closed_signature`).
  - The decoder applies the application-depth limit to instance-table entries built through references, as the
    verifier does.
  - A function without type parameters was accepted with a non-empty open-type table, which the format does not
    allow. The decoder and the verifier now reject it (`OpenTableInNonGeneric`).
  - Type arguments on a name that does not exist (`Nope::<Int> { … }`, `Nope::<Int>::V(…)`, `nope::<Int>(…)`) were
    reported as "not generic and takes no type arguments", as if the type or function existed; they now get the
    unknown-record, unknown-enum or not-callable diagnostic. Existing non-generic names keep the "not generic"
    diagnostic.
  - The language reference said type arguments are inferred from the arguments in general; a generic function
    infers them only from parameters declared as a bare type parameter, and the reference and known limitations now
    say so.
  - A generic record or enum whose definition refers to itself (directly, indirectly or through a type
    argument) was accepted by semantic analysis when never instantiated and then rejected only by bytecode
    verification as a cyclic type definition; semantic analysis now rejects it at the declaration
    (`semantic:E0024`), the same rule the verifier applies. A non-generic definition referring to itself through
    a generic instance (e.g. `record Node { b: Box<Node> }`) is reported the same way.
- **Fuzzing (development only).** A new `exec` target; a deterministic generator for the format-v4 seed corpus
  (`crates/pura-cli/examples/fuzz_seeds`, manifest `fuzz/seeds/v4-corpus.sha256`).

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
