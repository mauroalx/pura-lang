# Known Limitations

> A versioned, public record of the limitations of what is **currently implemented** (Milestone 0).
> Known limitations **never** justify violating mandatory safety, memory-integrity, or isolation
> invariants. Active limitations are listed with a stable `KL-NNNN` id. Resolved items are kept for
> historical accuracy.

| KL | Title | Subsystem | Severity | State |
|----|-------|-----------|----------|-------|
| KL-0001 | **ASCII-only identifiers in M0.** Unicode is allowed in string literals and comments; Unicode identifiers are a future evolution. Non-ASCII identifiers emit `lexical:L0001`. | Lexer | Low | Active (M0) |
| KL-0002 | **No implicit `Int`↔`Float` conversion.** Mixed arithmetic is an error (`semantic:E0016`) — no silent coercion. Explicit conversions are planned. | Semantics | Medium | Active (M0) |
| KL-0003 | **`const` references are order-dependent.** A `const` may reference only a `const` declared earlier in source order (functions do have forward reference). | Semantics | Low | Active (M0) |
| KL-0004 | **Resolved (M0.4):** real native binding is implemented. The VM dispatches natives through a `NativeHost` registry (single source of truth, consistent with the verifier's native contracts); `print` is served through it. Native names remain reserved. The native catalog is the seed for future native integration (RFC-0019). | Native | Low | Resolved (M0.4) |
| KL-0005 | **Return analysis is not flow-sensitive.** `while`/`if`-without-`else` do not count as guaranteed return (conservative), so a redundant `return` may be required (`semantic:E0018`). | Semantics | Low | Active (M0) |
| KL-0006 | **Resolved (A2, in progress):** a top-level function name in value position is its function value, callable through `fn(…) -> R` types ([language-reference.md](language-reference.md) §13). Previously it did not resolve (`semantic:E0006`). Native functions are still not values (KL-A2-03). | Semantics | Low | Resolved |
| KL-A2-01 | **Closures capture immutable bindings only.** Closure literals capturing `let` bindings and parameters are available; capturing a `var` binding and closure literals inside generic functions are rejected (`semantic:E0031`) until they are implemented. `|x|` remains a lexical error (`lexical:L0005`). The bytecode format carries cells and the cell instructions, but the verifier rejects them (`Unsupported`), as it does generic closure bodies. | Semantics | Medium | Active (A2, in progress) |
| KL-A2-02 | **No function types over type parameters yet.** A function type that mentions a type parameter (`fn(T) -> T` in a generic declaration or body), a generic function value whose type arguments mention a type parameter, and a generic function value without explicit type arguments are rejected (`semantic:E0031`). Closed function types work everywhere, including as type arguments (`Box<fn(Int) -> Int>`). | Semantics | Medium | Active (A2, in progress) |
| KL-A2-03 | **Native functions are not values.** `print` in value position does not resolve (`semantic:E0006`); natives are called directly. | Semantics | Low | Active (by design, revisitable) |
| KL-A2-04 | **Resolved (A2, in progress):** very long left-associative chains — binary operators (`1 + 1 + …`), field accesses (`r.a.b.…`) and `else if` chains — previously exhausted the native stack during parsing, analysis, lowering or destruction, because their length is bounded by no syntax-depth level. Every stage now follows these chains with loops, so the native stack no longer limits their length; the compiler and the verifier still limit the work they cause, which is not a fixed bound on memory (KL-A2-05). | Frontend | — | Resolved |
| KL-A2-05 | **Long expressions and long assignment paths are bounded by register and verifier budgets.** Every binary operator and field access in an expression holds a register of its own, so one expression has at most about 2,000 operands before the frame limit (4,096 registers) rejects the program at load time. An assignment through a field path (`r.a.b.c = v`) reloads each prefix of the path, so its code grows quadratically with the path length: a path of a few hundred links can exceed the verifier's work budget, and a path of about 2,900 links exceeds the limit of 4,194,304 instructions per program. That limit is enforced while the code is generated, so such a program is rejected (`semantic:E0026`) before more code is produced. The limit counts instructions, not bytes: the code produced up to it can still use a few hundred megabytes, depending on its operands. It also does not bound the work that precedes code generation: each field access resolves the field by searching the record's fields, so compile time grows with the record's width times the number of accesses (a program of about 1.4 MB that accesses a 16,000-field record compiles in seconds rather than milliseconds). The verifier's analysis memory grows with its work budget: at the default budget, a rejected module can use on the order of 1.5 GB before the controlled rejection. | Compiler / Bytecode verifier | Medium | Active (under evaluation) |
| KL-0009 | **Naive register allocation.** Frame-relative, without liveness-based reuse (locals freed at block exit). Correct and sufficient for M0; aggressive reuse is a future optimization. | Compiler | Low | Active (optimization) |
| KL-0010 | **Call-argument limit = 65535** (bytecode calling convention). More than that is rejected with a controlled diagnostic (`semantic:E0026`), never silently truncated. Unreachable in practice in M0. | Compiler | Low | Active (guard) |
| KL-0011 | **Resolved (M0 homologation):** configurable load/resource limits were implemented at the decoder, verifier, and VM layers, and their default thresholds were **ratified as provisional for the M0 scope** (configurable; revisable for future milestones). Decoding remains O(input size) and never overflows/allocates from untrusted counts; the limits now bound total load/verification/execution work. | Compiler/Runtime | Low | Resolved (defaults provisional, M0 scope) |
| KL-0013 | **Partial static type checking in the verifier.** The verifier guarantees definite register initialization and rejects statically-known type mismatches, but the M0 bytecode format carries no signatures, so parameter/return types become VM obligations (checked at the point of use). No gap permits unsafe interpretation. Strengthening this requires a future format revision; re-evaluation is mandatory before any supported loading of external bytecode. | Runtime/Compiler | Low | Active |
| KL-0014 | **Type-contract conformance is not guaranteed for tampered/hand-built bytecode.** The VM unconditionally guarantees **memory and operational safety** (every *typed* operation checks the value tag → controlled `TypeError`; never undefined behavior). However, type-agnostic operations (`Move`/`Return`/`print`) transport any value without a type check, so in a *tampered* module an incompatible value consumed only by them is observable without a `TypeError`. **This never happens for compiler-produced modules.** It follows from the signatureless M0 format (see KL-0013). The runtime is **not** a sandbox. | Runtime (VM) | Low | Active |
| KL-0007 | Resolved: `print` is variadic (ratified). Residual output-formatting contract is implemented in the VM milestone. | Native | — | Resolved |
| KL-0008 | Resolved: unreachable code (`semantic:E0019`) is a non-blocking warning. | Semantics | — | Resolved |
| KL-0012 | Resolved: the encoder is fallible — representability overflow yields a controlled error, never truncation/panic/partial artifact. | Compiler | — | Resolved |
| KL-A1-01 | **No generics / type parameters on records or enums**. Composite declarations are monomorphic in A1.1/A1.2; generics are a later Alpha direction. | Language Core | Medium | Active (A1.1/A1.2); superseded by A1.3 generics (see KL-A1-06) |
| KL-A1-02 | **No recursive composite types.** A record/enum reaching itself through value-typed fields/payloads (directly or indirectly) is rejected (`semantic:E0024`); a finite representation needs an indirection/memory contract introduced later. With A1.3 generics this includes generic definitions (also uninstantiated ones) and references through type arguments. | Language Core | Medium | Active (A1.1/A1.2) |
| KL-A1-03 | **Records use named construction only** (`Type { field: value, … }`) — no positional record literals. | Language Core | Low | Active (A1.1/A1.2) |
| KL-A1-04 | **`match` features deferred:** guard clauses, or-patterns, range patterns, `@`-bindings, named-field (record) destructuring, and binding-mutability modifiers are not in A1.2. Supported: variant/literal/binding/wildcard patterns with nested sub-patterns, payload-aware fail-closed exhaustiveness, first-match. | Language Core | Low | Active (A1.1/A1.2) |
| KL-A1-06 | **Generics — current boundaries** (A1.3). Generic records, enums and functions compile and run, with these limits: `match` on a generic enum is supported on concrete instances only (matching an open application such as `Opt<T>` inside a generic function is rejected, `semantic:E0030`); a nullary generic variant needs explicit type arguments (`Opt::<Int>::None`); a generic function's type arguments are inferred only from arguments passed for parameters declared as a bare type parameter (`x: T`), so a parameter such as `p: Pair<A, B>` needs the turbofish (`semantic:E0031`); a generic entry point (`fn main<T>()`) is refused at run time (`UnsupportedGenerics`); expanding generic recursion (e.g. `f<T>` calling `f::<Box<T>>`) is rejected at bytecode verification, by a conservative check that may also reject some programs that would terminate; bound checking derives a nested open application's capabilities compositionally from its arguments' bounds (e.g. `Key<Box<U>>` with `U: Hashable` satisfies `Key<T: Hashable>`). Limits: 16 type parameters per declaration, application depth 32 (a configured decoder/verifier depth above 256 is rejected; supported minimum thread stack 2 MiB), 4,096 distinct instances of generic definitions, 65,536 type-expression nodes counted after expansion (checked at compile time and when bytecode is loaded), plus the aggregate verifier and runtime budgets. No generic methods/classes, default type arguments, higher-kinded types or hashing surface. | Language Core / Runtime (VM) | Medium | Active (A1.3) |
| KL-A1-05 | **No composite hashing surface.** Structural equality (`==`/`!=`) is implemented (A1.2); hashing of composites is not yet exposed (no map/set types in Alpha). Equality is resource-bounded — an extreme comparison fails with a controlled runtime error, never host exhaustion. | Language Core/Runtime | Low | Active (A1.1/A1.2) |

**Not a sandbox.** See [architecture/security-model.md](architecture/security-model.md) for the full
discussion of KL-0013/KL-0014 and the runtime's security boundaries.

## Adopted Alpha architecture — documented limitations (not yet implemented)

> These are **limitations of the adopted Alpha architecture** (ADR-0024), recorded for transparency ahead of
> implementation. They are **not** implemented behavior yet; they describe the contracts the Alpha will carry. They do
> **not** change the Milestone 0 results above.

- **Strong reference cycles are not reclaimed** by reference counting alone or by removing context roots — they remain
  a documented limitation until an explicit weak edge breaks the cycle or a future (conditionally deferred) cycle
  collector is activated. There is **no universal leak-freedom guarantee.** Cycle policy is re-evaluated at Alpha
  homologation and before any reactive Beta implementation. (RFC-0004 §Alpha subset.)
- **No bounded reference-counting destruction latency.** Releasing the last reference may cascade destruction through
  the owned subgraph; deep-graph destruction is cascade-safe (does not exhaust the native stack) but latency is not
  bounded. (RFC-0004 §Alpha subset.)
- **Structural equality on cyclic graphs fails controllably.** The Alpha does not provide co-inductive equality; `==`
  on a cyclic structure is a controlled failure consistent with its `Bool` signature, never a wrong result. (See the
  type-system and memory-model Alpha subsets.)
- **Historical M0 bytecode limitations preserved.** The Alpha verifier/call-boundary contract strengthens validation
  but does **not** retroactively change the M0 results (KL-0013/KL-0014, ADR-0023). The historical M0 format is
  signatureless (v1) and its records stand unchanged. External bytecode loading remains **separately gated** —
  that gate is **not** lifted by the type-contract closure below.
- **Type-contract gap (KL-0013/KL-0014) closed for the v2 Alpha pipeline — primitive subset.** The A1.0 foundations
  make function signatures **authoritative** in the bytecode (format v2; ADR-0025): the verifier types the parameter
  baseline and call results from the declared signatures and rejects statically-provable mismatches, and the VM
  enforces argument and return types at every call/return boundary (including the pass-through `identity(x) { return x }`
  case). An incompatible value can therefore no longer traverse `Move`/`Return` undetected, even in a hand-built or
  tampered v2 module. **Scope and caveats:** this covers the **primitive** type subset (`Int`/`Float`/`Bool`/`String`/
  `Unit`) only — composite types are not implemented; the v1 (M0) format is **rejected** by the Alpha pipeline, so the
  historical M0 records above remain the statement for v1; and this closure is **not** a sandbox and does **not**
  authorize external bytecode loading (which stays **separately gated**). Native arguments remain checked at the native
  boundary (variadic `print` accepts any printable value).
- **Deferred by milestone:** public FFI, package manager, Windows/macOS backends, the Desktop SDK, JIT/AOT. Delivery is
  Linux-first.
