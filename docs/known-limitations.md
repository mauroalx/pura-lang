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
| KL-0006 | **Functions are not first-class values in M0.** A function name is valid only in call position; in value position it does not resolve (`semantic:E0006`). | Semantics | Low | Active (M0) |
| KL-0009 | **Naive register allocation.** Frame-relative, without liveness-based reuse (locals freed at block exit). Correct and sufficient for M0; aggressive reuse is a future optimization. | Compiler | Low | Active (optimization) |
| KL-0010 | **Call-argument limit = 65535** (bytecode calling convention). More than that is rejected with a controlled diagnostic (`semantic:E0026`), never silently truncated. Unreachable in practice in M0. | Compiler | Low | Active (guard) |
| KL-0011 | **Resolved (M0 homologation):** configurable load/resource limits were implemented at the decoder, verifier, and VM layers, and their default thresholds were **ratified as provisional for the M0 scope** (configurable; revisable for future milestones). Decoding remains O(input size) and never overflows/allocates from untrusted counts; the limits now bound total load/verification/execution work. | Compiler/Runtime | Low | Resolved (defaults provisional, M0 scope) |
| KL-0013 | **Partial static type checking in the verifier.** The verifier guarantees definite register initialization and rejects statically-known type mismatches, but the M0 bytecode format carries no signatures, so parameter/return types become VM obligations (checked at the point of use). No gap permits unsafe interpretation. Strengthening this requires a future format revision; re-evaluation is mandatory before any supported loading of external bytecode. | Runtime/Compiler | Low | Active |
| KL-0014 | **Type-contract conformance is not guaranteed for tampered/hand-built bytecode.** The VM unconditionally guarantees **memory and operational safety** (every *typed* operation checks the value tag → controlled `TypeError`; never undefined behavior). However, type-agnostic operations (`Move`/`Return`/`print`) transport any value without a type check, so in a *tampered* module an incompatible value consumed only by them is observable without a `TypeError`. **This never happens for compiler-produced modules.** It follows from the signatureless M0 format (see KL-0013). The runtime is **not** a sandbox. | Runtime (VM) | Low | Active |
| KL-0007 | Resolved: `print` is variadic (ratified). Residual output-formatting contract is implemented in the VM milestone. | Native | — | Resolved |
| KL-0008 | Resolved: unreachable code (`semantic:E0019`) is a non-blocking warning. | Semantics | — | Resolved |
| KL-0012 | Resolved: the encoder is fallible — representability overflow yields a controlled error, never truncation/panic/partial artifact. | Compiler | — | Resolved |

**Not a sandbox.** See [architecture/security-model.md](architecture/security-model.md) for the full
discussion of KL-0013/KL-0014 and the runtime's security boundaries.
