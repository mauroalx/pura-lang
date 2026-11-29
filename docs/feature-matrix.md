# Feature Matrix

> The real, versioned state of implementation. **Specified does not mean implemented; implemented does
> not mean conformant; conformant does not mean stable.** Overall project maturity is **EXPERIMENTAL**.
> No arbitrary completion percentages are used.

**Dimensions:** Implementation (`NOT_STARTED` · `IN_PROGRESS` · `PARTIAL` · `IMPLEMENTED`) · Maturity
(`EXPERIMENTAL` · `PREVIEW` · `STABLE`) · Planning (`PLANNED` · `DEFERRED` · `OUT_OF_SCOPE`).

> **Alpha architecture status (2026-11-29).** The Alpha **architecture is ratified and adopted** (ADR-0024;
> [architecture/ALPHA_NORMATIVE_BASELINE.md](architecture/ALPHA_NORMATIVE_BASELINE.md) and the RFCs' "Alpha subset"
> sections). This changes **Spec** status only — **adopted is not implemented.** Every Alpha-feature row below remains
> **`NOT_STARTED`**; the first implementation batch (A1: records, enums, generics with direct generic execution) has
> **not begun**. Owning RFCs remain **Draft** overall even where an Alpha subset is adopted.

| Feature | Subsystem | Spec | Implementation | Maturity | Notes |
|---|---|---|---|---|---|
| Base grammar / syntax (M0 subset) | Language Core | RFC-0001 | PARTIAL | EXPERIMENTAL | lexer + parser + AST; implementation-independent conformance fixtures |
| Type system (local inference, M0 subset) | Language Core | RFC-0003 | PARTIAL | EXPERIMENTAL | name resolution + local inference + type/mutability/return checks; diagnostics `semantic:E0001`–`E0022` |
| Bytecode model + compiler | Language Core/Runtime | RFC-0002 | PARTIAL | EXPERIMENTAL | ISA, constant pool, encode/decode, verifier, constant evaluation, lowering, register allocation, source mapping |
| Bytecode VM (execution) | Runtime | RFC-0002 | PARTIAL | EXPERIMENTAL | register VM executes the M0 subset; no public path to run unverified bytecode; verified ≠ sandbox |
| CLI (`pura run`) | Toolchain | MILESTONE_0 | PARTIAL | EXPERIMENTAL | full pipeline + VM; stdout/stderr; exit codes; source-mapped diagnostics |
| `print` built-in | Runtime/Native | RFC-0019 | PARTIAL | EXPERIMENTAL | variadic; space-separated; deterministic float formatting |
| Memory management — local reference counting | Runtime | RFC-0004 | PARTIAL | EXPERIMENTAL | M0 uses local (non-atomic) reference counting for runtime values/strings; **the full memory model (cycle handling, worker isolation) is NOT_STARTED / PLANNED** |
| Object model (records/classes) | Language Core | RFC-0005 | NOT_STARTED | — | PLANNED (Alpha-foundational subset: records/enums/composite types) |
| Modules & resolution | Language Core | RFC-0007 | NOT_STARTED | — | PLANNED (Alpha) |
| Generics (minimal subset) | Language Core | RFC-0003 | NOT_STARTED | — | PLANNED (Alpha-required direction) |
| Collections & iterators | Standard Library | RFC-0009 | NOT_STARTED | — | PLANNED (Alpha) |
| Error model (public `Result` + propagation) | Language Core | RFC-0013 | NOT_STARTED | — | PLANNED (folded into Alpha) |
| Resource lifecycle (`using`/`defer`) | Runtime | RFC-0011 | NOT_STARTED | — | PLANNED (Alpha) |
| Standard library (io/strings/math/fs) | Standard Library | RFC-0009/0010 | NOT_STARTED | — | PLANNED (Alpha/Beta) |
| Serialization (JSON/TOML/CSV/encodings) | Standard Library | RFC-0014 | NOT_STARTED | — | PLANNED (Beta) |
| Reactivity (`std.reactive`) | Runtime/SDK | RFC-0012 | NOT_STARTED | — | PLANNED (Beta; backend-independent) |
| Concurrency (structured, workers) | Runtime | RFC-0006 | NOT_STARTED | — | PLANNED (Beta) |
| Persistence (SQLite) | Standard Library | RFC-0008 | NOT_STARTED | — | PLANNED (Beta) |
| Desktop SDK (GTK4) | Desktop SDK | RFC-0016 | NOT_STARTED | — | PLANNED (Beta) |
| Distribution/packaging | Toolchain | RFC-0017 | NOT_STARTED | — | PLANNED (Beta) |
| Package management | Ecosystem | RFC-0018 | NOT_STARTED | — | PLANNED (post-Beta) |
| Essential hashing + CSPRNG | Standard Library | (future RFC) | NOT_STARTED | — | PLANNED (Beta direction; reuse-first) |
| Advanced cryptography | Standard Library | (future RFC) | NOT_STARTED | — | DEFERRED (post-Beta; reuse-first, no custom cryptography; stdlib-vs-package placement unresolved) |

**Conformance.** Implemented M0 features are validated by the implementation-independent conformance
suite and are **conformant for the M0 subset**, with the documented gaps in
[known-limitations.md](known-limitations.md); see [conformance.md](conformance.md) for the conformance
levels (Conformant / Partially conformant / Approved limitation / Out of scope). See
[known-limitations.md](known-limitations.md) for the limitations of what *is* implemented.
