# Feature Matrix

> The real, versioned state of implementation. **Specified does not mean implemented; implemented does
> not mean conformant; conformant does not mean stable.** Overall project maturity is **EXPERIMENTAL**.
> No arbitrary completion percentages are used.

**Dimensions:** Implementation (`NOT_STARTED` · `IN_PROGRESS` · `PARTIAL` · `IMPLEMENTED`) · Maturity
(`EXPERIMENTAL` · `PREVIEW` · `STABLE`) · Planning (`PLANNED` · `DEFERRED` · `OUT_OF_SCOPE`).

> **Alpha architecture status (2026-11-29).** The Alpha **architecture is ratified and adopted** (ADR-0024;
> [architecture/ALPHA_NORMATIVE_BASELINE.md](architecture/ALPHA_NORMATIVE_BASELINE.md) and the RFCs' "Alpha subset"
> sections). This changes **Spec** status only — **adopted is not implemented.** Owning RFCs remain **Draft** overall
> even where an Alpha subset is adopted.
>
> **A1.0 Foundations status (2026-11-29).** The first Alpha batch is the **A1.0 Foundations** — *internal* runtime and
> compiler foundations, **not** public language features. These are implemented and tested as an **implementation
> candidate under review** (not yet merged): semantic identity, **bytecode format v2 with authoritative function
> signatures** (ADR-0025), a **signature-aware verifier** and **VM call/return boundary enforcement** (closing the
> primitive-subset type-contract gap, KL-0013/KL-0014, for the v2 pipeline), a **compilation-wide diagnostic budget**,
> and resource-limit accounting. The public **Alpha *features*** below (records, enums, generics, modules, collections,
> error model, `using`/`defer`, stdlib, …) remain **`NOT_STARTED`**: the foundations do **not** implement them.
>
> **A1.1 + A1.2 Composite Types status (2026-11-30).** The next Alpha batch — **records, enums, and pattern matching**
> (built on **bytecode v3**) — is implemented and tested as an **implementation candidate on branch
> `feat/alpha-a1-composite-types`** (CP1–CP6; **not yet merged** to `main`). This batch **does** deliver the first public
> composite language features (the row below), including surface **structural equality** (`CompositeEq`, A1.2/CP6).
> Generics, modules, collections, the error model, `using`/`defer`, and the stdlib remain **`NOT_STARTED`**.

| Feature | Subsystem | Spec | Implementation | Maturity | Notes |
|---|---|---|---|---|---|
| Base grammar / syntax (M0 subset) | Language Core | RFC-0001 | PARTIAL | EXPERIMENTAL | lexer + parser + AST; implementation-independent conformance fixtures |
| Type system (local inference, M0 subset) | Language Core | RFC-0003 | PARTIAL | EXPERIMENTAL | name resolution + local inference + type/mutability/return checks; diagnostics `semantic:E0001`–`E0022`. **A1.0 candidate (internal only):** the public source type `Ty` remains **primitive-only** (`Int`/`Float`/`Bool`/`String`/`Unit` + `Error`); the new **internal** identity layer (`TypeKey`, nominal + type-parameter + generic-instantiation identity, capability metadata, cross-table-safe scoped construction) supplies the extended representation for *future* composite types. **No public composite/generic type integration** — records/enums/generics are NOT_STARTED |
| Bytecode model + compiler | Language Core/Runtime | RFC-0002 | PARTIAL | EXPERIMENTAL | ISA, constant pool, encode/decode, verifier, constant evaluation, lowering, register allocation, source mapping. **A1.0 candidate:** format v2 with authoritative per-function signatures (ADR-0025); compiler lowers signatures from the semantic model; v1 rejected by the Alpha pipeline |
| Bytecode VM (execution) | Runtime | RFC-0002 | PARTIAL | EXPERIMENTAL | register VM executes the M0 subset; no public path to run unverified bytecode; verified ≠ sandbox. **A1.0 candidate:** argument/return type enforcement at the call boundary + `main() -> Unit` entry check (closes KL-0013/KL-0014 for the v2 primitive subset) |
| CLI (`pura run`) | Toolchain | MILESTONE_0 | PARTIAL | EXPERIMENTAL | full pipeline + VM; stdout/stderr; exit codes; source-mapped diagnostics |
| `print` built-in | Runtime/Native | RFC-0019 | PARTIAL | EXPERIMENTAL | variadic; space-separated; deterministic float formatting |
| Memory management — local reference counting | Runtime | RFC-0004 | PARTIAL | EXPERIMENTAL | M0 uses local (non-atomic) reference counting (`Rc<str>`) for runtime values/strings. **A1.0 candidate:** the internal heap-object memory foundation is implemented — local reference counting (`Rc`), **identity-based internal weak references** (upgrade while alive, expire after the last strong drop), and **cascade-safe deep-graph destruction** (an iterative teardown so a deep owned chain does not overflow the native stack). It is the internal substrate for future composite values (no public value variant or weak API yet). **Not** provided (documented): strong-cycle reclamation / cycle collector and bounded reclamation latency; **the full memory model (cycle policy, worker isolation) remains NOT_STARTED / PLANNED** |
| Composite types — records, enums, pattern matching | Language Core | RFC-0001/0003/0005 | IMPLEMENTED | EXPERIMENTAL | **A1.1/A1.2 candidate (branch `feat/alpha-a1-composite-types`; not yet merged).** Records (named construction, field access, `var`-rooted field mutation with copy-on-write), enums (positional typed payloads, `Name::Variant(args)`), `match` (variant/literal/binding/wildcard + nested, payload-aware fail-closed exhaustiveness, first-match), **structural equality** `==`/`!=` (nominal, IEEE `NaN`, resource-bounded — bytecode v3 `CompositeEq`), structural `print`. Rejected: generics (D-1), recursive composites (D-5). See [language-reference §11](language-reference.md). `.pr` conformance + internal tests. |
| Object model (classes) | Language Core | RFC-0005 | NOT_STARTED | — | PLANNED (Alpha). Records/enums are delivered above; **classes / identity semantics are not started** |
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
