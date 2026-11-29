# ADR-0020 — Ecosystem and package-management architecture (preparation)

- **Status:** Accepted (directional) — 2026-11-27. A **strategic/preparatory** decision: a package manager is
  **not** a Beta requirement; the architecture **must not prevent** its future evolution. Details in RFC-0018.
- **Origin:** ecosystem comparative research.

## Context

The third-party ecosystem will come after Beta, but compiler/runtime/module/toolchain/distribution decisions made
now could **make its future implementation impossible or difficult**.

## Decision (directional — contracts to preserve now)

1. **Separation of responsibilities:** modules ≠ manifest ≠ package identity ≠ resolver ≠ graph ≠ lockfile ≠
   store ≠ registry ≠ toolchain ≠ compiler ≠ runtime ≠ packaging. **The compiler does not depend on a remote
   registry; the runtime does not depend on a package manager** to run distributed apps.
2. **No implicit downloads** during compilation/execution; remote resolution only in an **explicit toolchain
   step**.
3. **`std` and official namespaces reserved**; external packages do **not** shadow official modules — reinforces
   RFC-0007/I12.
4. **Logical package identity** (origin/namespace/name/version/content), independent of physical location;
   **per-version type identity** (name ≠ identity) — reconcile with RFC-0003/0005/0007.
5. The **`pura.toml` manifest** evolves the RFC-0007 contract; **`pura.lock`** as a future contract. Distinct
   from the release manifest.
6. **Security:** **no arbitrary install scripts by default**; integrity ≠ trust.
7. **Resolver:** when it exists, evaluate a **mature implementation** (PubGrub/MVS, Reuse First) — do **not**
   build a complex one in-house.

## Consequences

- RFC-0007 (modules) and RFC-0017 (distribution) must **preserve** these contracts (no CWD as identity;
  deterministic resolution; read-only × writable resources).
- No registry/PM/resolver infrastructure implemented during Zero Code.

## Alternatives rejected

Ignoring the ecosystem until post-Beta (risk of a deep architectural change later); copying an entire ecosystem
without evaluation.

## Maintainer complements (2026-11-27) — confirmed

This ADR establishes **extensibility contracts**, not an implementation obligation: (1) the compiler consumes a
**previously resolved dependency graph**, independent of the resolver; (2) the compiler/runtime **without** a
registry/remote services/publication infrastructure; (3) **no implicit downloads**; (4) preserve local projects,
offline builds, and self-contained apps; (5) **logical** package identity independent of physical path/cache;
(6) **reserved official namespaces**; (7) **nominal type identity** considers the full **package+module+
declaration** identity; (8) manifest/lockfile evolve via **versioned schemas**; (9) **no install scripts by
default**; (10) **no public FFI** for purely-Pura-Lang libraries; (11) the VM's internal native infrastructure
(the internal native integration, RFC-0019) is **not** a public extension API; (12) **no PM dependency on the
critical path** of the first milestone, Alpha, or Beta.

## Dependencies

Informs RFC-0018 (package management), RFC-0007 (modules), RFC-0017 (distribution), the supply chain, ADR-0019
(Reuse First). **Progressive: nothing mandatory for Beta.** Key contract: **ResolvedDependencyGraph** (Invariant
I17) — the compiler depends on it, not on the PM implementation.
