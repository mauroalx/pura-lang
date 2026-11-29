# RFC-0018 — Package Management & Ecosystem

- **Identifier:** RFC-0018
- **Status:** Draft
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0020 (preparation); ADR-0019 (Reuse First)
- **Prerequisites:** RFC-0007 (modules), RFC-0017 (distribution), RFC-0003/0005 (types/objects)
- **Base:** ecosystem comparative research

## Maintainer review (2026-11-27) — direction approved, Draft

**Key contract (priority): `ResolvedDependencyGraph`**
- **(C)** The compiler consumes an **explicit, independent representation** of the resolved graph (package
  identities, relations, aliases, info for deterministic module resolution). **The compiler depends on this
  contract, not on the implementation of the package manager/registry/crate.** → **Invariant I17.** Formalize
  **only the necessary invariants** to avoid future incompatibilities (no complex abstraction for what does not
  yet exist).

**Namespaces and identity**
- **(C)** Individual packages + **organizational namespaces** (`charts`, `validation`, `@company/components`).
  Distinguish **publication name × logical identity × local alias × physical path**; aliases in the manifest (the
  import grammar does **not** depend on the registry's naming syntax). **`std` + official names reserved**; no
  silent shadowing. **Canonical ASCII** names initially (Unicode in descriptions/metadata). **Origin** is part of
  the identity (homonyms from distinct registries are **not** equivalent).
- **(C)** **Nominal type identity = resolved-package + module + declaration**; homonymous classes from different
  versions are **not** equivalent; interop via shared interfaces/authorized conversions. Reconcile with
  **RFC-0003/0005/0007**. Distinguish code identity × module instance × execution context; init/global state/
  isolation when multiple versions coexist; **single-instance** deps (native/graphics backend/global resources)
  may **reject** coexistence. **No** universal coexistence of native deps.

**Resolver — PubGrub (preliminary)**
- **(EI)** **PubGrub** preferred (flexibility/diagnostics/Rust/Reuse First), to be **evaluated** (maturity/
  license/maintenance/perf) before adoption; **MVS** remains a documented alternative (without supporting
  multiple algorithms). **Encapsulate behind internal contracts** independent of the crate. **Distinguish
  algorithm × policy** of resolution (locked/deprecated/pre-release versions/tie-breaking). PubGrub does **not**
  by itself solve coexistence/type identity/native deps (separate contracts).

**Storage, lockfile, security**
- **(C)** **Content-addressed store + per-project isolation**; logical identity for resolution, hashes for
  integrity/dedup; published packages **immutable** (local dev ones mutable); atomic install/concurrency/GC (do
  not remove in-use); a **package cache ≠ a compiled-artifact cache** (key: content+package+graph+compiler+
  bytecode+edition+platform+options+natives); hardlink/reflink/symlink optional (not mandatory); XDG.
- **(C)** A versioned **`pura.lock`** (identities/exact versions/origins/hashes/transitive graph; platform/
  optionals/config); cross-platform vs per-platform to be defined; inconsistent manifest×lock behavior; distinct
  resolve/restore/update/verify; **locked/offline** future; **a lockfile does not guarantee full
  reproducibility**; a library declares constraints, it does **not** impose its lockfile on the consumer.
- **(C)** **No install scripts by default**; **no silent fallback** between registries for private deps (explicit
  origin); verify integrity before the compiler; files/symlinks/paths/metadata = **untrusted**; checksum ≠
  authenticity ≠ provenance ≠ trust; **do not** promise a sandbox without a real mechanism.

**Integration and scope**
- **(C)** Imports **not** coupled to the registry/PubGrub; **no** implicit downloads; the runtime runs
  distributed apps **without** a package manager; external deps → packaging/license/SBOM/provenance; local
  libraries as source **without** a registry; **no public FFI** for purely-Pura-Lang libraries.
- **(scope)** A full PM/registry/shared cache/publication = **post-Beta**. Alpha: a minimal manifest + local
  deps. **No ecosystem infrastructure during Zero Code.** **Status: Draft.**

## Summary

Prepares the architecture for a future ecosystem (manifest, package identity, deterministic resolver, lockfile,
store, registry) **without** making it a Beta requirement. Preserves the contracts for future evolution, per
ADR-0020.

## Prior-coverage audit

**Already covered:** RFC-0007 (canonical/deterministic resolution, logical identity, minimal `pura.toml`,
cycles, non-shadowable stdlib); RFC-0017 (self-contained distribution, packaged resources); the release manifest
(distinct); supply chain / allowlist; ADR-0019 (Reuse First). **Gaps:** the dependency resolver; `pura.lock`;
package identity + namespaces + reservations; content-addressed store/cache; multiple versions × type identity;
the registry; publication governance.

## Goals (to formalize — C/EI/OF; progressive)

- **(C) Separation:** modules/manifest/identity/resolver/graph/lockfile/store/registry/toolchain/compiler/
  runtime/packaging. The compiler **without** a registry; the runtime **without** a package manager; **no
  implicit downloads**.
- **(C) The `pura.toml` manifest:** evolves the RFC-0007 contract (name/version/edition/min version/entrypoints/
  type/deps/dev-deps/optionals/resources/platforms/capabilities); versioned schema. Distinct from the package
  and release manifests.
- **(C) Identity:** logical (origin/namespace/name/version/content); **`std` reserved**; **per-version type
  identity** (name ≠ identity) reconciled with RFC-0003/0005/0007; multiple versions allowed/rejected with
  explicit rules.
- **(C) Versioning:** reconciled SemVer (ADR-0017); distinguish source/semantic/binary compat; SemVer alone does
  **not** guarantee compat.
- **(EI) Resolver:** deterministic; evaluate **PubGrub** (diagnostics, mature crate) **or MVS** (predictable) —
  do **not** build our own (Reuse First); diagnostics with the dependency chain.
- **(C) `pura.lock`:** a concrete/reproducible resolution (pin + hashes + origin + transitive + platforms +
  format version); distinct add/restore/update/recompute; CI with **locked** resolution.
- **(EI) Store:** per-project isolation + a **content cache** (pnpm-like) + XDG; integrity/concurrency/atomic
  writes/eviction/GC/offline/corruption.
- **(C) Module integration:** the compiler consumes an **explicit resolved graph**; deterministic imports; no
  global-directory resolution; declared direct deps.
- **(C) Security:** **no arbitrary install scripts by default**; typosquatting/dep-confusion/integrity≠trust;
  integrate with the supply-chain pipeline.

## Non-goals / scope

- **(X)** A registry/website/backend/auth/remote resolver/publication server during Zero Code. Nothing mandatory
  for Beta. Native extensions depend on the public FFI (distinct from the internal native integration, RFC-0019).

## Progressive implementation

First milestone: **no PM**; only the fundamental contracts. Alpha: a minimal manifest + logical identity + local
imports. Beta: local componentization, source libraries, declared local deps, deterministic resolution,
`pura.toml`. Post-Beta F1: a local PM + `pura.lock` + cache. F2: registries + publication. F3: private +
native extensions + pre-compiled.

## Dependencies · tests · acceptance

RFC-0007/0017/0003/0005; the supply-chain pipeline. Tests: deterministic resolution, conflicts, transitive
deps, cycles, multiple versions, type identity, lockfile integrity, cache, concurrency, offline, corrupted
packages, reserved namespaces, dependency confusion. Accepted when the **contracts to preserve** are formalized
(not the implementation). **Explicit approval required.**

## Open questions

1. **Resolver:** PubGrub vs MVS (diagnostics × predictability).
2. The **namespace** scheme (`@org/name`?) and reservations.
3. The **multiple-versions** policy and type identity (reconcile RFC-0003/0005/0007).
4. The format/scope of `pura.lock` vs reproducibility.

## References

Ecosystem comparative research; ADR-0020/0019/0017; RFC-0007/0017.
