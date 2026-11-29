# RFC-0017 — Distribution and packaging

- **Identifier:** RFC-0017
- **Status:** Draft
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0010 (self-contained ≠ static); distribution governance; the release pipeline
- **Prerequisites:** RFC-0002 (bytecode/format), RFC-0016 (C/GTK deps), RFC-0008 (SQLite), RFC-0007 (modules in
  a packaged app)
- **Base:** Linux-fragmentation / single-binary-vs-cgo research; GTK licensing research

## Maintainer review (2026-11-27) — direction approved, Draft

**Formats and commands**
- **(C)** ADR-0010 confirmed (self-contained ≠ static/single file). **A self-contained `tar.gz` = the MANDATORY
  Beta Linux format**; **AppImage desirable** (conditional on compatibility/security/license/maintenance). **Do
  not** require tar.gz + AppImage + deb + rpm + Flatpak + Snap simultaneously. Official commands (in the
  toolchain spec): `pura build --release`, `pura package --format tar.gz|appimage`.

**Host dependencies and matrix**
- **(C)** The end user does **not** install Pura/the VM/the compiler/SQLite/crates/distributable deps.
  Self-contained **≠** absolute OS independence: formalize **minimal host deps** (glibc/ABI, graphics drivers,
  desktop services, **Wayland/X11**). **Do not** promise any distro; an **official matrix** (distros/versions/
  arch/ABI/graphics). **x86-64 mandatory for Beta**; **ARM64 progressive** (compiling ≠ supporting). **Native
  per-arch builds first**; cross-compilation later (sysroots/pkg-config/C/GTK/SQLite toolchains) — **not** a
  blocker. glibc compatibility per **actually-tested** environments.

**Package and data**
- **(C)** **Relocatable** (lib/resource resolution independent of the CWD); **no unsafe LD_LIBRARY_PATH**.
  Structure: executable/runtime/**bytecode**/libs/resources/manifest/licenses/docs/version. **Embedded bytecode
  × resource** (do not fix without analysis); embedding **≠** cryptography/IP protection; **validate bytecode on
  load** (format/compat). Resolution of packaged modules/resources preserves **RFC-0007**. **Read-only resources
  × writable data**; use **OS directories** (config/cache/data/logs/temp); **do not** assume writing in the
  install directory; **the SQLite database writable outside immutable resources**.
- **(C)** Desktop integration (icons/`.desktop`/identity/file association/metadata/init); install/update/
  uninstall + **data preservation** (**no custom auto-updater for Beta**). **Profiles:** Core/CLI · CLI+modules
  · Desktop · Desktop+persistence. **Do not** include GTK in **CLI** apps; segment runtime/stdlib/SDK (no
  advanced tree-shaking).

**Size, license, integrity, reproducibility**
- **(C)** **Exploratory budgets (hypotheses, not gates):** minimal CLI **≤10 MB**; CLI+stdlib **≤20 MB**; basic
  Desktop **≤50 MB**; ERP+SQLite **≤70 MB** (compressed; revise with baselines). Distinguish compressed/
  installed/memory; measure per category. **Do not** sacrifice functionality/security/a11y/license for size.
- **(C)** **LGPL compliance per dependency and method** (notices/corresponding source/substitution/relink;
  **isolated dynamic linking does not prove compliance**). SBOM/checksums/provenance/licenses → the release
  pipeline. Integrity (checksum) **≠** authenticity (signature/attestation). **Progressive reproducibility**
  (repeatable → controlled inputs → hermetic → bit-for-bit where achievable); Beta requires a documented
  process/fixed toolchain/lockfiles/traceability; **do not** declare bit-for-bit without independent comparison;
  SOURCE_DATE_EPOCH/timestamps/paths/ordering.

**Scope and validation**
- **(C)** Distinguish **official releases** (immutable public commits) from **third-party apps** packaged (**do
  not** require public publication of commercial apps). Validate on a **clean Linux** (no Pura/Rust/SQLite);
  desktop in a real graphical environment; test paths with spaces/Unicode, relocation, read-only dir, missing
  resources, permissions, **incompatible ABI**, corrupted artifacts. Integrate with docs/feature-matrix/
  known-limitations/manifest/pipeline. **Distribution ≠ "runs on the dev's machine"** — acceptance = **distribute
  + run the validation apps** in a supported environment. Win/mac post-Beta. **Does not block** the first
  milestone. **Status: Draft.**

## Summary

**Self-contained** distribution (the end user does not install Pura-Lang), **Linux first**, without confusing
self-contained with a fully static binary (ADR-0010). Integrates with the release pipeline (gates/SBOM/
provenance).

## Goals (to formalize)

- **(C)** An embedded runtime + **embedded bytecode** + **shared libraries distributed alongside** the app +
  **AppImage** as an optional format. The end user runs **without** installing Pura-Lang.
- **(C)** A **compatibility matrix:** Linux distributions, **glibc**, **ABI**, architectures (x86-64 → ARM64),
  **graphics dependencies (GTK)**, licensing, **reproducible builds**. **Validate on a clean Linux
  environment**.
- **(C)** **GTK LGPL compliance** (shared lib substitutable + relink + notices); public-domain SQLite embedded.
  **Checksums/SBOM/provenance**.
- **(C)** **Do not** sacrifice portability/security/license compliance for a single binary.

## Non-goals / scope

- **(OF/future)** Windows/macOS (signing: SmartScreen/Gatekeeper/notarization) **post-Beta Linux**. Additional
  native packages. **Do not** make all formats mandatory for Beta. **Does not block the first bytecode
  execution**; it is a Beta requirement.

## Specification (Draft)

- **(EI)** Build from an immutable public commit; fixed toolchain; lockfiles; release mode; generate runtime +
  SDK + artifacts + checksums + dependency inventory + provenance; test the final artifacts.
- **(C)** Module resolution **consistent** between dev and the packaged app (RFC-0007).
- **(C)** Artifact size is a **criterion** — do not become "the new Electron".

## Dependencies · tests · acceptance

RFC-0002/0007/0008/0016; the release pipeline (gates). Tests: install/run on a clean Linux, glibc/ABI,
integrity (checksums/SBOM), reproducibility. Beta: create and **distribute** a real desktop app with local
persistence, without installing a database/runtime. **Explicit approval required.**

## Open questions

1. The mandatory Beta formats (tar.gz? AppImage?).
2. Cross-compilation with C deps (the cgo-equivalent tension) — the build strategy.
3. The **artifact-size** target and core-vs-optional segmentation.
4. The progressive reproducibility strategy (repeatable → hermetic → bit-for-bit).

## References

ADR-0010; distribution/release governance; Linux-fragmentation and single-binary-vs-cgo research; GTK licensing
research; RFC-0002/0007/0008/0016.
