# ADR-0010 — Distribution: self-contained (≠ a fully static binary), Linux first

- **Status:** Accepted (directional) — 2026-11-27. `Required before Beta`. Details in the distribution RFC.
- **Origin:** subsystems decision round, approved by the maintainer.

## Context

Research: Linux fragmentation; Go's single binary **breaks with C deps** (we will have GTK/SQLite/FFI); Windows
(SmartScreen/paid cert) and macOS (notarization/Developer ID) signing.

## Decision

**Self-contained** distribution (the end user does **not** need to install Pura-Lang first). **Explicit
maintainer correction: self-contained ≠ a fully static binary.**

## Conditions (approved — RFC scope)

1. Evaluate an **embedded runtime, embedded bytecode, shared libraries distributed alongside the application**,
   and **AppImage as an optional format**.
2. Define a **compatibility matrix**: Linux, **glibc, ABI, architectures**, graphics dependencies, **licensing**,
   and **reproducible builds**.
3. **Validate** distributed applications in **clean Linux environments**.
4. **Do not** sacrifice portability, security, or license compliance for a single binary.

## LGPL compliance

GTK is LGPLv2.1: distributing it as a **substitutable shared library alongside the app** supports the **relink**
obligation and fits this ADR's self-contained model (synergy) — but this is **not, by itself, sufficient** for
full LGPL compliance, which also requires the relink mechanism, license notices, and the corresponding source/
substitution, verified **per dependency and method** (see the distribution RFC). The toolchain must
**automate** compliance (shared lib + notices/licenses + relink). SQLite is public domain (no obligation).

## Dependencies

Build/toolchain, embedded SQLite (ADR-0011), GUI/C deps (ADR-0009). Windows/macOS (signing) **post-Beta Linux**.
**Requires the distribution RFC.**
