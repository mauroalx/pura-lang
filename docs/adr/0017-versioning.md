# ADR-0017 — Versioning: SemVer + breaking policy + editions

- **Status:** Accepted (directional) — 2026-11-27. `Required before Beta`.

## Decision

**SemVer** + an explicit compatibility policy + an **editions** mechanism (Rust-edition style) to evolve without
breaking existing code.

## Conditions (approved — versioning/manifest-RFC scope)

1. During **0.x**, allow breaking changes that are **documented and justified**.
2. Design the manifest/architecture for **future editions**, without requiring multiple editions for Beta.
3. **Version separately**: the **bytecode** format, the native-extension **ABI**, the **manifest schema**, and
   the SDK contracts.
4. Define incompatibility detection, **deprecation, migration**, and diagnostics.
5. **Do not** promise **ABI/bytecode** stability before formal validation.

## Dependencies

The release process, the toolchain, ADR-0002 (bytecode). **Requires the versioning/manifest RFC.**
