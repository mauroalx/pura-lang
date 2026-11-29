# RFC-0007 — Module system, imports, and resolution

- **Identifier:** RFC-0007
- **Status:** Draft
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0008 (static canonical resolution), ADR-0017 (manifest/version)
- **Prerequisites (RFCs):** RFC-0001 (grammar), RFC-0003 (types)
- **Invariants:** I10 (compiler↔VM compatibility)

## Maintainer review (2026-11-27) — direction approved, Draft

Contracts (**C**) / initial strategies (**EI**) / future (**OF**):

- **(C)** **`@app/`** = a reserved alias for the **logical root** of the application's modules (defined in the
  **manifest**, not necessarily the physical root). Additional aliases are declared in the manifest, with
  deterministic resolution and collision detection.
- **(EI/C)** A project manifest in **TOML** (schema to formalize); evaluate **`pura.toml`** (official name)
  and **`pura.lock`** (future lockfile). **Distinct** from the release manifest — independent schemas and
  responsibilities.
- **(C)** **Prohibit cycles** in the executable graph initially; a diagnostic shows the **full import chain**
  of the cycle. **(OF)** Future **type-only** dependencies if they do not create init cycles/ambiguity.
- **(C)** Implicit **`.pr` extension** when resolution is unambiguous; formalize explicit extensions,
  file/directory collisions, and invalid imports; **avoid multiple implicit fallback rules**.
- **(C)** **Private by default**, explicit public export; formalize selective imports, symbol aliases,
  namespaces, re-exports, conflicts.
- **(C)** **Physical vs logical identity:** a normalized physical path for location; a **stable logical
  identity** for compilation/cache/packaging/execution. **Do not** use absolute machine paths as a permanent
  identity. Identity considers package/version/resolved-dependency + the internal logical path.
- **(C)** **Deterministic** init order (including independent modules, init failure, **single init per
  execution context**). **Define "execution context":** isolated workers do **not** automatically share a
  module's mutable global state.
- **(C)** Minimize side effects at **top level**; explicit init for complex operations; no access to external
  resources during import resolution.
- **(C)** Local modules do **not** silently override the standard library.
- **(C)** Resolution security: path traversal, symlinks, root escape, case sensitivity, **Unicode
  normalization**, collisions, dependency confusion, external deps. Consistency across Linux / future
  platforms / packaged apps (detect case-insensitive collisions early).
- **(EI)** Cache integrated with RFC-0002 (content, transitive deps, exported interfaces, compiler version,
  bytecode format, options).
- **(scope)** **No** full package manager / remote resolution / dynamic imports in **Alpha**. Incremental
  implementation (local → relative → exports → stdlib → manifest/aliases → cache → packaging → external deps).
  Basic support **before Alpha**, **without blocking** the first bytecode execution. **Status: Draft.**

## Summary

**Static, canonical, deterministic** module resolution, independent of the execution directory, with a
dependency graph, cycle detection before execution, and a formally specified initialization order.

## Motivation

ADR-0008. Runtime resolution (Python-style) produces ambiguity — we want the opposite: predictable,
packageable, and statically analyzable.

## Problem

Resolve file-relative, root-relative, stdlib, and external-dependency imports, with a **canonical** module
identity, without depending on the CWD, handling cycles, collisions, symlinks, and case sensitivity.

## Goals

- **(C)** **Static/canonical/deterministic** resolution, independent of the CWD.
- **(C)** Support: file-relative, root-relative, stdlib, external deps.
- **(C)** Canonical module identity; **cache**; **single init per context**; **cycle detection before
  execution**; collisions; symlinks; case sensitivity.
- **(C)** Formally specified init order; minimized *module top-level* work.

## Non-goals

- **(OF/future)** **Dynamic** imports — without compromising packaging/static analysis.
- A full package manager (its own ecosystem RFC).
- Resolution required for the **first bytecode execution** (minimal core).

## Specification (Draft)

```
import std.json
import ./components/button         // file-relative
import @app/services/http          // project-root-relative (alias to be defined)
```

- **(C)** The dependency graph is built during analysis; **cycles are detected** and have an explicit policy
  (error vs partial binding — see Open questions).
- **(C)** Canonical identity = normalized path + symlink resolution; collisions reported.
- **(EI)** Per-module AST/bytecode cache (coordinate invalidation with RFC-0002).
- **(C)** Public/private visibility; unused imports diagnosed.

## Examples

Valid/invalid (cycle, nonexistent symbol, collision) in the corpus (ADR-0016).

## Alternatives considered

- Runtime resolution (Python) — rejected (ambiguity).
- MVS-like (Go) for external-dependency versions — to be evaluated in the ecosystem RFC.

## Dependencies

RFC-0001, RFC-0003. Interacts with packaging (ADR-0010), the manifest, and caching (RFC-0002).

## Architectural impact

Defines the loader, the graph, and the init order — the contract between compiler and runtime (I10).

## Security impact

Path traversal, module shadowing, dependency confusion; resolution **consistent between dev and packaged
app**. Untrusted imports: a permissioned policy (Deno as a reference).

## Performance impact

Early resolution + cache; avoid per-execution cost. To be measured.

## Compatibility

The manifest schema is versioned (ADR-0017).

## Testing strategy

Conformance: relative, absolute, transitive, duplicate, nonexistent, circular, invalid, symlinks, case
sensitivity; dev vs packaged.

## Acceptance criteria

- Rules for resolution, canonical identity, cycles, and init order published.
- Dev↔packaged consistency demonstrated.
- A basic system functional **before Alpha**.
- Explicit maintainer approval.

## Open questions

1. The root/directory **alias** scheme (`@app/…`?).
2. **Cycle** policy: error vs partial bindings vs deferred init.
3. The project **manifest** format (interacts with ADR-0017).
4. Implicit vs explicit file extensions.

## References

Module-system research (Node/Deno/Python/Go), ADR-0008/0017.
