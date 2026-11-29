# ADR-0008 — Module resolution: static, canonical, and deterministic

- **Status:** Accepted (directional) — 2026-11-27. `Required before Alpha`. Details in the modules RFC.
- **Origin:** subsystems decision round, approved by the maintainer.

## Context

Research: runtime resolution (Python) produces import confusion (an anti-pattern); Go MVS is reproducible; a
spec-defined init order (ES6) is viable.

## Decision

**Static, canonical, and deterministic resolution, independent of the CWD.**

## Conditions (approved — RFC scope)

1. Support **file-relative**, **project-root-relative**, **standard-library**, and **external-dependency**
   imports.
2. Define the **canonical identity** of modules, **caching**, **single initialization** per appropriate context,
   and handling of **cycles**, **collisions**, **symlinks**, and **case-sensitivity** differences.
3. **Dynamic imports** as a **future** feature, without compromising packaging and static analysis.

## Dependencies

Parser/semantics, module caching, packaging (ADR-0010). **Requires the modules RFC. A basic system functional
before Alpha.**
