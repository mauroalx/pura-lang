# ADR-0012 — Project license: Apache-2.0

- **Status:** Accepted (directional) — 2026-11-27. Governance (an ADR; does not require a code RFC).

## Context

Licensing research: Apache-2.0 has an explicit patent clause (vs MIT). C deps: GTK LGPLv2.1, gtk-rs MIT, SQLite
public domain.

## Decision

**Apache-2.0** as Pura-Lang's primary license.

## Conditions (approved)

1. Ensure that **apps built in Pura-Lang can be distributed commercially and closed-source**, respecting the
   licenses of the **incorporated dependencies**.
2. Evaluate **separately** the licensing obligations of: the runtime, the Desktop SDK, **GTK4**, native
   libraries, and distributed artifacts.
3. Maintain an **inventory of dependencies, attributions, and legal notices**.

## Dependencies

The Apache-2.0 LICENSE, README, CONTRIBUTING, headers, and the dependency inventory (governance). Interacts with
ADR-0009/0010 (GTK LGPL compliance).
