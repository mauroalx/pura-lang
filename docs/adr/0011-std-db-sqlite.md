# ADR-0011 — Persistence: embedded SQLite amalgamation + row-based API + drivers

- **Status:** Accepted (directional) — 2026-11-27. `Required before Beta`. Details in the std.db RFC. A public
  feature → **also an RFC**.
- **Origin:** subsystems decision round, approved by the maintainer.

## Context

Research: SQLite = public domain + amalgamation (low friction, no license obligation); "common interface +
drivers" is a consolidated pattern (DB-API/JDBC/ODBC). Embedded SQLite is required for Beta.

## Decision

**Embedded SQLite amalgamation** in the runtime + a **common row-based relational API** + an **extensible driver
architecture** (`std.db`).

## Conditions (approved — RFC scope)

1. Prioritize **prepared statements, transactions, cursors, result streaming, batch operations, WAL, busy
   timeout, foreign keys**, and **asynchronous integration with workers** (do not block the UI).
2. **Avoid mandatory materialization** of large result sets.
3. **Type mapping without silent precision loss**, especially **monetary values** (Decimal).
4. **Safe** management of connections, statements, and transactions.
5. **PostgreSQL and MySQL** as **future** drivers, not Beta requirements.

## Dependencies

Stdlib, ADR-0004 (async DB via workers), ADR-0010 (distribution without an external dep), ADR-0006 (DB errors).
**Requires the std.db RFC (+ a driver RFC).**
