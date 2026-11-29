# RFC-0008 — Persistence: std.db and embedded SQLite

- **Identifier:** RFC-0008
- **Status:** Draft
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0011 (SQLite amalgamation + row-based API), ADR-0004/0006/0007
- **Prerequisites (RFCs):** RFC-0003 (types), RFC-0006 (concurrency), RFC-0004 (FFI/memory)
- **Invariants:** I5 (lifetime/pinned FFI), I7 (FFI boundary), I9 (errors), **I11 (deterministic cleanup of
  native resources)**

## Maintainer review (2026-11-27) — direction approved, Draft

Contracts (**C**) / initial strategies (**EI**) / out of scope (**X**):

**Driver and API**
- **(C)** Embedded SQLite = a Beta requirement (no dependency on the OS's SQLite). **(EI)** Prefer **`rusqlite`
  with bundled SQLite** (evaluate license/security/maintenance/perf); direct `libsqlite3-sys` only with a
  demonstrated technical need.
- **(C)** A common **row-based** relational API + **extensible drivers** with a **capabilities mechanism** for
  driver-specific features — do **not** reduce to the lowest common denominator. **(X)** No binary plugins /
  stable driver ABI for Beta.
- **(C)** Formalize: `Connection`, `Statement`, `Transaction`, `Cursor`, `Row`, `DatabaseError`, **driver
  capabilities**.

**Native resources and lifecycle (→ Invariant I11)**
- **(C)** Native resources are **distinct** from values; **explicit lifecycle**; **not** freely transferable
  between workers. **Deterministic closure** (scope-based cleanup / explicit close / **automatic rollback** of
  an unfinished transaction). Do **NOT** rely exclusively on RC/cycle collection to release critical
  resources.
- **(C)** **Per-worker connection affinity** (a Pura-Lang decision). Do **not** describe SQLite as universally
  thread-affine (it depends on the threading mode). Transactions **bound to the same connection** for their
  whole lifecycle; **no** premature return to the pool with an active transaction/cursor. **(EI)** A
  **bounded/configurable** pool (multiple readers, serialized writes, busy timeout, contention, starvation).

**Queries, streaming, and security**
- **(C)** **Prepared statements/parameters** by default (positional/named). **Distinguish value
  parameterization from SQL-identifier construction**; do **not** promise injection protection when the
  developer builds unsafe SQL manually.
- **(C)** Prefer **incremental cursors**; explicit materialization for small sets. Formalize streaming
  (incremental consumption, batches, backpressure, **`Row` lifetime**, early close, break/return, iteration
  errors, cancellation, timeout, memory limits, statement release, pool return). Define whether a **`Row` is
  owned data or a temporary view** of the cursor — **no invalid references** after advancing/closing.
- **(C)** **Asynchronous** integration with RFC-0006: blocking operations **off the UI thread**. Synchronous
  APIs for CLI/workers; asynchronous for desktop. Cancellation via SQLite's `interrupt`/progress handlers — do
  **not** promise instantaneous interruption of all native I/O.

**Types / Decimal (critical)**
- **(C)** Map Int/Float/**Decimal**/Bool/String/Blob/nil/dates. **Decimal is NOT implicitly converted to
  SQLite REAL.** Evaluate **two exact representations:** (a) a generic Decimal in **canonical TEXT**
  (appropriate affinity); (b) a fixed scale in **scaled INTEGER** (validate scale/overflow). Define round-trip,
  precision, scale, canonical representation, invalid values. Do **not** assume exact SQLite decimal arithmetic
  over TEXT/INTEGER without contracts; document limitations of comparison/ordering/indexes/SUM/AVG/aggregates.
  **No silent conversions** → recoverable errors.
- **(C)** **Foreign keys enabled by default** (unless explicitly/documented otherwise). **(EI)** **WAL** as the
  preferred default for persistent local databases (formalize checkpoints, durability, auxiliary files,
  incompatible filesystems).
- **(C)** Error categories: constraint, busy, locked, timeout, cancelled, corruption, I/O, invalid connection,
  conversion.

**Reliability, security, and scope**
- **(C)** Consistent backup of active databases (copying only the main file in WAL is **not** enough),
  integrity, migrations, recovery. Integrate **SQLite updates** into the security/release pipeline.
- **(X)** No full OOP, generic public FFI, ORM, or external drivers in the initial implementation; safe
  **internal** integration may precede the public FFI API. **(X)** Postgres/MySQL/ORM/query builders outside
  the Beta requirement.
- **(EI) Incremental:** embedded → connection/CRUD → prepared → types → transactions → cursors/streaming →
  Decimal → lifecycle/cancellation → async/workers → pool/optimizations → self-contained distribution. The DB
  is **not** required for the first bytecode execution. **Draft.**

## Summary

A common **row-based** relational API with an **extensible driver** architecture, with **embedded SQLite
amalgamation** as the first driver (a Beta requirement), with async integration via workers and type mapping
**without silent precision loss**.

## Motivation

ADR-0011. Local persistence without an external dependency is a pillar of the differentiator (self-contained
distribution, ADR-0010).

## Problem

Expose a safe, predictable API over SQLite (C, thread-affine) respecting the memory model (pinned FFI,
RFC-0004), concurrency (do not block the UI, RFC-0006), and numeric precision (monetary, RFC-0003), with a path
to future drivers (Postgres/MySQL).

## Goals

- **(C)** A common **row-based** API + **pluggable drivers**; **embedded** SQLite.
- **(C)** Prepared statements, transactions (commit/rollback/savepoints), cursors, **result streaming**, batch
  operations, WAL, busy timeout, foreign keys.
- **(C)** **Asynchronous integration via workers** (do not block the UI event loop).
- **(C)** Type mapping **without silent loss** (Decimal/monetary, RFC-0003).
- **(C)** **Safe** management of connections, statements, and transactions (lifecycle).

## Non-goals

- **(future)** **Postgres/MySQL** drivers — not a Beta requirement (ADR-0011).
- Full ORM / query builder (future).
- A DB required for the **first bytecode execution** (minimal core); it is a Beta requirement.

## Specification (Draft)

- **(EI)** Internal implementation via a mature crate (evaluate `rusqlite`/`libsqlite3-sys`) — the **public API
  does not expose** the internal type (substitutable).
- **(C)** Connection/statement/transaction are **resources** with a defined lifecycle; **handles pinned to the
  owning worker** (RFC-0004 I5); not shareable between workers.
- **(C)** **Parameterized** queries by default (anti-SQL-injection); `?`/named.
- **(C)** Result sets: **streaming/cursor** by default; **avoid mandatory materialization** of large sets.
- **(C)** Errors = recoverable (RFC-error-model); corrupted databases / I/O handled.

## Examples (conceptual)

```
let db = db.open("app.db")
let stmt = db.prepare("select name from items where id = ?")
for row in stmt.query(id) { print(row.text("name")) }   // streaming
db.transaction { tx -> tx.exec("insert ...", values) }
```

## Alternatives considered

- **Dynamic linking to the system's SQLite** — rejected (ADR-0011: embedded for self-contained distribution;
  version/CVE under our control).

## Dependencies

RFC-0004 (pinned FFI), RFC-0006 (async workers), RFC-0003 (types/Decimal), serialization (JSON in columns),
distribution (ADR-0010: SQLite embedded in the artifact).

## Architectural impact

The first major use of **FFI**; validates the pinned-native-object contract (RFC-0004) and async (RFC-0006).

## Security impact

Mandatory parameterization; memory/result-set limits; corrupted databases; keep the embedded SQLite
**updated** (CVEs); FFI must not corrupt memory.

## Performance impact

Streaming avoids memory spikes; async avoids freezing the UI. SQLite-operation benchmarks — no promised numbers
before measuring.

## Compatibility

The embedded SQLite version is recorded in the release manifest. The API is versioned by edition.

## Testing strategy

CRUD, prepared, SQL injection, transactions/rollback, type conversion (precision), concurrency, invalid
connections, corrupted databases, I/O failures, post-restart persistence, resource leaks, distribution with
embedded SQLite.

## Acceptance criteria

- A row-based API + driver trait + embedded SQLite driver specified.
- Lossless type mapping (Decimal) defined.
- Async integration (workers) and resource lifecycle formalized.
- Beta: create/query/modify/**distribute** an app with local persistence.
- Explicit maintainer approval.

## Open questions

1. The **driver trait** interface (common vs SQLite-specific features).
2. The **streaming/cursor** API and its interaction with cancellation (RFC-0006).
3. **Decimal** ↔ SQLite mapping (no native decimal type) — representation and round-trip.
4. Base crate: `rusqlite` vs direct `libsqlite3-sys`.
5. The connection pool/per-worker-affinity model.

## References

SQLite / data-access research, ADR-0011.
