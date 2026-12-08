# RFCs — Request for Comments

Normative design proposals for Pura-Lang. **All RFCs are `Draft`.** For Milestone 0, an **accepted
subset** of RFC-0001/0002/0003/0013/0019 is the normative source for the implemented core
(`docs/architecture/MILESTONE_0`). **An accepted subset does not promote the whole RFC**, and a `Draft`
RFC is a proposal, not a committed contract.

**States:** Draft · Under Review · Accepted · Rejected · Implementing · Implemented · Superseded ·
Deprecated. New language features require an approved RFC before implementation (see
[../../CONTRIBUTING.md](../../CONTRIBUTING.md)). Template: `TEMPLATE.md`.

| RFC | Title | State | M0 subset |
|-----|-------|-------|-----------|
| 0001 | Grammar and base syntax | Draft | Accepted subset (M0) |
| 0002 | Bytecode virtual machine (register-based) | Draft | Accepted subset (M0) |
| 0003 | Type system, inference, and null safety | Draft | Accepted subset (M0) |
| 0004 | Memory model: reference counting, cycles, worker isolation | Draft | — |
| 0005 | Object model: records, classes, composition | Draft | — |
| 0006 | Concurrency and parallelism | Draft | — |
| 0007 | Module system, imports, and resolution | Draft; **Alpha subset adopted** (ADR-0026) | — |
| 0008 | Persistence: `std.db` and embedded SQLite | Draft | — |
| 0009 | Standard library architecture | Draft | — |
| 0010 | `std.io`: streams, readers, writers, buffers | Draft | — |
| 0011 | Resource lifecycle and deterministic cleanup | Draft | — |
| 0012 | Reactive state, observability, and data binding | Draft | — |
| 0013 | Error model | Draft | Accepted subset (M0); **public `Result` folded into Alpha** |
| 0014 | Serialization and data interoperability | Draft | — |
| 0015 | Regular expressions and pattern matching | Draft | — |
| 0016 | Desktop SDK (graphical interfaces) | Draft | — |
| 0017 | Distribution and packaging | Draft | — |
| 0018 | Package management and ecosystem | Draft | — |
| 0019 | Native integration (VM ↔ Rust) | Draft | Accepted subset (M0) |

> **Note (RFC-0013):** the public `Result` type is **folded into Alpha** per the approved language
> direction; it is **not** a separate "M0.5" milestone.
