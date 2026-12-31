# ADRs — Architecture Decision Records

Records of architectural decisions that are not, in themselves, public language features (those are
RFCs). Decisions are directional unless stated otherwise; details are validated in the corresponding RFC.

| ADR | Title | Status |
|-----|-------|--------|
| 0001 | Implementation language: Rust | Accepted (directional) |
| 0002 | Execution model: register-based bytecode VM | Accepted (directional) |
| 0003 | Memory × parallelism: reference counting + worker isolation (preliminary) | Proposed (preliminary) |
| 0004 | Concurrency: hybrid (UI event loop + workers + channels) | Accepted (directional) |
| 0005 | Types and nullability: gradual + local inference + sound null safety | Accepted (directional) |
| 0006 | Error handling: hybrid (result + panic) | Accepted (directional) |
| 0007 | Cross-worker safety: immutable + move + handles | Accepted (directional) |
| 0008 | Module resolution: static, canonical, deterministic | Accepted (directional) |
| 0009 | Initial GUI toolkit: GTK4 (gtk-rs) + own abstraction | Accepted (directional) |
| 0010 | Distribution: self-contained (not fully static), Linux first | Accepted (directional) |
| 0011 | Persistence: embedded SQLite + row-based API | Accepted (directional) |
| 0012 | Project license: Apache-2.0 | Accepted (directional) |
| 0013 | Syntax: C-like (braces) + declarative blocks | Accepted (directional) |
| 0014 | Mutability: immutable by default, explicit mutable | Accepted (directional) |
| 0015 | Object model: hybrid (classes + interfaces + composition, limited inheritance) | Accepted (directional) |
| 0016 | Testing: `std.test` + independent conformance suite | Accepted (directional) |
| 0017 | Versioning: SemVer + breaking-change policy + editions | Accepted (directional) |
| 0018 | Reactivity: hybrid model (official primitives + ergonomics) | Accepted (directional) |
| 0019 | "Reuse First" policy | Accepted (directional) |
| 0020 | Ecosystem and package-management architecture (preparation) | Accepted (directional) |
| 0021 | Hand-written lexer (zero dependencies) for M0.1 | Accepted |
| 0023 | M0 bytecode type-contract clarification (point-of-use model, format v1) | Accepted |
| 0024 | Alpha normative adoption (precedence, maturity taxonomy, ownership) | Accepted |
| 0025 | Bytecode format v2: authoritative function signatures (v1 rejected by the Alpha pipeline) | Accepted |
| 0026 | Alpha module system (compile-time logical modules; single-file compatibility exceptions) | Accepted |
| 0029 | Finite default resource limits for `pura run` | Accepted |
| 0030 | Bytecode format 13 | Accepted |
| 0031 | Native vocabulary, typed results and catalog identity | Accepted |
| 0032 | Kernels outside the VM and scoped admission | Accepted |

> **Numbering note:** the ADR sequence intentionally skips 0022, 0027 and 0028.
