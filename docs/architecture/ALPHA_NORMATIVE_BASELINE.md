# Alpha Normative Baseline

- **Status:** Normative baseline · adopted 2026-11-29 (ADR-0024). **Ratified and adopted; NOT implemented, NOT
  conformant.** No implementation is authorized by this document. Overall project maturity is **EXPERIMENTAL**;
  **A1 implementation has not begun.**
- **Purpose:** the single public **index** identifying the adopted Alpha architecture and its authoritative owners. It
  **references** owners; it is **not** a competing specification and does not duplicate contract text. It stands on its
  own — no external or private source is required to understand or implement the adopted contracts.
- **Historical baseline:** Milestone 0 (`docs/architecture/MILESTONE_0.md`) is **Accepted / frozen / HISTORICAL** and
  is unchanged.

## 1. Authoritative owners (Alpha subset ratified; each RFC remains Draft overall)
| Area | Owner | Alpha content |
|------|-------|---------------|
| Grammar | **RFC-0001** §Alpha subset | records, enums, generics, `match`; angle-bracket types; turbofish generic calls; disambiguation |
| Type system, generics, equality/hashing | **RFC-0003** §Alpha subset | nominal records, payload enums, closed generic bounds, hashability (3 categories) |
| Memory model | **RFC-0004** §Alpha subset | RC, weak refs by identity, deferred cycle collector, context shutdown |
| Bytecode & verifier | **RFC-0002** §Alpha subset (+ ADR-0023 historical) | 4-layer split, call-boundary validation, opaque handles |
| Resource lifecycle | **RFC-0011** §Alpha subset | `using`/`defer` LIFO + aggregation, native-resource ownership |
| Errors | **RFC-0013** §Alpha subset | `Result`/`Option`/`?`; aggregation (A3-owned implementation) |
| Native integration | **RFC-0019** | generic native integration (no device-specific opcodes) |
| Adoption record | **ADR-0024** | precedence, maturity taxonomy, ownership |

## 2. Mandatory invariants
The invariants in `docs/architecture/INVARIANTS.md` are unchanged; **adoption introduces no new invariant.**

## 3. Required A1 grammar & semantics
RFC-0001 §Alpha subset (grammar) + RFC-0003 §Alpha subset (semantics): records/enums/generics/`match`; angle-bracket
type arguments; **turbofish `::<…>`** for explicit type arguments in expression position (bare `<`/`>` are always
comparison); binding-level mutability (no per-field keyword); `match` result-type agreement; record-literal/block
disambiguation; closed capability-bound set `{Equatable, Hashable, Comparable, Printable}`.

## 4. Mandatory memory & verifier foundations (land in A1.0, not deferred)
Identity infrastructure; RC + weak-reference contract + cascade-safe iterative drop; verifier scaffolding (four-layer
split) + call-boundary validation harness; and the **mandatory diagnostic/robustness controls** — decode/verify/VM
limits and expansion-depth / total-traversal-work limits (VM limit ≠ host allocation failure). These are **A1.0**
requirements; later diagnostics hardening does not own them.

## 5. Implementation sequence (adopted; none authorized to begin)
- **A1** composite types & generic machinery — including **direct generic function declarations, calls, and execution**;
  sub-checkpoints A1.0 (foundations) → A1.1 (records) → A1.2 (enums + match) → A1.3 (generics) → A1.4 (integration).
- **A2** first-class function values, indirect calls, closures. **A3** errors/`?`/`using` execution. **A4** modules.
- **A5** user-facing `List`/`Map`/`Set` (`Set` is ALPHA_REQUIRED) + the **public weak-reference API** (precede-or-
  accompany the first feature needing it). **A6** fundamental standard library. **A7** diagnostics hardening.
  **A8** Alpha homologation (+ mandatory cycle-policy reevaluation).

## 6. Deferred per-batch contracts
Public weak-reference API surface (A5); aggregate-error type name (A3); module resolution detail (A4); collection
iteration/invalidation (A5); standard-library API surfaces (A6); diagnostics budget/truncation detail (A7); cycle
collector (conditional). Later API-specific contracts may finalize before their owning batch; they are **not** a blocker
to A1, but **no unresolved mandatory A1 semantic contract** is passed to implementation as ordinary discretion.

## 7. Known limitations (Alpha)
Strong reference cycles are not reclaimed by reference counting or root removal (documented limitation; no universal
leak-freedom); no bounded RC destruction latency; structural equality on cyclic graphs fails controllably (no
co-inductive equality in Alpha); historical M0 bytecode limitations and ADR-0023 preserved; external bytecode loading
gated; no JIT/AOT; public FFI, package manager, Windows/macOS backends, and the Desktop SDK are deferred to their
milestones; Linux-first delivery.

## 8. Acceptance criteria (gate to authorize A1 — after governance & publication review)
A1 acceptance is split into (A) internal-infrastructure tests, (B) public A1 language conformance (records, enums,
generic machinery, **direct generic execution**), and (C) requirements owned by later batches (user-facing
collections, closures, `?`/`using`, native services). A1 may validate foundational representations internally without
exposing unfinished public features. This baseline is sufficient to authorize A1 **after** the required reviews; it is
not a new planning milestone.
