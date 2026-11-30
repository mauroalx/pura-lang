# ADR-0025 — Bytecode format v2: authoritative function signatures

- **Status:** Accepted — 2026-11-29. Maintainer ratification. **Architectural ratification + format contract;** this
  ADR records the decision and the format. *Ratified/adopted is not the same as implemented or conformant* — the
  implementation and its conformance evidence are tracked separately (feature matrix / tests).
- **Supersedes (format only):** the v1 serialized bytecode format for the Alpha execution pipeline. It does **not**
  alter historical Milestone 0 acceptance or **ADR-0023** (see §Historical preservation).
- **Language:** English (canonical).

## Context

Milestone 0's bytecode format (`BYTECODE_FORMAT_VERSION = 1`, magic `PURb`) represents a function as
`FunctionChunk { name, arity, num_registers, code }` — it carries **only the arity**, with **no parameter or return
types**. Consequently a call can be checked for arity but not for argument/return **types**, and a **pass-through**
function whose body is only `Move`/`Return` performs no typed operation that would detect a wrong-typed argument. This
is the historical limitation recorded as **KL-0014** and the reason M0 component **C13** is *PARTIALLY_CONFORMANT*
(ADR-0023).

The adopted Alpha architecture (RFC-0002 §Alpha subset) requires that **direct, indirect, and native calls** validate
argument and return contracts **at the call boundary** — established by the verifier where provable, otherwise enforced
at runtime — **even for a pass-through function**. Enforcing this requires the callee's parameter and return types to be
available authoritatively at the verify and runtime boundaries.

## Decision

Introduce **bytecode format v2**. The magic stays `PURb`; `BYTECODE_FORMAT_VERSION = 2`. A function carries
authoritative, serialized **parameter types** and a **return type**:

```
FunctionChunk { name, arity, num_registers, params: [TypeTag], ret: TypeTag, code }
```

Serialized signature block, per function, placed **after `num_registers` and before `code`**, in the existing
byte-order convention (no raw Rust layouts):

```
u16 parameter_count
parameter_count × TypeTag
TypeTag  (return)
```

Initial `TypeTag` encoding (1 byte, forward-extensible):

| Tag | Type |
|-----|------|
| 0 | Unit |
| 1 | Bool |
| 2 | Int |
| 3 | Float |
| 4 | String |

Higher tag values are **reserved** for future nominal/generic categories (A1.1–A1.3) and are **rejected** by the A1.0
decoder/verifier (not yet representable). The poison type (`Error`) is never encodable. `parameter_count` must equal
`arity`.

### Compatibility (v1 rejected; no dual runtime)
The Alpha execution pipeline **accepts v2 and explicitly rejects v1** with the existing `UnsupportedVersion` decode
error. There is **no dual runtime** and **no automatic v1→v2 migration**. Pura has **not** promised a stable external
bytecode format (pre-Alpha, experimental), and **external bytecode loading remains gated** (no public loader is
authorized). **Existing M0 source programs recompile to v2** and preserve their observable behavior. v1 bytes are never
silently reinterpreted as v2.

**Compatibility axes are distinct:** *source* compatibility (M0 programs still compile) is preserved; *serialized-format*
compatibility is intentionally **not** (v2 bytes differ from v1 and a v1 decoder cannot read them). Adding metadata to a
Rust struct does not by itself establish binary compatibility.

### Enforcement
- **Verifier:** `parameter_count == arity`; valid primitive tags; statically-provable argument/return/arity mismatches
  at `Call`/`CallNative` are rejected; where a type is not statically provable, the obligation is enforced at runtime.
- **VM:** at a call boundary, each argument's runtime type is checked against the callee parameter tag (including the
  pass-through case); the returned value is checked against the return tag (**all return forms**: value, bare `Unit`,
  wrong-typed, missing value from a non-`Unit` function → controlled failure, never UB). Defensive overlap with the
  verifier is permitted.
- **Native registry remains independently authoritative** for native calls; a module's serialized metadata cannot
  override an incompatible native contract. **Variadic natives (e.g. `print`) keep their existing contract** — fixed
  signatures do not force variadic natives into fixed arity.

### Signatures are consistency, not authentication
v2 signatures let the pipeline verify that a module's values are **consistent** with its **declared** signatures. They
do **not** authenticate the source program: a tampered module may carry tampered-but-consistent signatures. v2 provides
no source authenticity, cryptographic integrity, trusted provenance, or sandboxing, and does **not** authorize external
bytecode execution. This resolves the *internal type-consistency* class of KL-0014 for v2 modules; it does **not**
retroactively change historical M0/C13, and **external bytecode loading remains separately gated** (not closed by it).

## Alternatives considered
- **v1 + out-of-band in-memory signatures** — rejected: two competing sources of signature authority; cannot enforce
  across the decode/loaded boundary.
- **Dual runtime (v1 and v2)** — rejected: unnecessary technical debt for an experimental pre-Alpha format with no
  dependent users.
- **v2 with authoritative serialized signatures; v1 rejected** — adopted.

## Forward-extension limitation
Reserving tag values is **space reservation only**; it does **not** predefine the full descriptor format for future
nominal/generic types. A1.1–A1.3 may require additional metadata or a further explicitly-versioned evolution, which
remains subject to the normal architectural-review rules. Process-local identities (e.g. an in-memory table stamp) are
**never** serialized as portable type identities.

## Historical preservation
Historical M0 (`c8e10bf` / tree `c94813d0`), **ADR-0023**, **C13 PARTIALLY_CONFORMANT**, **KL-0013/KL-0014**, and the
v1 format documentation are preserved unchanged. v2 is a *forward* improvement for the Alpha pipeline; any claim that a
historical limitation is addressed is scoped to the **new v2 implementation baseline** and backed by its own tests.

## Resource & diagnostic implications
Signature bytes are counted in the decode budget; a `parameter_count` bound and aggregate signature-metadata accounting
are added; per-call validation work is bounded coherently (no unbounded per-argument charge required). Budget arithmetic
stays overflow-safe.

## Numbering note
The public ADR sequence skips 0022 (reserved gap); this is 0025, the next number after 0024.
