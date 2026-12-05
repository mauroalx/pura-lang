# ADR-0023 — M0 bytecode type-contract clarification (point-of-use model, format v1)

- **Status:** Accepted — 2026-11-28. Maintainer ratification (review recommendation: *RECOMMENDED FOR ACCEPTANCE
  WITH EXPLICIT NORMATIVE CLARIFICATION*).
- **Origin:** M0 final review, observation on bytecode normative conformance. This ADR is the **decision record**
  that resolves a normative ambiguity identified **during homologation** — it does **not** rewrite
  `MILESTONE_0.md` §7 and must **not** be read as though it had always been explicitly stated in the original
  text.
- **Scope:** type-contract conformance of bytecode **format v1** within the restricted **M0** scope. No technical
  contract, bytecode format, verifier, VM, or compiler behavior is changed by this ADR.
- **Language:** English First (engineering canonical).

## Context

`MILESTONE_0.md` §7 (`[C]`) requires that type-incompatible values be *rejected by the verifier when possible,
otherwise safely detected at runtime*, and, absolutely, that *invalid bytecode never causes invalid memory
access, an uncontrolled Rust `panic!`, or arbitrary execution*.

During M0 homologation, component **C13** (*type-contract conformance for tampered / directly-constructed
bytecode*) was judged **PARTIALLY_CONFORMANT**. The review established that the phrase *"safely detected at
runtime"* was **ambiguous**: it can be read as (a) a **safety** guarantee satisfied by point-of-use detection, or
(b) a mandate of **universal** runtime detection for every incompatible value. The hard `[C]` guarantee (no UB /
no uncontrolled Rust panic / no arbitrary execution) is absolute and met under either reading. The ambiguity
concerns only values in a **tampered** module consumed **solely** by type-agnostic operations (`Move` / `Return`
/ `print`), which are observed with their honest tag and **no** `TypeError`. Format v1 carries **no function
signatures**, so parameter and call/native return types are `Unknown` at the boundary (recorded as **KL-0013**;
the tampered-module observability as **KL-0014**; the format-strengthening path as a tracked future work item).
Detailed analysis: `docs/internals/vm-type-safety.md` (Cases A/B/C).

## Decision

Accept the **point-of-use type-checking model** for bytecode format v1, within the restricted M0 scope.
**Operational safety and semantic type-contract detection are explicitly NOT treated as equivalent guarantees.**
The following normative clarification is formalized (ratified verbatim):

1. **Compiler-produced bytecode must preserve declared language type contracts.**
2. **The verifier must reject statically determinable type incompatibilities.**
3. **Typed runtime operations must validate the value tags required by their contracts before performing the
   operation.**
4. **Type-agnostic operations may transport values without validating function signatures unavailable in
   bytecode format v1.**
5. **Bytecode format v1 does not guarantee complete, use-independent enforcement of parameter and return type
   contracts for arbitrary tampered modules.**
6. **Missing signature information must not authorize unsafe value interpretation, invalid memory access,
   uncontrolled Rust panics, or execution without verification.**
7. **Structural validation, definite initialization, runtime type checks, and applicable resource limits remain
   mandatory.**

This clarification **resolves an ambiguity identified during homologation**; it was **not** explicitly stated in
the original `MILESTONE_0.md` §7, whose text and history are **preserved unchanged**. A single dated
cross-reference pointer is added in `MILESTONE_0.md` §7 pointing to this ADR; the normative clarification text
lives **only here** (no duplicate normative source).

### Final classification of C13

**ACCEPTED WITH EXPLICITLY APPROVED LIMITATION.**

- The **mandatory** M0 requirement (memory safety, operational safety, structural rejection, definite
  initialization, runtime tag checks at typed uses, resource limits) is **fulfilled, unconditionally**.
- **Full, use-independent type-contract enforcement for arbitrary tampered modules is NOT claimed** and is
  **not** an M0 requirement; it depends on format signatures and is deferred to future format-signature work.
- The runtime is **not** declared a security sandbox. Integral type conformance for arbitrarily tampered modules
  is **not** declared.

The historical `PARTIALLY_CONFORMANT` verdict for C13 in the original homologation report is **preserved** (not
retroactively edited); this ADR is its decision record and disposition.

## Consequences

- **KL-0013** and **KL-0014** remain **ACTIVE** limitations (bounded, safety preserved).
- This format-strengthening requirement remains **deferred** and **must be mandatorily re-evaluated before external
  bytecode loading is offered as a supported public capability** (e.g. loading third-party/untrusted `.pbc` modules).
  Until then, the only modules the pipeline produces and executes are compiler-produced, for which the full type
  contract **is** guaranteed (sema + lowering).
- No change to bytecode format, verifier, VM, or compiler is authorized or performed.

## Alternatives rejected

- **Editing `MILESTONE_0.md` §7 in place** to assert universal detection: rejected — it would rewrite a frozen
  normative source silently and misrepresent history. A dated ADR + pointer is the transparent mechanism.
- **Requiring an implementation correction before acceptance:** rejected — there is **no defect**; memory and
  operational safety are intact and the gap is a documented, bounded, signatureless-format limitation.
- **Declaring C13 fully CONFORMANT:** rejected — it would overstate the guarantee for tampered modules and
  conflate operational safety with semantic conformance.

## Dependencies / references

- `docs/architecture/MILESTONE_0.md` §7, §10, §11, §13 (frozen normative source for M0).
- `docs/internals/vm-type-safety.md` (Cases A/B/C; three-guarantee decomposition).
- `docs/known-limitations.md` (KL-0013, KL-0014).
- The project governance and normative-contract-change policy (changes require explicit maintainer approval —
  granted here).
