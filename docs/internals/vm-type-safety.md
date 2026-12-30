# VM Type Safety — tag strategy sufficiency (historical analysis of the original bytecode format)

> **Historical scope.** This document records the M0 analysis of the signatureless version-1 format. The current
> pipeline accepts only bytecode **version 12**, whose function signatures are authoritative: the verifier types
> parameters and call results from them and the VM checks call boundaries (see
> [bytecode-verification.md](bytecode-verification.md) and [vm-runtime.md](vm-runtime.md)). The VM is still
> **not** a sandbox. The rest of this document is kept unchanged as the record of that original analysis.

> Mandatory preliminary clarification required before implementing the public execution boundary
> (Batch 1 authorization §3). It establishes exactly what the "intrinsic value tag, checked at the
> point of use" strategy guarantees — **without** trusting advisory `ModuleSignatures` and **without**
> changing the v1 binary format. Conclusion: **the existing contracts permit the strategy** (with a
> precisely bounded, already-documented limitation, KL-0013), so Batch 1 proceeds.

## Three distinct guarantees (do not conflate)

1. **Memory safety** — every value is a well-formed Rust `Value`; no instruction ever reinterprets a
   value's bytes as another type; no UB; no out-of-bounds. **Unconditional** for any module the
   verifier accepted (all modules reaching the VM are `Verified`).
2. **Operational instruction safety** — every executed instruction either operates on
   correctly-tagged operands or raises a **controlled** `VmError::TypeError`; a typed opcode never
   silently computes on a wrong-typed value. **Unconditional.**
3. **Source-level type-contract conformance** — the program behaves per its declared types (every
   parameter/argument/return matches its declared type). **Normative and guaranteed for
   compiler-produced modules** (sema type-checked the source and lowering preserves types; the VM's
   tag checks are redundant and always pass). For **tampered or directly-constructed** modules it is
   **not** guaranteed: a mismatch is caught (as a controlled `TypeError`) **only** when the value
   reaches a **typed** instruction. A mismatch consumed only by **type-agnostic** operations is **not**
   a `TypeError` (see the correction below).

### Correction: not every mismatch is inert

Only typed instructions (`IntArith`, `FloatCmp`, `JumpIfFalse`, …) check tags. Several operations are
**type-agnostic by contract** and copy/forward/emit a value of **any** type without a type check:
`Move`, `Return`, and `print` (variadic, prints any printable value — Batch 3). So a tampered
`String` where an `Int` was declared is **inert only if never used at all**; if it flows through
`Move`/`Return`, or is `print`ed, it is **observed as a `String`** with **no `TypeError`** — the
program's output then diverges from the source's declared types. This is **operationally safe** (no
misinterpretation, no UB) but is a **real type-contract violation for tampered modules**, not an inert
one. It cannot happen for compiler-produced modules (sema guarantees the types).

Memory safety and operational safety come from the verifier (definite initialization, in-frame
registers, in-range jumps, arity) **plus** the runtime tag check; they need **no** signatures. Only
guarantee (3), for *tampered* modules and *only* for never-used values, is weaker without signatures —
and that gap is observationally null.

## How each obligation is discharged (honestly)

- **`DynamicTypeCheck { reg, expected }`** (a typed operand / condition read): **fully discharged** at
  the instruction — the information needed (the value's intrinsic tag + the opcode's required type) is
  available; mismatch ⇒ `VmError::TypeError`.
- **`CallArgumentTypes { base, argc }`**: the expected parameter types are **not available** (no
  signatures). Therefore the VM does **not** claim to discharge an argument-type check at the call
  site. Instead the obligation is satisfied **operationally**: each argument that reaches a typed use
  inside the callee is checked there (as a `DynamicTypeCheck`). An argument that is never operationally
  used is **not** type-checked — and, per §3, this is **not** reported as "discharged", because the
  information to verify it is unavailable. It is operationally inert (no instruction uses it wrongly).
- **`CallReturnType { }`**: likewise — the declared return type is **not available**. The returned
  value carries its intrinsic tag; the **caller's** eventual typed use of the result is checked at that
  use (`DynamicTypeCheck`). A result never typed-used is not return-type-checked (information
  unavailable) and is inert.

**`ModuleSignatures` is never used as a safety authority.** It may, in a later batch, let the verifier
catch a mismatch earlier (statically) for compiler modules, but it is advisory: a wrong/absent/tampered
signature can never cause unsafety because the tag is still checked at every use, and an unused value
is inert.

## The three cases

### Case A — unused parameter (`fn example(a: Int): Int { return 42 }`, tampered to pass a `String`)
- **Checks that occur:** the verifier accepted the module (definite init: `a` is a param baseline;
  structural OK). At runtime: `LoadConst 42` → `Return(42)`. **No instruction reads `a`.**
- **Guaranteed:** memory safety (the `String` in `a` is a valid value), operational safety (no misuse),
  and the **correct result 42** regardless of `a`'s type.
- **Not checked:** `a == Int`. Information unavailable (no signature). The mismatch is **inert** — the
  output is identical whether `a` is `Int` or `String`. For a **compiler** module this cannot arise
  (sema ensured the caller passed `Int`).

### Case B — identity (`fn identity(a: Int): Int { return a }`, tampered `String` arg, returned directly)
- **Checks that occur:** verifier accepted; at runtime `Return(a)` copies `a`'s value out. `Return` is
  **type-agnostic** → no tag check.
- **Guaranteed:** memory/operational safety; the `String` flows out **as a `String`-tagged value**.
- **At the caller:** if the result is used by a **typed** op (e.g. `IntArith`) ⇒ `VmError::TypeError`
  (**caught**). But if it is consumed by a **type-agnostic** op (`Move`/`Return`) or `print`ed, it is
  **observed as a `String` with no `TypeError`** — a type-contract violation (for a tampered module),
  **not** inert. Only if the value is never used at all is it inert. Cannot happen for compiler modules.

### Case C — return contract (declared `-> Int` produces `String` with no typed op, tampered)
- Identical in substance to B: the function returns a `String`-tagged value. If the caller feeds it to
  a typed op ⇒ `TypeError`; if it flows through `Move`/`Return`/`print` ⇒ observed as a `String`, no
  `TypeError` (contract violation, operationally safe); if unused ⇒ inert. The result's tag is always
  honest.

## Does the dynamic fallback fully preserve the approved contracts?

- **For compiler-produced modules: YES, fully.** Types are guaranteed by sema + lowering; the VM's tag
  checks are redundant and always pass. This is the **normative** path for real programs.
- **For tampered / directly-constructed modules:** it preserves **memory safety and operational safety
  fully and unconditionally** (no misinterpretation, no UB; every typed op checks tags). It does **not**
  guarantee the full source-level **type contract**: a mismatched value consumed only by type-agnostic
  operations (`Move`/`Return`/`print`) is **observed with no `TypeError`** — a contract violation that
  is operationally safe but **not** inert. Only an entirely unused mismatch is inert. This is exactly
  the limitation recorded as **KL-0013** (v1 carries no signatures).

**Distinguish the four points:** (a) type conformance of compiler-produced source programs is
guaranteed; (b) VM **operational** instruction safety is unconditional; (c) for tampered/direct
bytecode only (a)+(b) hold — the source-level type contract is **not** enforced for values consumed by
type-agnostic operations; (d) this gap stems from the **absence of signatures in v1** (KL-0013). No
current M0 normative requirement demands static, use-independent type-contract enforcement for
arbitrary tampered modules; if one ever does, that is the trigger to present the format-signature
strengthening path for ratification. The format is **not** changed, and `CallArgumentTypes`/`CallReturnType` are **not**
reported discharged when the information needed to check them is unavailable.

## Decision

The existing contracts **permit** the tag-based strategy. **Batch 1 proceeds.** The VM:
- requires a `Verified` witness (no public path executes unverified bytecode);
- performs tag checks at every typed use (discharging `DynamicTypeCheck`);
- does **not** claim to discharge `CallArgumentTypes`/`CallReturnType` at call/return when the expected
  type is unavailable — it enforces them at the point of **typed** use instead, and documents that a
  mismatch consumed only by type-agnostic operations is observable (not inert) yet operationally safe;
- never treats advisory signatures as authority; never changes the v1 format; preserves KL-0013 and the deferred format-signature path.
