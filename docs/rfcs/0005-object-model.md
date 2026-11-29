# RFC-0005 — Object model: classes, interfaces, composition, and limited inheritance

- **Identifier:** RFC-0005
- **Status:** Draft
- **Author(s):** Pura-Lang maintainers (proposal); pending maintainer approval.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0015 (hybrid objects), ADR-0005 (types), ADR-0003/0007 (RC/cross-worker), ADR-0002
  (specialization), ADR-0014 (immutability)
- **Prerequisites (RFCs):** RFC-0001 (grammar), RFC-0003 (types); interacts with RFC-0004

## Maintainer review (2026-11-27) — direction approved, kept Draft

The hybrid model is approved. Guidelines (**C**/**EI**/**OF**):

- **(C)** records = **value** (structural equality, immutable by default); classes = **reference** (identity,
  RC). **A single `record` construct** initially (avoid duplicating struct/record without justification).
  Separate value semantics from the **physical representation** (the VM may use inline/boxing/sharing).
  Records are **sendable/zero-copy** only when **all fields** satisfy the cross-worker requirements
  **transitively** — shallow immutability is **not** enough.
- **(C)** Nominal typing predominates; **static dispatch when semantically safe**.
- **(C)** Classes are **`final` by default**; inheritance by **explicit declaration**; virtual methods and
  **explicit overrides**.
- **(C)** Prohibit multiple implementation inheritance; multiple interfaces; composition.
- **(EI)** **vtables** as the initial dynamic dispatch; **inline caching/devirtualization (OF)** later, with
  profiling. Devirtualization **does not** change override semantics.
- **(C)** **Structural** equality for records; **identity** for classes; custom equality, hashing; behavior of
  reference-typed fields. (Invariant I2.)
- **(C)** Formalize visibility/encapsulation/exports, constructors, field initialization, **base-init order**,
  null safety during construction. **Do not expose a partially initialized object** that violates type
  invariants.
- **(C)** Define the interaction of classes/records/interfaces with RC/cycles/transitive immutability/FFI/
  cross-worker.
- **(scope)** No advanced reflection, metaclasses, or complex metaprogramming for Beta. **Do not block the
  Language Core/VM:** specify contracts now, **implement progressively** per the roadmap. **Status: Draft.**

## Summary

Defines the **hybrid** object model: classes, interfaces, composition, and **limited single inheritance**,
with **structs/records** for data, favoring composition over inheritance and without fully reproducing
Java/C++/Delphi OOP.

## Motivation

ADR-0015 (the decision of greatest tension with the RAD audience) chose the hybrid. This RFC formalizes
encapsulation, dispatch, identity/equality, and the impact on RC, types, and bytecode.

## Problem

Welcome the RAD audience's habit of inheritance without the problems of deep hierarchies, and stay coherent
with RC (cycles), cross-worker (sendable), and gradual typing.

## Goals

- **Classes** (with limited single inheritance) + **interfaces** + **composition**.
- **structs/records** for efficient data (value vs reference to be defined).
- Define: encapsulation, constructors, **identity**, **equality**, **method dispatch**, polymorphism,
  **explicit override**, memory layout.
- **Prohibit multiple implementation inheritance**; no mandatory hierarchies for desktop components.

## Non-goals

- Multiple implementation inheritance; complex MRO.
- Reproducing Java/C++/Delphi OOP.
- Metaclasses / heavy reflection (deferrable/experimental).

## Specification (Draft)

```
interface Clickable { fn on_click() }
record Point { x: Int, y: Int }                 // data, immutable by default (ADR-0014)
class Button : Component, Clickable {           // 1 base + interfaces
    fn on_click() override { ... }              // explicit override
}
```

- **Inheritance:** at most **one** implementation base; multiple **interfaces**.
- **Composition** as the preferred reuse mechanism.
- **Dispatch:** static when the type is known (specialization, RFC-0002); dynamic via interface/virtual when
  needed.
- **Identity vs equality:** identity by reference; **structural** equality definable (records) — rules to
  formalize.
- **structs/records:** value vs reference semantics (Open questions) — affects RC and cross-worker (immutable
  records = `val`, sendable without copy).

## Examples

Valid/invalid in the corpus (ADR-0016). Invalid example:
```
class C : A, B { }   // error: multiple implementation inheritance is not allowed (use interfaces/composition)
```

## Alternatives considered

- **Pure composition + traits (no inheritance):** technically recommended, **rejected** in ADR-0015 for
  alienating the RAD audience.
- **Classes + classical inheritance:** rejected (deep-hierarchy problems).

## Dependencies

RFC-0001, RFC-0003; interacts with RFC-0004 (RC/object-graph cycles; sendable), RFC-0002 (dispatch/
specialization), the Desktop SDK (componentization).

## Architectural impact

Defines object representation, method tables, and the contract with RC and the VM. Object hierarchies are a
common source of **cycles** → coordinate with RFC-0004 (weak refs).

## Security impact

Encapsulation and explicit override reduce errors; mutable objects must not leak between workers
(RFC-0004/0007).

## Performance impact

Dynamic dispatch has a cost; favor static dispatch/specialization when the type is known (RFC-0002/0003).
Memory layout affects cache behavior.

## Compatibility

Versioned by edition (ADR-0017). Adding members vs breaking layout: policy to be defined.

## Testing strategy

Conformance (inheritance/override/interfaces), dispatch tests, equality/identity, object cycles (with
RFC-0004), property-based.

## Acceptance criteria

- Rules for inheritance/interfaces/composition, dispatch, identity/equality published.
- struct/record semantics (value vs reference) defined and coherent with RFC-0004.
- Explicit maintainer approval.

## Open questions

1. **structs/records:** value vs reference semantics; immutability default.
2. **Dispatch:** vtable vs inline caching; final/sealed by default?
3. **Structural equality** vs identity: rules and operators.
4. Visibility/encapsulation (public/private/module) — align with the module exports.
5. Interaction of inheritance with bytecode specialization (RFC-0002).

## References

ADR-0015/0005/0003/0007/0014; RAD-audience research; object-model research; PRINCIPLES.
