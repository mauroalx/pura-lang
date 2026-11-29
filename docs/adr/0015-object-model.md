# ADR-0015 — Object model: hybrid (classes + interfaces + composition, limited single inheritance)

- **Status:** Accepted (directional) — 2026-11-27. `Blocking` (the decision of greatest tension with the RAD
  audience; the maintainer chose the **hybrid**).

## Decision

A **hybrid** model: **classes + interfaces + composition + limited single inheritance**. **Composition is
prioritized over inheritance.**

## Conditions (approved — object-model-RFC scope)

1. **Prohibit multiple implementation inheritance**; avoid **mandatory hierarchies** for desktop components.
2. Evaluate **structs/records** for efficient data representation.
3. Define: encapsulation, constructors, **object identity**, equality, **method dispatch**, polymorphism,
   **explicit override**, interfaces, **memory layout**.
4. Evaluate the impact on **RC, circular references, gradual typing, bytecode specialization, and cross-worker
   safety**.
5. **Do not** fully reproduce the OOP of Java, C++, or Delphi.

## Dependencies

ADR-0005 (types), ADR-0003/0007 (RC/cross-worker), ADR-0002 (bytecode specialization), ADR-0013 (syntax), the
Desktop SDK (componentization). **Requires the object-model RFC.**
