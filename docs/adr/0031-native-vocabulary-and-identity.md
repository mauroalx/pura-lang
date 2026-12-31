# ADR-0031 — Native vocabulary, typed results and catalog identity

- **Status:** Accepted — 2026-12-31. *Accepted is not the same as integrated or conformant.*
- **Related:** ADR-0030 (format 13).
- **Language:** English (canonical).

## Context

The native catalog described signatures with a small fixed set of forms (leaves, `Option`/`Result` of leaves, collection
members). It could not express results such as `List<String>` or `Result<Option<String>, Error>`, opaque values owned by
the library, or members of types other than collections, and natives were identified by catalog index alone.

## Decision

- **One compositional vocabulary (`Shape`)** for parameters and results: leaves (`Int`, `Float`, `Bool`, `String`, `Unit`,
  `Error`), type parameters, collections over shapes, and the prelude `Option`/`Result` over shapes in results. There is no
  "any value" shape and no function shape: natives never receive Pura callbacks and never re-enter the VM. Malformed
  signatures are refused when the catalog is built.
- **Typed result construction.**
  - A native describes a composite result as a value tree that names no type and carries no heap value, handle or function.
  - The VM builds it against the **declared** result type, node by node, charging the work before the first object and
    admitting each list for its exact length.
  - A tree of the wrong shape at any level is refused as an integrity failure before the value exists, and everything
    built for it is released.
- **Opaque types.**
  - *Value* types declare exactly their capabilities (equality and printing today) and their payload representation (text
    or bytes). A payload of another representation is refused before allocation; a bytes-represented type cannot declare
    printing. Declaring hashing or ordering is refused until the VM supports them.
  - *Resource* types are the existing handle types, with their acquisition, disposal and `using` lifecycle.
  - Each opaque type is a distinct type in the analyser, the verifier and the VM; an opaque value of another type is
    refused at every native boundary.
- **Identity.** Every native and catalog type has a qualified name and a contract version, bound by the format-13 imports
  section (ADR-0030). The frozen catalog text includes the versions, so changing one is an explicit change.
- **Member owners.** Catalog members belong to an owner type (a collection, `String`, a primitive, `Error`, `Option`,
  `Result`, an opaque or handle type) and are found by owner and name. Program syntax currently reaches collection members
  only.

## Consequences

- The verifier checks declared native signatures. Concrete argument values of plain natives are checked at run time,
  before the native's own work; static verification of those arguments may be added later.
- The vocabulary is the extension mechanism for library natives. The library APIs themselves are defined separately.
