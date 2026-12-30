# Modules: resolution and name binding

A program can span several modules. Three stages handle them.

| Stage | Crate | Input | Output |
|---|---|---|---|
| Module resolution | `pura-modules` | the entry file, the packages and their aliases, read through `PackageSource`/`EntrySource` | the module graph: canonical identities, parsed modules, import targets, cycle diagnostics, the canonical order |
| Name binding | `pura-sema` (`modules`) | the parsed modules in canonical order, with their import targets | one scope per module |
| Semantic analysis | `pura-sema` | the modules and their scopes | one semantic model for the whole program |

The resolver never touches a filesystem. `pura run` reads every source, the entry file included, through the
[source provider](source-provider.md). The modules are then lowered together into one bytecode module (format v12):
declarations outside the entry module are named `<canonical module>.<name>`, and only a plain function named `main`
can be the application entry point (more than one is rejected as ambiguous; a generic `main` is rejected).

## Identity

- A module is identified by its package plus its logical path. The entry module has its own identity.
- Module identities are written canonically:
  - `$entry` for the entry module;
  - `$app:a.b` for modules of the application package;
  - `name#disambiguator:a.b` for modules of library packages.
- A declaration is identified by its module and its name. Its program-wide name is:
  - the bare name, in the entry module;
  - `<canonical module>.<name>`, everywhere else.

  This is why two modules' declarations of the same name are different nominal types.
- Aliases, re-exports and wildcard imports never create identities. Every path to a declaration denotes that one
  declaration.

## Scopes

Each module has two namespaces, as a single file does:
- **types:** records and enums;
- **values:** functions and constants.

| Name kind | Source | Rule |
|---|---|---|
| **strong** | the module's declarations, explicit imports (`from m import x`, `from m import x as y`) and named re-exports (`pub from m import x`) | Unique per namespace; a second binding is `E0046`. |
| **weak** | wildcard imports (`from m import *`) | Bind every public name of `m`. A strong name or a module alias hides a weak name (warning `E0051`, once per name). The same declaration reached through several paths is one candidate. Different declarations, or a weak name and a prelude item, are ambiguous **at use** (`E0047`); a program that never uses such a name is valid, so a dependency that adds an export affects only the users of that name. |
| **module alias** | `import a.b` binds `b`; `import a.b as c` binds `c` | `m.x` names the public item `x` of the aliased module. The parser joins `m.x` into one name only after an alias of the same file, so a file without imports parses exactly as before. A declaration, parameter, local, pattern binding or closure named like an alias is `E0048`. |

**Visibility:**
- Declarations are private unless marked `pub`.
- Naming another module's private declaration is `E0043`; naming an item a module does not export is `E0044`.
- A `pub` declaration's resolved signature may only mention public nominal types (`E0045`). This covers:
  - parameter and return types, and a constant's type;
  - field and payload types;
  - nested type arguments and function-type components.

  A generic declaration is checked in its generic form, so an importer may instantiate it with its own private
  types.

**Prelude:**
- A strong name spelled like a prelude item shadows it in that module only (warning `E0041`).
- The prelude enums are registered once per program, if any module leaves them unshadowed.
- A module that shadows `Option`, `Result` or `Error` rejects every value whose type contains the intrinsic type of
  that name (`E0050`), whatever its source: an imported function or constant, a generic instantiation, a field, a
  pattern binding or the `?` operand.

**Pattern matching:** variant patterns may name variants without qualification, resolved against the scrutinee's
enum, so matching an imported enum needs no qualified form. A type-qualified variant pattern `m.Type::Variant` (or
`Type::Variant` for an imported or local enum) resolves `Type` like a constructor's enum name and must name the
scrutinee's enum declaration itself: a same-named enum of another module is a different type and is rejected. A
qualified constant pattern `m.K` must name a public constant; it never binds a variable.

## Resource accounting

Every cost is charged before the work it pays for. Exhaustion is `module:M0008`, and the analysis fails closed.

| Work | Charged as |
|---|---|
| Name binding | one unit per selective item and per re-export (plus one per namespace bound); the target's export-table size plus one for each wildcard import and each module alias (whose qualified names are all bound); one unit per wildcard candidate examined. A module's own declarations are not charged: their number is bounded by the parsed source, and a program without imports pays no binding work |
| Ambiguous lookups | the number of candidates, at every use of an ambiguous name |

Ambiguity diagnostics list at most eight candidates, then `… and N more`.

The private-in-public and intrinsic-type checks examine each closed type once per program (memoized, iteratively).
Each binding is materialized once per declaration kind (types, functions, constants), so the materialization work is
at most three times the charged binding work.
