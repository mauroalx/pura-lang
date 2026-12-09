# RFC-0007 — Module system, imports, and resolution

- **Identifier:** RFC-0007
- **Status:** Draft · **Alpha subset adopted (2026-12-08; ADR-0026)** — the normative Alpha module contract is the
  "Alpha subset" section at the end of this RFC; the rest of the RFC remains Draft.
- **Date:** 2026-11-27
- **Related ADRs:** ADR-0008 (static canonical resolution), ADR-0017 (manifest/version), ADR-0026 (Alpha module
  system)
- **Prerequisites (RFCs):** RFC-0001 (grammar), RFC-0003 (types)
- **Invariants:** I10 (compiler↔VM compatibility)

> **Alpha note.** The sections from "Maintainer review" to "Open questions" are the original Draft proposal and are
> preserved as research direction. Where they differ from the **Alpha subset** section at the end of this RFC (path
> syntax, aliases, manifests, identity, initialization), **the Alpha subset prevails** for the Alpha. In particular the
> Alpha has no manifest, no `@app/` alias, no `/`-separated or string paths, and no module initialization at run time.

## Maintainer review (2026-11-27) — direction approved, Draft

Contracts (**C**) / initial strategies (**EI**) / future (**OF**):

- **(C)** **`@app/`** = a reserved alias for the **logical root** of the application's modules (defined in the
  **manifest**, not necessarily the physical root). Additional aliases are declared in the manifest, with
  deterministic resolution and collision detection.
- **(EI/C)** A project manifest in **TOML** (schema to formalize); evaluate **`pura.toml`** (official name)
  and **`pura.lock`** (future lockfile). **Distinct** from the release manifest — independent schemas and
  responsibilities.
- **(C)** **Prohibit cycles** in the executable graph initially; a diagnostic shows the **full import chain**
  of the cycle. **(OF)** Future **type-only** dependencies if they do not create init cycles/ambiguity.
- **(C)** Implicit **`.pr` extension** when resolution is unambiguous; formalize explicit extensions,
  file/directory collisions, and invalid imports; **avoid multiple implicit fallback rules**.
- **(C)** **Private by default**, explicit public export; formalize selective imports, symbol aliases,
  namespaces, re-exports, conflicts.
- **(C)** **Physical vs logical identity:** a normalized physical path for location; a **stable logical
  identity** for compilation/cache/packaging/execution. **Do not** use absolute machine paths as a permanent
  identity. Identity considers package/version/resolved-dependency + the internal logical path.
- **(C)** **Deterministic** init order (including independent modules, init failure, **single init per
  execution context**). **Define "execution context":** isolated workers do **not** automatically share a
  module's mutable global state.
- **(C)** Minimize side effects at **top level**; explicit init for complex operations; no access to external
  resources during import resolution.
- **(C)** Local modules do **not** silently override the standard library.
- **(C)** Resolution security: path traversal, symlinks, root escape, case sensitivity, **Unicode
  normalization**, collisions, dependency confusion, external deps. Consistency across Linux / future
  platforms / packaged apps (detect case-insensitive collisions early).
- **(EI)** Cache integrated with RFC-0002 (content, transitive deps, exported interfaces, compiler version,
  bytecode format, options).
- **(scope)** **No** full package manager / remote resolution / dynamic imports in **Alpha**. Incremental
  implementation (local → relative → exports → stdlib → manifest/aliases → cache → packaging → external deps).
  Basic support **before Alpha**, **without blocking** the first bytecode execution. **Status: Draft.**

## Summary

**Static, canonical, deterministic** module resolution, independent of the execution directory, with a
dependency graph, cycle detection before execution, and a formally specified initialization order.

## Motivation

ADR-0008. Runtime resolution (Python-style) produces ambiguity — we want the opposite: predictable,
packageable, and statically analyzable.

## Problem

Resolve file-relative, root-relative, stdlib, and external-dependency imports, with a **canonical** module
identity, without depending on the CWD, handling cycles, collisions, symlinks, and case sensitivity.

## Goals

- **(C)** **Static/canonical/deterministic** resolution, independent of the CWD.
- **(C)** Support: file-relative, root-relative, stdlib, external deps.
- **(C)** Canonical module identity; **cache**; **single init per context**; **cycle detection before
  execution**; collisions; symlinks; case sensitivity.
- **(C)** Formally specified init order; minimized *module top-level* work.

## Non-goals

- **(OF/future)** **Dynamic** imports — without compromising packaging/static analysis.
- A full package manager (its own ecosystem RFC).
- Resolution required for the **first bytecode execution** (minimal core).

## Specification (Draft)

```
import std.json
import ./components/button         // file-relative
import @app/services/http          // project-root-relative (alias to be defined)
```

- **(C)** The dependency graph is built during analysis; **cycles are detected** and have an explicit policy
  (error vs partial binding — see Open questions).
- **(C)** Canonical identity = normalized path + symlink resolution; collisions reported.
- **(EI)** Per-module AST/bytecode cache (coordinate invalidation with RFC-0002).
- **(C)** Public/private visibility; unused imports diagnosed.

## Examples

Valid/invalid (cycle, nonexistent symbol, collision) in the corpus (ADR-0016).

## Alternatives considered

- Runtime resolution (Python) — rejected (ambiguity).
- MVS-like (Go) for external-dependency versions — to be evaluated in the ecosystem RFC.

## Dependencies

RFC-0001, RFC-0003. Interacts with packaging (ADR-0010), the manifest, and caching (RFC-0002).

## Architectural impact

Defines the loader, the graph, and the init order — the contract between compiler and runtime (I10).

## Security impact

Path traversal, module shadowing, dependency confusion; resolution **consistent between dev and packaged
app**. Untrusted imports: a permissioned policy (Deno as a reference).

## Performance impact

Early resolution + cache; avoid per-execution cost. To be measured.

## Compatibility

The manifest schema is versioned (ADR-0017).

## Testing strategy

Conformance: relative, absolute, transitive, duplicate, nonexistent, circular, invalid, symlinks, case
sensitivity; dev vs packaged.

## Acceptance criteria

- Rules for resolution, canonical identity, cycles, and init order published.
- Dev↔packaged consistency demonstrated.
- A basic system functional **before Alpha**.
- Explicit maintainer approval.

## Open questions

1. The root/directory **alias** scheme (`@app/…`?).
2. **Cycle** policy: error vs partial bindings vs deferred init.
3. The project **manifest** format (interacts with ADR-0017).
4. Implicit vs explicit file extensions.

## References

Module-system research (Node/Deno/Python/Go), ADR-0008/0017.

## Alpha subset — ratified and adopted (2026-12-08; ADR-0026) — AUTHORITATIVE

> **Authoritative and self-contained.** Normative Alpha contract for modules, imports and module resolution. Where the
> Draft body above differs, **this section prevails** for the Alpha. **Ratified/adopted ≠ implemented ≠ conformant.**
> The whole RFC remains Draft. The current implementation status is in the [feature matrix](../feature-matrix.md);
> the user-facing description is [language reference §16](../language-reference.md#16-modules-and-imports-alpha-a4--experimental).

**Model.** The module system is a **compile-time, logical** system. All modules of a program are resolved, analyzed
and compiled together into **one** bytecode module; the bytecode format does not change. There is **no module
initialization at run time**, no runtime loader and no linker: a module contributes only declarations (top-level
executable statements do not exist).

**Files and paths.** A module is one `.pr` source file inside a package. The logical path `a.b.c` denotes exactly the
file `<package root>/a/b/c.pr`. Directories are never modules; there is no index file and no search order. A missing
file is `module:M0001`. Every path segment and every package alias matches `[a-z][a-z0-9_]*`, has at most 64 bytes, and
is not a Windows reserved device name (`con`, `prn`, `aux`, `nul`, `com1`–`com9`, `lpt1`–`lpt9`); otherwise
`module:M0002`. The entry file's own name is not restricted.

**Grammar.** Import declarations precede every item of a module (`syntax:S0016` otherwise):

```
program          = { import_decl , terminator } , { item } ;
import_decl      = whole_import | selective_import | wildcard_import | reexport ;
whole_import     = "import" , module_path , [ "as" , ident ] ;
selective_import = "from" , module_path , "import" , import_item , { "," , import_item } , [ "," ] ;
wildcard_import  = "from" , module_path , "import" , "*" ;
reexport         = "pub" , selective_import ;
import_item      = ident , [ "as" , ident ] ;
module_path      = rooted_path | absolute_path | relative_path ;
rooted_path      = "@" , alias , "." , segment , { "." , segment } ;
absolute_path    = segment , { "." , segment } ;
relative_path    = "." , { "." } , segment , { "." , segment } ;
item             = [ "pub" ] , ( fn_decl | const_decl | record_decl | enum_decl ) ;
```

- `import`, `from`, `as` and `pub` are reserved words.
- A module path is written without whitespace or comments between its tokens (`@ lib.x`, `. .x`, `a . b`); otherwise
  `syntax:S0017`.
- `pub import …`, wildcard re-exports (`pub from P import *`), `import *`, string or operating-system paths, and `@alias`
  without a module are `syntax:S0017`.

**Path forms.**
- An **absolute** path `a.b` resolves from the root of the importing module's **own** package (inside a library, the
  library's root).
- A **relative** path starts with dots. With `k` leading dots, it starts in the importing module's logical directory
  and climbs `k − 1` levels: `.x` is a sibling, `..x` is in the parent directory. A relative path that would climb
  above the package root is `module:M0011`, decided before any source is read. The entry module's logical directory
  is its directory relative to the application root; if that directory is not a valid logical path, relative imports
  from the entry are `module:M0013`.
- A **rooted** path `@alias.a.b` resolves in the package that the importing package's alias names. Aliases are
  **importer-local** and are never part of a module's identity. An unknown alias is `module:M0004`. `@std` is
  reserved for the standard library and is `module:M0003` in this subset; `std` cannot be declared as an alias.

**Identity.**
- A module's identity is its **package plus its logical path**. Every spelling that normalizes to the same pair
  (absolute, relative, or through different aliases of one package) denotes the same module. Identity never contains
  an alias, an operating-system path, the working directory or a symbolic-link target.
- The entry module has an identity of its own and cannot be imported: an import that denotes the entry file's own
  logical location is `module:M0012` (decided logically, without file access).
- A declaration's identity is its module plus its name. Same-named declarations in different modules are distinct,
  and so are their nominal types. Aliases, re-exports and wildcard imports never create identities.
- Canonical module names, used in diagnostics and bytecode function names: `$entry`; `$app:a.b` for application
  modules; `name:a.b` for library modules. A function `f` of the entry module keeps its bare name; elsewhere it is
  `<canonical module name>.f`.
- Identity is logical. Two logical paths that reach one physical file (for example through a hard link) are two
  modules. On case-insensitive file systems the stored spelling of a file name is not verified; portable results are
  guaranteed only for files stored in lowercase.

**Packages and aliases.** The compiler receives a validated, offline description of the program: the entry file, a
registry of packages (the application package and library packages, each at most once) and each importing package's
alias map. Duplicate packages or aliases, invalid names and unknown alias targets are rejected before any source is
read (`module:M0010`). In this subset only the application package has aliases: a library cannot import the
application or another library, so cycles between packages cannot occur. The compiler itself never reads the file
system, the environment or the working directory; every source is read through a source provider.

**Visibility.**
- Declarations are **private to their module by default**. `pub` makes a function, constant, record or enum public.
  The fields of a `pub record` and the variants of a `pub enum` are public.
- Naming another module's private declaration, through an import or a qualified name, is `semantic:E0043`. Naming
  something a module neither declares nor re-exports is `semantic:E0044`.
- A `pub` declaration's **resolved** signature (parameter and return types, a constant's inferred type, field and
  payload types, nested type arguments and function-type components) may mention only public nominal types;
  otherwise `semantic:E0045`. A generic declaration is checked once, in its generic form.

**Re-exports.** `pub from P import X [as Y]` binds the public name `Y` (or `X`) to X's declaration. `X` must be public
in `P` (declared `pub` or itself re-exported); otherwise `semantic:E0043`. There are **no wildcard re-exports** and
**no default exports**.

**Names and precedence.**
- **Strong names** of a module are its top-level declarations, its explicitly imported names, its module aliases and
  its re-exported names. They are unique per namespace (types; values) within the module; a second binding is
  `semantic:E0046` at the later site. Importing the same module twice as a whole module, or twice by wildcard, is also
  `E0046`; a whole import, selective imports and one wildcard import of the same module may be combined.
- **Weak names** come from wildcard imports `from P import *`, which bind every public name of `P` (its `pub`
  declarations and named re-exports); private names are never bound.
- The prelude (`Option`, `Result`, `Error`, `Some`, `None`, `Ok`, `Err`) is an outer scope, not part of the module
  scope. Native functions are reserved globally and can be neither declared nor imported.
- **Lookup** of a simple name at module level, after local scopes:
  1. a strong name wins. If it hides a weak name with a different declaration, the warning `semantic:E0051` is
     reported once per name; the result never depends on import order;
  2. otherwise the weak candidates and the prelude candidate are collected, and candidates with the same declaration
     identity are merged. One candidate is the result; more than one is `semantic:E0047` (ambiguous) **at the use
     site**, listing at most 8 candidates in canonical order followed by `… and N more`; none is the existing
     unresolved-name error. A program that never uses an ambiguous name is valid.
- **Module aliases.** `import a.b` binds the alias `b`; `import a.b as c` binds `c`. A module alias cannot be
  shadowed by a declaration, parameter, local, pattern binding or closure name (`semantic:E0048`); a weak name equal
  to an alias is hidden (`E0051`). `m.x`, where `m` is an alias, is always qualified access to a public name of `m`:
  `m.f(…)`, `m.f` as a value, `m.K`, the types `m.T` and `m.T<A>`, the record literal `m.T { … }`, the enum constructor
  `m.E::V(…)` and the constant pattern `m.K` (which never binds). Enum-variant patterns are written bare and resolved
  against the scrutinee's enum type, wherever that enum is declared.

**Prelude shadowing is per module.** A strong name equal to a prelude item shadows it **in that module only**
(warning `semantic:E0041`). In a module that shadows the prelude type `Option`, `Result` or `Error`, any value whose
resolved type contains the intrinsic type of that name (from an imported function or constant, a generic
instantiation, a field, a pattern, a `?` operand, …) is `semantic:E0050`. Each prelude enum has one intrinsic identity
per program.

**Entry module and `main`.** The entry module contains exactly one top-level `fn main`: missing is
`semantic:E0001`, duplicated is `semantic:E0002`, and a `main` that is generic, takes parameters or does not return
`Unit` is `semantic:E0003`. Other modules need no `main`; a `main` declared in another module is an ordinary function.
Independently, the virtual machine admits as entry point only a plain (non-closure) function named `main`: none is
refused (`NoEntryPoint`, or `BadEntryPointKind` when only a closure body is named `main`), two or more is
`AmbiguousEntryPoint`, and a generic one or one that is not `() -> Unit` is `BadEntryPointSignature`. Structural bytecode verification itself does not require an entry point.

**Cycles.** The import graph must be acyclic. Every cycle, including a module importing itself, is `module:M0007`,
reported before semantic analysis, deterministically (starting at the cycle's smallest canonical module name). A
report shows at most 16 edges per cycle (the first 8, `… N more …`, the last 8) and at most 16 cycles; these are
presentation limits, not acceptance limits, and truncation is always marked.

**Order and determinism.** Modules are compiled in a canonical order: dependencies first, ties broken by canonical
name, the entry last. Identical inputs (packages, aliases, source bytes, entry and limits) yield byte-identical
bytecode, independent of where the project is stored. Diagnostics are reported in a deterministic order that does not
depend on import order, traversal order or file-system order.

**Resource limits.** Every module-system cost is charged, with checked arithmetic, **before** the work it pays for;
exhaustion is `module:M0008` naming the dimension, and compilation fails closed. The values below are **provisional
defaults** and may be revised; each is configurable by an embedding tool within `[1, ceiling]` (out-of-range values
are rejected, never clamped). `pura run` uses the defaults.

| Dimension | Default | Ceiling |
|---|---|---|
| packages (application and libraries) | 256 | 4,096 |
| package aliases | 1,024 | 65,536 |
| modules discovered (entry included) | 4,096 | 65,536 |
| bytes of one source file | 16 MiB | 64 MiB |
| bytes of all source files together | 64 MiB | 256 MiB |
| import declarations, all modules | 65,536 | 1,048,576 |
| segments of one module path (as written and after normalization) | 32 | 256 |
| distinct module lookups that failed | 64 | 4,096 |
| import binding work (name associations, wildcard expansion) | 1,048,576 | 16,777,216 |
| name-binding bytes (bytes of names propagated into other modules' scopes) | 64 MiB | 1 GiB |
| declaration-name bytes (program-wide names `<module>.<name>` of non-entry declarations, per copy the compiler keeps) | 64 MiB | 1 GiB |
| resolution work (normalization, lookups, graph, ambiguous-name lookups) | 4,194,304 | 67,108,864 |

The existing compilation-wide diagnostic budget (100) applies to the whole program, not to each module.

**Source access.** Sources are read only through a source provider, with an explicit byte bound per read. The Linux
provider used by `pura run` resolves every path beneath an authorized package root with kernel-enforced confinement
(no symbolic links, no magic links, no escape, no mount crossing), opens only regular files, reads at most the bound,
and fails closed when the required kernel facilities are missing (`module:M0014`). It is path-resolution
confinement, **not a sandbox** and not an atomic snapshot of the project. Guarantees, non-guarantees and failure
mapping: [internals/source-provider.md](../internals/source-provider.md).

**Diagnostics.**

| Code | Meaning |
|---|---|
| `syntax:S0016` | import declaration after an item |
| `syntax:S0017` | malformed module path, `pub import`, wildcard re-export |
| `module:M0001` | module not found |
| `module:M0002` | invalid path segment or alias |
| `module:M0003` | `@std` is not available |
| `module:M0004` | unknown package alias |
| `module:M0005` | source file rejected (symbolic link, not a regular file, permission, …) |
| `module:M0006` | source is not valid UTF-8 |
| `module:M0007` | import cycle |
| `module:M0008` | module-system resource limit reached |
| `module:M0010` | invalid resolver input (packages, aliases) |
| `module:M0011` | relative path climbs above its package root |
| `module:M0012` | the entry module cannot be imported |
| `module:M0013` | relative import from an entry whose directory is not a valid logical path |
| `module:M0014` | a required kernel facility is unavailable |
| `semantic:E0043` | private declaration of another module |
| `semantic:E0044` | the module has no such public item |
| `semantic:E0045` | public declaration exposes a non-public type |
| `semantic:E0046` | duplicate strong name or duplicate import |
| `semantic:E0047` | ambiguous name at use |
| `semantic:E0048` | module alias shadowed |
| `semantic:E0050` | intrinsic prelude value in a module that shadows its type |
| `semantic:E0051` | wildcard-imported name hidden (warning) |

`semantic:E0049` is reserved for a future unused-import diagnostic and is not emitted.

**Compatibility with single-file programs.** A program without imports behaves as before, except: `import`, `from`,
`as` and `pub` are reserved words; an entry file larger than 16 MiB is rejected; a `record` or `enum` named `Int`,
`Float`, `Bool`, `String` or `Unit` is `semantic:E0021`; a `const` named like a generic function is `semantic:E0005`;
a generic `main` is `semantic:E0003` and is refused by the virtual machine; prelude-shadowing messages say "module";
a bytecode module with two plain `main` functions is refused as an ambiguous entry; a symbolic-link entry file is
rejected; and source files are loaded only where a source provider exists.

**Non-goals (Alpha).** A package manager; manifests and lockfiles; versions and multi-version coexistence; registries;
remote or dynamic imports; imports by physical path; default exports; wildcard re-exports; cycles; a linker; a runtime
module loader; module initialization at run time; dependencies between library packages.
