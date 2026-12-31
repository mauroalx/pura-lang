# Compilation Pipeline

**Status:** IMPLEMENTED (EXPERIMENTAL) — lexing, parsing, semantic analysis with modules, bytecode lowering,
encoding (format v13), verification, and execution.

## Objective

Describe how a source file flows through the implemented phases, the data each phase produces, and
the **phase gating** that stops the pipeline on errors.

## Phases (current)

| # | Phase | Crate | Input | Output | Diagnostics |
|---|-------|-------|-------|--------|-------------|
| 1 | Lexing | `pura-lexer` | UTF-8 source | tokens (ends with `Eof`) | `lexical:L0001..L0009` |
| 2 | Parsing | `pura-parser` | tokens | AST (`Program`, with `NodeId`) | `syntax:S0001..S0021` |
| 3 | Semantic analysis | `pura-sema` | AST | `Analysis { diagnostics, model }` | `semantic:E0001..E0064` |
| 4 | Lowering → bytecode | `pura-compile` | AST + `SemanticModel` | bytecode (then the evaluated inlining pass, [lowering-and-registers.md](lowering-and-registers.md#evaluated-inlining-experimental)) | IMPLEMENTED (M0.3) |
| 5 | Verification | `pura-bytecode` | bytecode | verified bytecode | IMPLEMENTED (M0.3) |
| 6 | Execution | `pura-vm` | bytecode | result / runtime error | IMPLEMENTED (M0.4) |

The driver for phases 1–3 is `pura_sema::check_source` (lex + parse + sema, merged diagnostics) and
`pura_parser::parse_source` (lex + parse). The flow:

```
check_source(name, src):
    (sf, parsed) = parse_source(name, src)     # phases 1–2
    diags = parsed.diagnostics
    if not diags.has_errors():                  # PHASE GATING
        diags += analyze(parsed.program).diagnostics   # phase 3
    return (sf, diags)
```

## Phase gating (NORMATIVE, MILESTONE_0 §10/§7)

- **Lexical or syntactic errors stop semantic analysis.** A malformed parse would otherwise produce
  cascading, misleading semantic noise, so sema runs only when phases 1–2 produced no errors.
- **Semantic errors block bytecode generation** (IMPLEMENTED): the `SemanticModel` is produced **only**
  when analysis has no errors, so the compiler cannot consume a partial/invalid model
  (MILESTONE_0 §12). A non-blocking **warning** (e.g. unreachable code, `E0019`) does not gate.
- **Errors block later phases; warnings do not** (ratified decision D2). There is no
  warnings-as-errors policy in M0.

## Diagnostics are phase-independent identities

Each diagnostic has a stable `category:code` (`lexical:`, `syntax:`, `semantic:`). The
implementation-independent conformance suites compare these identities, never the message text, so
wording can evolve without breaking tests. See [diagnostics.md](diagnostics.md).

## Determinism

Every phase is deterministic for a given input: the lexer and parser are sequential; `NodeId`s are
assigned by a deterministic counter; the semantic model's ordered tables are `Vec`s indexed by id.
The (future) compiler walks the ordered AST and only *looks up* facts in hash maps, so hash-map
iteration order never influences output.

## Known limitations

- The implemented language subset and its limitations are tracked in `docs/known-limitations.md`. Built-in
  collections (prelude `List`/`Map`/`Set`/`Weak` types, literals, index steps, members, `for` with
  `break`/`continue`) pass through every phase above: parsed into dedicated AST nodes, resolved and recorded in the
  semantic model, lowered to the format-v8 collection instructions, checked by the verifier and executed by the VM.

## References

- `docs/architecture/MILESTONE_0.md` §6/§7/§10/§12
- [lexer-and-parser.md](lexer-and-parser.md), [ast-and-semantic-model.md](ast-and-semantic-model.md),
  [diagnostics.md](diagnostics.md)
