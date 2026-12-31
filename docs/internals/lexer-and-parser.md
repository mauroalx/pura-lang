# Lexer and Parser

**Status:** IMPLEMENTED (M0 subset). Crates: `pura-lexer`, `pura-parser`. Spec: RFC-0001 (grammar),
`docs/spec/grammar-m0.ebnf`, ADR-0021 (hand-written lexer), `MILESTONE_0.md` §6.

## Lexer (`pura-lexer`)

### Objective

Turn UTF-8 source into a token stream with precise **byte-offset** spans and lexical diagnostics.

### Decision (NORMATIVE, ADR-0021 / Reuse First)

A **hand-written** lexer (no external dependency) was chosen over `logos` for full control of byte
spans (T-N) and diagnostics; `logos` is kept in reserve for a future performance need. This is a
deliberate, documented trade-off, not a performance claim.

### Internals

- The lexer walks the source with a byte cursor kept at character boundaries; `offset()` is that cursor.
- `lex(src) -> Lexed { tokens, strings, diagnostics }`; the stream always ends with `Eof`.
- Token kinds (`TokenKind`): keywords (`fn/let/var/const/if/else/while/return/true/false`, and among the later
  additions `for/in/break/continue` and `import/from/as/pub`),
  `Ident`, `Int(i64)`, `IntMinMag`, `Float(f64)`, `Str(index)`, punctuation/operators, `Eof`. Tokens are small and
  copyable: an identifier's text is the source text at its span, and a string literal's decoded value (escapes
  resolved) is `Lexed::strings[index]`, which the parser moves into the syntax tree.
- **Integer literals are parsed by magnitude (`u64`)**: a value `== i64::MAX + 1` becomes the
  special `IntMinMag` token, so `-9223372036854775808` (`i64::MIN`) is representable while the bare
  positive literal is a range error. Sign folding is the parser's job (T-B/T-C).
- ASCII identifiers only in M0 (`KL-0001`); Unicode is allowed in strings and comments.

### Diagnostics (stable codes)

`L0001` unexpected character · `L0002` unterminated string · `L0003` invalid escape · `L0004`
integer out of `i64` range · `L0005` (retired: a lone `&`/`|` before the bitwise operators existed; no longer produced and never reused) · `L0007` exponent without digits · `L0008`
invalid float literal: malformed, or a value that rounds to infinity (`1e400`; the largest finite value is accepted,
and a value below the smallest subnormal rounds to a subnormal or to zero). · `L0009` malformed numeric literal: a
radix prefix without digits, a character that is not a digit of the radix (`0x1G`), or a `_` separator that does not stand
between two digits. Radix literals (`0x`/`0o`/`0b`) and separators are scanned by one digit routine (`scan_digits`); raw
strings (`r#"..."#`) are matched against the `#` run after each `"` only, so lexing stays linear in the literal's length.

## Parser (`pura-parser`)

### Objective

Build the AST from the token stream, with deterministic precedence/associativity and error recovery.

### Strategy (NORMATIVE, MILESTONE_0 §6)

- **Recursive descent** for items/statements + a **Pratt parser** for expressions (deterministic
  binding powers, T-K; all binary operators are left-associative).
- **Shifts from adjacent tokens.** The lexer has no `<<`, `>>` or `>>>` token. In binary-operator position the
  expression parser reads two `<`, or two or three `>`, whose spans are adjacent (no space, comment or line break
  between them) as one shift operator (`Parser::peek_bin_op`; the longest run of at most three). So nested type
  arguments (`List<List<Int>>`, `f::<List<Int>>(x)`), which the type parser reads token by token, never need a token to
  be split, and `a > > b` stays two comparisons (a syntax error). `&`, `|`, `^` and `~` are single-character tokens.
- **Statement termination** is deterministic: `;` **or** a newline **or** `}`/`EOF` (no JavaScript
  ASI ambiguity). Newline detection uses `SourceFile::different_lines` over byte offsets.
- **Error recovery** by synchronization to the next statement/item boundary.
- **Syntax depth limit** `MAX_SYNTAX_DEPTH = 256` (T-O): `enter()`/`leave()` guard every recursive
  descent so malformed deeply-nested input yields `S0007` instead of a stack overflow.
- **Chains are not nesting.** Three forms are built by loops and hold no depth level: left-associative
  binary-operator chains (`a + b + c`), field-access chains (`r.a.b`) and `else if` chains. Their syntax trees are
  as deep as they are long, so every consumer follows them with a loop, never with recursion along the chain:
  the parser (`else if`), semantic analysis (expression typing, return analysis, lvalue roots), constant
  evaluation, lowering (including `&&`/`||` and field write-back), `to_sexpr`, and the destructors of `Expr` and
  `ElseBranch` (which detach boxed children into a worklist). Call suffixes (`f(a)(b)`) do hold depth levels.
  A new stage that walks the syntax tree must do the same; `crates/pura-cli/tests/chain_stack_safety.rs` runs
  the whole pipeline on such chains on a 1 MiB stack. Loops remove the stack limit, not the cost: a stage whose
  output grows faster than its input (field write-back is quadratic in the path length) must charge that output
  against a budget before producing it — lowering charges every emitted instruction against the program's
  instruction limit.

### Node identity (M0.3)

The parser assigns a deterministic `NodeId` to each `Expr` and `Ident` as it constructs them (a
monotonic counter). A `Name` expression reuses its inner `Ident`'s id. The node count is bounded by
the token count, itself bounded by the `u32` byte-offset span invariant — a *justification* for why
overflow is not expected, **not a proof** that removes the guard: the counter uses `checked_add` and,
on the (unreachable in practice) exhaustion of the `u32` space, reports a **controlled** `S0008`
diagnostic once (the parse is then in error) instead of panicking or wrapping. See
[ast-and-semantic-model.md](ast-and-semantic-model.md).

### Diagnostics (stable codes)

`S0001` non-item at top level · `S0002` identifier expected · `S0003` expected token · `S0004`
expression expected · `S0005` missing statement terminator · `S0006` type expected · `S0007`
maximum syntax depth exceeded · `S0008` program too large (AST node-id space exhausted) · `S0012` closure literal
called directly (parenthesize it) · `S0013` statement starting with `fn` (nested function items are not supported) ·
`S0018` list and map entries mixed in one literal · `S0019` malformed empty map literal (write `[:]`) · `S0020`
`break`/`continue` followed by a value or label · `S0021` malformed `for` header.

**Collections.** A collection literal is `[]`, `[:]`, `[e, …]` or `[k: v, …]` (trailing comma allowed; the first
entry decides list or map), with record literals unrestricted inside the brackets. An index suffix `e[i]` binds like
a call suffix and holds one syntax-depth level; it must start on the same line as its operand (a line-initial `[`
starts a new statement). `e[i] = v` is the statement `SetIndex`. `for x in e { … }` and `for a, b in e { … }` parse
the iterable with record literals restricted, as an `if`/`while` head; `break` and `continue` take no value and no
label. `from` is a keyword everywhere except as the member name of a type path, where it is admitted as an identifier
so that the prelude associated function `Set::from` can be written.

A closure literal is parsed in expression position. Its nesting counts against the syntax-depth guard through its
body's block, like any other block-bodied construct inside an expression.

## Data structures

- `Token { kind, span }`, `Lexed { tokens, strings, diagnostics }`.
- Identifier and type names in the syntax tree are a shared `Name`: the parser interns them per file, so every
  occurrence of a name points to one copy of its text. Finished lists are boxed slices or exactly sized vectors, and
  rare large expression and statement payloads are boxed, so the common nodes stay small.
- `Parsed { program, diagnostics }`; `parse_source(name, src) -> (SourceFile, Parsed)`.

## Invariants

- Every token and node carries a byte-offset `Span`.
- The i64::MIN boundary is handled without overflow (magnitude parsing + parser sign folding).
- Deeply nested input never overflows the stack (depth guard).

## Testing

Unit tests next to each crate; implementation-independent fixtures in `conformance/parser/`
(`.pr` + `.expected`, golden S-expressions for OK and `category:code` subsets for ERR). The depth
limit, i64::MIN boundaries, and multiline statement termination each have explicit tests.

## References

RFC-0001, ADR-0021, `docs/spec/grammar-m0.ebnf`, `MILESTONE_0.md` §3/§6, `KL-0001`.
