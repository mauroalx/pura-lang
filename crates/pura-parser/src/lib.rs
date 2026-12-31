//! Parser for the Milestone 0 subset of Pura-Lang.
//!
//! Strategy (ADR-0013-review / MILESTONE_0 §6): **recursive descent** for items/statements +
//! a **Pratt parser** for expressions (deterministic precedence/associativity, T-K).
//! Statement termination: **`;` OR newline OR `}`/EOF** (deterministic, no ASI magic — §6).
//! Preserves the lexer's **spans** through to the AST (T-N). Independent of VM/SDK/stdlib
//! (T-S). Error recovery by synchronization.
//!
//! Normative M0 EBNF: `docs/spec/grammar-m0.ebnf`.

use pura_ast::{
    BinOp, Block, ClosureLit, ConstDecl, ElseBranch, EnumDecl, Expr, FieldDecl, FieldInit,
    FnTypeRef, FuncDecl, GenericParam, Ident, ImportDecl, ImportItem, ImportKind, Item, MatchArm,
    MatchBody, MemberDecl, ModulePath, NodeId, Param, PathRoot, Pattern, Program,
    QualifiedVariantPattern, RecordDecl, Stmt, TypeRef, UnOp, VariantDecl, Visibility,
};
use pura_diagnostics::{Category, Diagnostic, Diagnostics, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_lexer::{lex_with_base, lex_with_budget, Lexed, Token, TokenKind};
use pura_span::{SourceFile, Span};

/// Result of parsing.
pub struct Parsed {
    pub program: Program,
    pub diagnostics: Diagnostics,
}

/// Lexes and parses `src`, merging lexical and syntactic diagnostics (default compilation budget).
#[must_use]
pub fn parse_source(name: impl Into<String>, src: impl Into<String>) -> (SourceFile, Parsed) {
    parse_source_with_budget(name, src, DEFAULT_DIAGNOSTIC_BUDGET)
}

/// Lexes and parses `src` under an explicit compilation-wide diagnostic budget.
///
/// The lexer and parser already share one collector; this threads the **remaining** shared budget into
/// it so the lex+parse stage draws on the single compilation-wide budget rather than a fresh per-stage
/// one. `parse_source` is the default-budget form.
#[must_use]
pub fn parse_source_with_budget(
    name: impl Into<String>,
    src: impl Into<String>,
    budget: usize,
) -> (SourceFile, Parsed) {
    let sf = SourceFile::new(name, src);
    let Lexed {
        tokens,
        strings,
        diagnostics: mut diags,
    } = lex_with_budget(&sf.src, budget);
    let program = Parser::new(&sf, tokens, strings, &mut diags).parse_program();
    (
        sf,
        Parsed {
            program,
            diagnostics: diags,
        },
    )
}

/// One parsed file of a multi-file compilation (A4).
pub struct ParsedUnit {
    pub parsed: Parsed,
    /// The `NodeId` to give the next unit, so `NodeId`s stay unique across every file of the compilation.
    pub next_node_id: u32,
}

/// Lexes and parses `sf` as one file of a multi-file compilation (A4). Spans are global: `base` is the file's base in
/// the shared offset space and MUST come from `pura_span::SourceSet::add` (which guarantees `base + len` fits in
/// `u32`). `NodeId`s start at `first_node_id`. With `base == 0` and `first_node_id == 0` the program and diagnostics
/// are exactly those of [`parse_source_with_budget`].
#[must_use]
pub fn parse_unit(sf: &SourceFile, base: u32, first_node_id: u32, budget: usize) -> ParsedUnit {
    let Lexed {
        tokens,
        strings,
        diagnostics: mut diags,
    } = lex_with_base(&sf.src, budget, base);
    let mut parser = Parser::new(sf, tokens, strings, &mut diags);
    parser.base = base;
    parser.next_node_id = first_node_id;
    let program = parser.parse_program();
    let next_node_id = parser.next_node_id;
    ParsedUnit {
        parsed: Parsed {
            program,
            diagnostics: diags,
        },
        next_node_id,
    }
}

/// Maximum syntactic nesting depth (T-O / MILESTONE_0 §11): guards the recursive parser
/// against stack overflow on malformed input (e.g. `((((((...`).
const MAX_SYNTAX_DEPTH: u32 = 256;

struct Parser<'a> {
    sf: &'a SourceFile,
    toks: Vec<Token>,
    /// The decoded string literals ([`TokenKind::Str`] indexes them); each is moved out when its token is parsed.
    strings: Vec<String>,
    /// Identifier texts already seen in this file, shared by every occurrence.
    names: std::collections::HashSet<pura_ast::Name>,
    pos: usize,
    diags: &'a mut Diagnostics,
    /// Current nesting depth (recursive expressions/blocks).
    depth: u32,
    /// True if the limit was already reported (avoids a repeated diagnostic).
    depth_reported: bool,
    /// Monotonic counter for deterministic `NodeId` assignment (M0.3).
    next_node_id: u32,
    /// Set once if the `NodeId` space is exhausted (reported via `S0008`).
    node_overflow: bool,
    /// When true, a bare `TypeName { … }` is NOT parsed as a record literal (NA-04). Set while parsing
    /// an `if`/`while` head, where `{` opens the block; reset inside parentheses / call args / a record
    /// literal's own field values, so `(TypeName { … })` and `f(TypeName { … })` still work.
    restrict_record_lit: bool,
    /// Base of this file in the global offset space (A4); token spans are global, the `SourceFile` is file-local.
    base: u32,
    /// The module aliases this unit's whole-module imports bind (A4). A use `m.x` where `m` is one of them is a
    /// qualified name, parsed as one identifier `m.x`; module aliases cannot be shadowed, so this is decided here.
    aliases: Vec<String>,
}

impl<'a> Parser<'a> {
    fn new(
        sf: &'a SourceFile,
        toks: Vec<Token>,
        strings: Vec<String>,
        diags: &'a mut Diagnostics,
    ) -> Self {
        Parser {
            sf,
            toks,
            strings,
            names: std::collections::HashSet::new(),
            pos: 0,
            diags,
            depth: 0,
            depth_reported: false,
            next_node_id: 0,
            node_overflow: false,
            restrict_record_lit: false,
            base: 0,
            aliases: Vec::new(),
        }
    }

    /// Whether global offsets `a` and `b` are on different lines of this file (statement termination, T-A/§6).
    fn lines_differ(&self, a: u32, b: u32) -> bool {
        self.sf
            .different_lines(a.saturating_sub(self.base), b.saturating_sub(self.base))
    }

    /// Allocates a fresh, unique `NodeId`. Assignment is deterministic (driven only by the
    /// deterministic parse order) and collision-free (the counter never repeats).
    ///
    /// **Overflow protection (explicit, controlled — not a panic).** In practice the node count
    /// is bounded by the token count, itself bounded by the `u32` byte-offset span invariant
    /// (source < 4 GiB), so this counter is not expected to overflow. That bound is a
    /// *justification*, **not a proof**, so it does not replace the guard: should the `u32` space
    /// ever be exhausted, we report a `S0008` diagnostic once (MILESTONE_0 §11 limits) — a
    /// controlled failure that puts the parse in error, so no (possibly id-colliding) semantic
    /// model is built on it — rather than panicking or silently wrapping the counter.
    fn fresh(&mut self) -> NodeId {
        match self.next_node_id.checked_add(1) {
            Some(next) => {
                let id = self.next_node_id;
                self.next_node_id = next;
                NodeId(id)
            }
            None => {
                if !self.node_overflow {
                    self.node_overflow = true;
                    let span = self.peek_span();
                    self.error(
                        "S0008",
                        "program too large: AST node-id space (u32) exhausted",
                        span,
                    );
                }
                // Sentinel: the parse is already in error, so this id is never consumed by a
                // (gated-off) semantic model.
                NodeId(u32::MAX)
            }
        }
    }

    /// Enters a recursive level; returns `false` if the limit is exceeded (T-O). On the failure path
    /// the depth increment is **restored** before returning, so a failed `enter()` is net-zero and the
    /// caller — which returns without a matching `leave()` — does not leak depth (correct `enter()`/
    /// `leave()` symmetry; deep-nesting guard).
    fn enter(&mut self) -> bool {
        self.depth += 1;
        if self.depth > MAX_SYNTAX_DEPTH {
            if !self.depth_reported {
                self.depth_reported = true;
                self.error("S0007", "maximum syntax depth exceeded", self.peek_span());
            }
            self.depth -= 1;
            false
        } else {
            true
        }
    }

    fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    // ---- token utilities --------------------------------------------------------------

    fn peek(&self) -> &TokenKind {
        &self.toks[self.pos.min(self.toks.len() - 1)].kind
    }

    fn peek_span(&self) -> Span {
        self.toks[self.pos.min(self.toks.len() - 1)].span
    }

    fn at_eof(&self) -> bool {
        matches!(self.peek(), TokenKind::Eof)
    }

    fn bump(&mut self) -> Token {
        let t = self.toks[self.pos.min(self.toks.len() - 1)];
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }

    /// The binary operator at the current position: the operator, its left binding power and the number of tokens it
    /// spans. The shifts are not tokens: `<<` is two `<` and `>>` / `>>>` two / three `>` whose spans are **adjacent**
    /// (no space, comment or line break between them), so `a > > b` stays two comparisons (a syntax error), and nested
    /// type arguments (`List<List<Int>>`, parsed by the type parser, never here) keep closing with separate `>` tokens.
    /// The longest adjacent run of at most three is taken.
    fn peek_bin_op(&self) -> Option<(BinOp, u8, usize)> {
        let adjacent = |i: usize, kind: TokenKind| {
            let at = |j: usize| &self.toks[(self.pos + j).min(self.toks.len() - 1)];
            self.pos + i < self.toks.len()
                && at(i).kind == kind
                && at(i - 1).span.hi == at(i).span.lo
        };
        match self.peek() {
            TokenKind::Lt if adjacent(1, TokenKind::Lt) => Some((BinOp::Shl, BP_SHIFT, 2)),
            TokenKind::Gt if adjacent(1, TokenKind::Gt) => {
                if adjacent(2, TokenKind::Gt) {
                    Some((BinOp::UShr, BP_SHIFT, 3))
                } else {
                    Some((BinOp::Shr, BP_SHIFT, 2))
                }
            }
            k => bin_op(k).map(|(op, bp)| (op, bp, 1)),
        }
    }

    /// The kind of the token after the current one (the end-of-file token at the end).
    fn peek_second(&self) -> &TokenKind {
        &self.toks[(self.pos + 1).min(self.toks.len() - 1)].kind
    }

    /// Whether the current token is the identifier `word` (a contextual word, not a reserved one).
    fn at_contextual(&self, word: &str) -> bool {
        matches!(self.peek(), TokenKind::Ident) && self.ident_text(self.peek_span()) == word
    }

    /// End (byte hi) of the last consumed token.
    fn prev_hi(&self) -> u32 {
        if self.pos == 0 {
            self.base
        } else {
            self.toks[self.pos - 1].span.hi
        }
    }

    fn eat(&mut self, k: &TokenKind) -> bool {
        if self.peek() == k {
            self.bump();
            true
        } else {
            false
        }
    }

    fn error(&mut self, code: &'static str, msg: impl Into<String>, span: Span) {
        self.diags
            .push(Diagnostic::error(Category::Syntax, code, msg, span));
    }

    /// Synchronizes after an error: advances to a safe statement/item boundary.
    /// Forces at least one token of progress after a recovery iteration that consumed nothing, so a
    /// recovery loop cannot spin forever (deep-nesting guard). It is called by each recovery loop with the
    /// position captured **before** the whole iteration (the parse attempt *and* `synchronize()`): if
    /// neither advanced, the cursor is sitting on a token that the enclosing context cannot otherwise
    /// make progress on (e.g. a stray `}` at the top level, or an invalid leading token), so consume
    /// one. Crucially, when the failed parse already advanced (it consumed part of a malformed
    /// construct) this does **not** fire, so valid following constructs are not swallowed.
    fn force_progress_if_stuck(&mut self, before: usize) {
        if self.pos == before && !self.at_eof() {
            self.bump();
        }
    }

    /// Skips the rest of a rejected import declaration: every token on the line it ends on (up to a `;`). Its tail
    /// (for example `import x` after a malformed `from` path) is never parsed as a declaration of its own.
    fn skip_rest_of_declaration(&mut self) {
        while !self.at_eof() && !self.lines_differ(self.prev_hi(), self.peek_span().lo) {
            if self.eat(&TokenKind::Semi) {
                return;
            }
            self.bump();
        }
    }

    fn synchronize(&mut self) {
        while !self.at_eof() {
            match self.peek() {
                TokenKind::Semi => {
                    self.bump();
                    return;
                }
                TokenKind::RBrace
                | TokenKind::KwFn
                | TokenKind::KwLet
                | TokenKind::KwVar
                | TokenKind::KwConst
                | TokenKind::KwIf
                | TokenKind::KwWhile
                | TokenKind::KwReturn
                | TokenKind::KwUsing
                | TokenKind::KwDefer
                | TokenKind::KwFor
                | TokenKind::KwBreak
                | TokenKind::KwContinue
                | TokenKind::KwImport
                | TokenKind::KwFrom
                | TokenKind::KwPub => return,
                _ => {
                    self.bump();
                }
            }
        }
    }

    /// The text of the identifier token at `span` (a global span of this file): its source text.
    fn ident_text(&self, span: Span) -> String {
        let lo = span.lo.saturating_sub(self.base) as usize;
        let hi = span.hi.saturating_sub(self.base) as usize;
        // The lexer produced the span from this file's text, at character boundaries.
        debug_assert!(self.sf.src.get(lo..hi).is_some());
        self.sf.src.get(lo..hi).unwrap_or_default().to_string()
    }

    /// The shared text of identifier `name`: one allocation per distinct name in the file.
    fn intern(&mut self, name: &str) -> pura_ast::Name {
        if let Some(r) = self.names.get(name) {
            return r.clone();
        }
        let r = pura_ast::Name::from(name);
        self.names.insert(r.clone());
        r
    }

    /// The decoded value of string literal `index`, moved out (the parser reads each token once, in order).
    fn take_string(&mut self, index: u32) -> String {
        let slot = self.strings.get_mut(index as usize);
        debug_assert!(slot.is_some());
        slot.map(std::mem::take).unwrap_or_default()
    }

    fn expect_ident(&mut self, code: &'static str) -> Option<Ident> {
        if matches!(self.peek(), TokenKind::Ident) {
            let span = self.peek_span();
            let name = self.ident_text(span);
            self.bump();
            let id = self.fresh();
            Some(Ident {
                id,
                name: self.intern(&name),
                span,
            })
        } else {
            self.error(code, "identifier expected", self.peek_span());
            None
        }
    }

    fn expect(&mut self, k: &TokenKind, code: &'static str, what: &str) -> bool {
        if self.eat(k) {
            true
        } else {
            self.error(code, format!("'{what}' expected"), self.peek_span());
            false
        }
    }

    // ---- programa / itens -------------------------------------------------------------

    fn parse_program(&mut self) -> Program {
        let mut imports = Vec::new();
        let mut items = Vec::new();
        while !self.at_eof() {
            let before = self.pos;
            // `pub` (A4): a visibility modifier on the following item, or the start of a re-export.
            let pub_span = if matches!(self.peek(), TokenKind::KwPub) {
                Some(self.bump().span)
            } else {
                None
            };
            match self.peek() {
                TokenKind::KwImport | TokenKind::KwFrom => {
                    if !items.is_empty() {
                        let span = pub_span.unwrap_or_else(|| self.peek_span());
                        self.error(
                            "S0016",
                            "import declarations must precede every declaration in a module",
                            span,
                        );
                    }
                    if let Some(decl) = self.parse_import(pub_span) {
                        if let ImportKind::Whole { alias } = &decl.kind {
                            let bound = alias.as_ref().or(decl.path.segments.last());
                            if let Some(a) = bound {
                                self.aliases.push(a.name.to_string());
                            }
                        }
                        imports.push(decl);
                    } else {
                        self.synchronize();
                    }
                }
                TokenKind::KwFn => {
                    if let Some(mut f) = self.parse_func() {
                        f.vis = visibility(pub_span);
                        items.push(Item::Func(f));
                    } else {
                        self.synchronize();
                    }
                }
                TokenKind::KwConst => {
                    if let Some(mut c) = self.parse_const() {
                        c.vis = visibility(pub_span);
                        items.push(Item::Const(c));
                    } else {
                        self.synchronize();
                    }
                }
                TokenKind::KwRecord => {
                    if let Some(mut r) = self.parse_record() {
                        r.vis = visibility(pub_span);
                        items.push(Item::Record(r));
                    } else {
                        self.synchronize();
                    }
                }
                TokenKind::KwEnum => {
                    if let Some(mut e) = self.parse_enum() {
                        e.vis = visibility(pub_span);
                        items.push(Item::Enum(e));
                    } else {
                        self.synchronize();
                    }
                }
                _ => {
                    self.error(
                        "S0001",
                        "expected 'fn', 'const', 'record', or 'enum' at the top level (executable statements are not allowed at the top level)",
                        self.peek_span(),
                    );
                    self.synchronize();
                }
            }
            self.force_progress_if_stuck(before);
        }
        Program {
            imports: exact(imports),
            items: exact(items),
        }
    }

    /// Parses an import declaration starting at `import` or `from` (A4). `pub_span` is set for `pub from … import …`.
    fn parse_import(&mut self, pub_span: Option<Span>) -> Option<ImportDecl> {
        let kw = self.bump();
        let start = pub_span.unwrap_or(kw.span);
        let id = self.fresh();
        let decl = if kw.kind == TokenKind::KwImport {
            let Some(path) = self.parse_module_path() else {
                self.skip_rest_of_declaration();
                return None;
            };
            let alias = if self.eat(&TokenKind::KwAs) {
                Some(self.expect_ident("S0002")?)
            } else {
                None
            };
            let end = alias.as_ref().map_or(path.span, |a| a.span);
            if let Some(p) = pub_span {
                self.error(
                    "S0017",
                    "only a selective import can be re-exported: write `pub from <module> import <names>`",
                    p.to(end),
                );
            }
            ImportDecl {
                id,
                path,
                kind: ImportKind::Whole { alias },
                reexport: false,
                span: start.to(end),
            }
        } else {
            let Some(path) = self.parse_module_path() else {
                self.skip_rest_of_declaration();
                return None;
            };
            if !self.expect(&TokenKind::KwImport, "S0003", "import") {
                return None;
            }
            if matches!(self.peek(), TokenKind::Star) {
                let star = self.bump().span;
                if let Some(p) = pub_span {
                    self.error(
                        "S0017",
                        "wildcard re-exports are not supported: re-export names explicitly",
                        p.to(star),
                    );
                }
                ImportDecl {
                    id,
                    path,
                    kind: ImportKind::Wildcard { star },
                    reexport: false,
                    span: start.to(star),
                }
            } else {
                let mut items_list = Vec::new();
                loop {
                    let name = self.expect_ident("S0002")?;
                    let alias = if self.eat(&TokenKind::KwAs) {
                        Some(self.expect_ident("S0002")?)
                    } else {
                        None
                    };
                    let span = name.span.to(alias.as_ref().map_or(name.span, |a| a.span));
                    items_list.push(ImportItem { name, alias, span });
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                    // A trailing comma ends the list.
                    if !matches!(self.peek(), TokenKind::Ident) {
                        break;
                    }
                }
                let end = items_list.last().map_or(path.span, |i| i.span);
                ImportDecl {
                    id,
                    path,
                    kind: ImportKind::Selective(exact(items_list)),
                    reexport: pub_span.is_some(),
                    span: start.to(end),
                }
            }
        };
        self.terminate_stmt();
        Some(decl)
    }

    /// Parses a logical module path (A4): `[@alias.] seg {. seg}` or `.{.} seg {. seg}`. Every token of the path must be
    /// contiguous with the previous one (no whitespace or comments inside a path, `S0017`); a path needs at least one
    /// segment. Segment *validity* (lowercase ASCII, length, reserved names) is the resolver's check.
    fn parse_module_path(&mut self) -> Option<ModulePath> {
        let start = self.peek_span();
        let mut last_hi = start.hi;
        let mut contiguous = true;
        let root = match *self.peek() {
            TokenKind::At => {
                self.bump();
                let alias_span = self.peek_span();
                if alias_span.lo != last_hi {
                    contiguous = false;
                }
                let alias = self.expect_ident("S0017")?;
                last_hi = alias.span.hi;
                let dot = self.peek_span();
                if !matches!(self.peek(), TokenKind::Dot) {
                    self.error(
                        "S0017",
                        "a rooted module path needs a module after its root: `@alias.module`",
                        dot,
                    );
                    return None;
                }
                if dot.lo != last_hi {
                    contiguous = false;
                }
                self.bump();
                last_hi = dot.hi;
                PathRoot::Alias(alias)
            }
            TokenKind::Dot => {
                let mut dots: u32 = 0;
                while matches!(self.peek(), TokenKind::Dot) {
                    let d = self.peek_span();
                    if dots > 0 && d.lo != last_hi {
                        contiguous = false;
                    }
                    self.bump();
                    last_hi = d.hi;
                    dots = dots.saturating_add(1);
                }
                PathRoot::Relative { dots }
            }
            TokenKind::Ident => PathRoot::Absolute,
            _ => {
                self.error(
                    "S0017",
                    "a module path is expected: `module.path`, `.relative.path` or `@alias.module`",
                    self.peek_span(),
                );
                return None;
            }
        };
        let mut segments = Vec::new();
        loop {
            let seg_span = self.peek_span();
            if !matches!(self.peek(), TokenKind::Ident) {
                self.error(
                    "S0017",
                    "a module path segment (an identifier) is expected",
                    seg_span,
                );
                return None;
            }
            if (!segments.is_empty() || !matches!(root, PathRoot::Absolute))
                && seg_span.lo != last_hi
            {
                contiguous = false;
            }
            let seg = self.expect_ident("S0017")?;
            last_hi = seg.span.hi;
            segments.push(seg);
            // A `.` after a segment always continues the path (nothing else may follow a segment with a dot); one that is
            // not glued to the segment makes the path non-contiguous (`a . b`, `a .b`: `S0017`), never a silent join.
            if matches!(self.peek(), TokenKind::Dot) {
                let d = self.bump().span;
                if d.lo != last_hi {
                    contiguous = false;
                }
                last_hi = d.hi;
            } else {
                break;
            }
        }
        let span = Span::new(start.lo, last_hi);
        if !contiguous {
            self.error(
                "S0017",
                "a module path is written without spaces: `@alias.a.b`, `.a.b` or `a.b`",
                span,
            );
            // The rejected path is not a module path: the import declaration is dropped, so nothing ever resolves or
            // reads the segments as if they had been written joined.
            return None;
        }
        Some(ModulePath {
            root,
            segments: exact(segments),
            span,
        })
    }

    /// Parses a type reference. Type applications nest (`Box<Box<Int>>`, also inside a turbofish), so the
    /// recursion is depth-guarded like every other recursive descent (T-O): over-deep nesting is a
    /// controlled `S0007`, never a stack overflow.
    fn parse_type(&mut self) -> Option<TypeRef> {
        if !self.enter() {
            return None;
        }
        let r = self.parse_type_inner();
        self.leave();
        r
    }

    /// Joins a qualified name `m.x` (A4) when `name` is a module alias of this unit and `.` followed by an identifier
    /// comes next. Returns the (possibly joined) name and span.
    fn qualified(&mut self, name: String, span: Span) -> (String, Span) {
        if !matches!(self.peek(), TokenKind::Dot) || !self.aliases.contains(&name) {
            return (name, span);
        }
        let Some(&Token {
            kind: TokenKind::Ident,
            span: mspan,
        }) = self.toks.get(self.pos + 1)
        else {
            return (name, span);
        };
        let member = self.ident_text(mspan);
        self.bump(); // .
        self.bump(); // member
        (format!("{name}.{member}"), span.to(mspan))
    }

    fn parse_type_inner(&mut self) -> Option<TypeRef> {
        if matches!(self.peek(), TokenKind::KwFn) {
            return self.parse_fn_type();
        }
        if matches!(self.peek(), TokenKind::Ident) {
            let start = self.peek_span();
            let name = self.ident_text(start);
            self.bump();
            let (name, start) = self.qualified(name, start);
            // Type-position generic application `Name<T, U>` (A1.3). Angle brackets in type position are
            // unambiguous (there is no comparison here). `?` is not in the grammar (optionals are A3).
            let (args, span) = if matches!(self.peek(), TokenKind::Lt) {
                let (args, close) = self.parse_type_args_angle()?;
                (args, start.to(close))
            } else {
                (Vec::new(), start)
            };
            Some(TypeRef {
                name: self.intern(&name),
                args,
                func: None,
                span,
            })
        } else {
            self.error("S0006", "type expected", self.peek_span());
            None
        }
    }

    /// Parses a function type `fn ( [Type {, Type} [,]] ) -> Type` (A2), with `fn` as the current token. The
    /// return type is mandatory; the type is right-associative through its return (`fn(Int) -> fn(Int) -> Int`).
    /// Each component is parsed through the depth-guarded [`Parser::parse_type`].
    fn parse_fn_type(&mut self) -> Option<TypeRef> {
        let start = self.peek_span();
        self.bump(); // fn
        if !self.expect(&TokenKind::LParen, "S0003", "(") {
            return None;
        }
        let mut params = Vec::new();
        if !matches!(self.peek(), TokenKind::RParen) {
            loop {
                params.push(self.parse_type()?);
                if self.eat(&TokenKind::Comma) {
                    if matches!(self.peek(), TokenKind::RParen) {
                        break;
                    }
                    continue;
                }
                break;
            }
        }
        if !self.expect(&TokenKind::RParen, "S0003", ")") {
            return None;
        }
        if !self.expect(&TokenKind::Arrow, "S0003", "->") {
            return None;
        }
        let ret = self.parse_type()?;
        let span = start.to(ret.span);
        Some(TypeRef {
            name: self.intern("fn"),
            args: Vec::new(),
            func: Some(Box::new(FnTypeRef {
                params: exact(params),
                ret,
            })),
            span,
        })
    }

    /// Parses a `< Type (, Type)* >` argument list, with the opening `<` as the current token. Shared by
    /// type-position applications and expression-position turbofish. Nested `>>` is two `Gt` tokens, so it
    /// closes two lists naturally. An empty `<>` is rejected.
    fn parse_type_args_angle(&mut self) -> Option<(Vec<TypeRef>, Span)> {
        self.bump(); // <
        if matches!(self.peek(), TokenKind::Gt) {
            self.error("S0006", "empty type argument list", self.peek_span());
            return None;
        }
        let mut args = Vec::new();
        loop {
            let ty = self.parse_type()?;
            args.push(ty);
            if self.eat(&TokenKind::Comma) {
                if matches!(self.peek(), TokenKind::Gt) {
                    break; // trailing comma
                }
                continue;
            }
            break;
        }
        let close = self.peek_span();
        if !self.expect(&TokenKind::Gt, "S0003", ">") {
            return None;
        }
        Some((exact(args), close))
    }

    /// Parses an optional generic-parameter list `< ident [: bound (+ bound)*] (, …)* >` after a
    /// declaration name (A1.3). Returns an empty vector when there is no `<`. Bound names are recorded
    /// as-is; sema validates them against the closed capability set and checks parameter scope.
    /// Higher-kinded parameters (`T<…>`) are rejected here (not supported — HKT is out of the A1 subset).
    fn parse_generic_params(&mut self) -> Option<Vec<GenericParam>> {
        if !matches!(self.peek(), TokenKind::Lt) {
            return Some(Vec::new());
        }
        self.bump(); // <
        if matches!(self.peek(), TokenKind::Gt) {
            self.error("S0006", "empty generic parameter list", self.peek_span());
            return None;
        }
        let mut params = Vec::new();
        loop {
            let name = self.expect_ident("S0002")?;
            // Reject a higher-kinded parameter `T<…>`: a type parameter is not itself applied here.
            if matches!(self.peek(), TokenKind::Lt) {
                self.error(
                    "S0006",
                    "higher-kinded type parameters are not supported",
                    self.peek_span(),
                );
                return None;
            }
            let mut span = name.span;
            let mut bounds = Vec::new();
            if self.eat(&TokenKind::Colon) {
                loop {
                    let b = self.expect_ident("S0002")?;
                    span = span.to(b.span);
                    bounds.push(b);
                    if self.eat(&TokenKind::Plus) {
                        continue;
                    }
                    break;
                }
            }
            params.push(GenericParam {
                name,
                bounds: exact(bounds),
                span,
            });
            if self.eat(&TokenKind::Comma) {
                if matches!(self.peek(), TokenKind::Gt) {
                    break; // trailing comma
                }
                continue;
            }
            break;
        }
        if !self.expect(&TokenKind::Gt, "S0003", ">") {
            return None;
        }
        Some(exact(params))
    }

    fn parse_func(&mut self) -> Option<FuncDecl> {
        let start = self.peek_span();
        self.bump(); // fn
        let name = self.expect_ident("S0002")?;
        let generic_params = self.parse_generic_params()?;
        let params = self.parse_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let body = self.parse_block()?;
        let span = start.to(body.span);
        Some(FuncDecl {
            name,
            vis: Visibility::Private,
            generic_params,
            params,
            ret,
            body,
            span,
        })
    }

    /// `( name: Type, … )` with an optional trailing comma; every parameter type is mandatory.
    fn parse_params(&mut self) -> Option<Vec<Param>> {
        if !self.expect(&TokenKind::LParen, "S0003", "(") {
            return None;
        }
        self.parse_params_rest(Vec::new())
    }

    /// The rest of a parameter list after `(` (and after a member's receiver), through the closing `)`.
    fn parse_params_rest(&mut self, mut params: Vec<Param>) -> Option<Vec<Param>> {
        if !matches!(self.peek(), TokenKind::RParen) {
            loop {
                let p_name = self.expect_ident("S0002")?;
                if !self.expect(&TokenKind::Colon, "S0003", ":") {
                    return None;
                }
                let ty = self.parse_type()?;
                let p_span = p_name.span.to(ty.span);
                params.push(Param {
                    name: p_name,
                    ty,
                    span: p_span,
                });
                if self.eat(&TokenKind::Comma) {
                    if matches!(self.peek(), TokenKind::RParen) {
                        break; // trailing comma
                    }
                    continue;
                }
                break;
            }
        }
        if !self.expect(&TokenKind::RParen, "S0003", ")") {
            return None;
        }
        Some(exact(params))
    }

    /// A statement starting with `fn`: nested function items are not supported (a local function is a binding of
    /// a closure literal). The item is still consumed, as a literal, so recovery resumes after it without
    /// cascading errors; the program is already rejected. Kept out of `parse_stmt` (not inlined) so the frames of
    /// the recursive statement path stay small.
    #[inline(never)]
    fn parse_nested_fn_item(&mut self) -> Option<Stmt> {
        self.error(
            "S0013",
            "a statement cannot start with `fn`; bind a closure instead: `let name = fn(…) { … }`",
            self.peek_span(),
        );
        let e = self.parse_closure()?;
        self.terminate_stmt();
        Some(Stmt::Expr(e))
    }

    /// A closure literal as an atom. Directly followed by `(` on its line it is not a call: an immediately invoked
    /// closure must be parenthesized, `(fn(x: Int) -> Int { … })(1)`. Kept out of `parse_atom` (not inlined) so the
    /// frames of the recursive expression path stay small.
    #[inline(never)]
    fn parse_closure_atom(&mut self) -> Option<Expr> {
        let c = self.parse_closure()?;
        if matches!(self.peek(), TokenKind::LParen)
            && !self.lines_differ(self.prev_hi(), self.peek_span().lo)
        {
            self.error(
                "S0012",
                "a closure literal cannot be called directly; parenthesize it: `(fn(…) { … })(…)`",
                self.peek_span(),
            );
            return None;
        }
        Some(c)
    }

    /// A closure literal `fn [name](params) [-> R] { body }` in expression position (A2). Its nesting is counted by
    /// its body's block (every recursion through a literal passes through that block), so each enclosing literal
    /// costs the same syntax-depth levels as any other block-bodied construct in an expression. Record literals
    /// are unrestricted inside it, as in parentheses.
    fn parse_closure(&mut self) -> Option<Expr> {
        let saved = self.restrict_record_lit;
        self.restrict_record_lit = false;
        let r = self.parse_closure_inner();
        self.restrict_record_lit = saved;
        r
    }

    fn parse_closure_inner(&mut self) -> Option<Expr> {
        let start = self.peek_span();
        self.bump(); // fn
        let name = if matches!(self.peek(), TokenKind::Ident) {
            Some(self.expect_ident("S0002")?)
        } else {
            None
        };
        let params = self.parse_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let body = self.parse_block()?;
        let span = start.to(body.span);
        let id = self.fresh();
        Some(Expr::Closure(Box::new(ClosureLit {
            id,
            name,
            params,
            ret,
            body,
            span,
        })))
    }

    fn parse_const(&mut self) -> Option<ConstDecl> {
        let start = self.peek_span();
        self.bump(); // const
        let name = self.expect_ident("S0002")?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        if !self.expect(&TokenKind::Eq, "S0003", "=") {
            return None;
        }
        let init = self.parse_expr()?;
        let span = start.to(init.span());
        self.terminate_stmt();
        Some(ConstDecl {
            name,
            vis: Visibility::Private,
            ty: ty.map(Box::new),
            init,
            span,
        })
    }

    fn parse_record(&mut self) -> Option<RecordDecl> {
        let start = self.peek_span();
        self.bump(); // record
        let name = self.expect_ident("S0002")?;
        let generic_params = self.parse_generic_params()?;
        if !self.expect(&TokenKind::LBrace, "S0003", "{") {
            return None;
        }
        let mut fields = Vec::new();
        if !matches!(
            self.peek(),
            TokenKind::RBrace | TokenKind::KwFn | TokenKind::KwPub
        ) {
            loop {
                // `priv` is a contextual marker, not a reserved word: it marks the field private only when another
                // identifier follows it (`priv days: Int`); `priv: Int` is a field named `priv`.
                let marker = self.at_contextual("priv")
                    && matches!(self.peek_second(), TokenKind::Ident | TokenKind::KwFn);
                let marker_span = self.peek_span();
                if marker {
                    self.bump(); // priv
                    if matches!(self.peek(), TokenKind::KwFn) {
                        self.error(
                            "S0022",
                            "`priv` marks a field; a member function is private to its module unless declared `pub fn`",
                            marker_span,
                        );
                        self.skip_type_body();
                        return None;
                    }
                }
                let f_name = self.expect_ident("S0002")?;
                if !self.expect(&TokenKind::Colon, "S0003", ":") {
                    return None;
                }
                let ty = self.parse_type()?;
                let f_span = if marker { marker_span } else { f_name.span }.to(ty.span);
                fields.push(FieldDecl {
                    name: f_name,
                    ty,
                    vis: if marker {
                        Visibility::Private
                    } else {
                        Visibility::Public
                    },
                    span: f_span,
                });
                if self.eat(&TokenKind::Comma) {
                    if matches!(
                        self.peek(),
                        TokenKind::RBrace | TokenKind::KwFn | TokenKind::KwPub
                    ) {
                        break; // trailing comma
                    }
                    continue;
                }
                break;
            }
        }
        let members = self.parse_members(&name, &generic_params)?;
        let end = self.peek_span();
        if !self.expect(&TokenKind::RBrace, "S0003", "}") {
            return None;
        }
        Some(RecordDecl {
            name,
            vis: Visibility::Private,
            generic_params,
            fields: exact(fields),
            members,
            span: start.to(end),
        })
    }

    /// Parses `enum Name { V1, V2(T), V3(T, U), … }` (A1.2). Variants are comma-separated; a variant has
    /// either no payload (`V1`) or a parenthesized list of one or more positional types (`V2(T, U)`).
    /// An empty payload list `V()` is a syntax error (write `V`).
    fn parse_enum(&mut self) -> Option<EnumDecl> {
        let start = self.peek_span();
        self.bump(); // enum
        let name = self.expect_ident("S0002")?;
        let generic_params = self.parse_generic_params()?;
        if !self.expect(&TokenKind::LBrace, "S0003", "{") {
            return None;
        }
        let mut variants = Vec::new();
        if !matches!(
            self.peek(),
            TokenKind::RBrace | TokenKind::KwFn | TokenKind::KwPub
        ) {
            loop {
                let v_name = self.expect_ident("S0002")?;
                let mut payloads = Vec::new();
                let mut v_end = v_name.span;
                if matches!(self.peek(), TokenKind::LParen) {
                    self.bump(); // (
                    if matches!(self.peek(), TokenKind::RParen) {
                        self.error(
                            "S0010",
                            "empty payload list; a nullary variant is written without parentheses",
                            self.peek_span(),
                        );
                        return None;
                    }
                    loop {
                        let ty = self.parse_type()?;
                        payloads.push(ty);
                        if self.eat(&TokenKind::Comma) {
                            if matches!(self.peek(), TokenKind::RParen) {
                                break; // trailing comma
                            }
                            continue;
                        }
                        break;
                    }
                    v_end = self.peek_span();
                    if !self.expect(&TokenKind::RParen, "S0003", ")") {
                        return None;
                    }
                }
                let v_span = v_name.span.to(v_end);
                variants.push(VariantDecl {
                    name: v_name,
                    payloads: exact(payloads),
                    span: v_span,
                });
                if self.eat(&TokenKind::Comma) {
                    if matches!(
                        self.peek(),
                        TokenKind::RBrace | TokenKind::KwFn | TokenKind::KwPub
                    ) {
                        break; // trailing comma
                    }
                    continue;
                }
                break;
            }
        }
        let members = self.parse_members(&name, &generic_params)?;
        let end = self.peek_span();
        if !self.expect(&TokenKind::RBrace, "S0003", "}") {
            return None;
        }
        Some(EnumDecl {
            name,
            vis: Visibility::Private,
            generic_params,
            variants: exact(variants),
            members,
            span: start.to(end),
        })
    }

    /// The member functions at the end of a record or enum body: `[pub] fn name[<…>](params) [-> R] { … }`, each a
    /// method when its first parameter is the receiver `self` (written without a type), otherwise an associated
    /// function. The parser desugars the receiver into a first parameter `self: Owner<P…>` and prepends the owner's
    /// type parameters to the member's own (see [`MemberDecl`]).
    fn parse_members(
        &mut self,
        owner: &Ident,
        owner_generics: &[GenericParam],
    ) -> Option<Vec<MemberDecl>> {
        let mut members = Vec::new();
        while matches!(self.peek(), TokenKind::KwFn | TokenKind::KwPub) {
            let start = self.peek_span();
            let vis = if self.eat(&TokenKind::KwPub) {
                if !matches!(self.peek(), TokenKind::KwFn) {
                    self.error(
                        "S0022",
                        "only a member function can follow `pub` in a type body: `pub fn name(…) { … }`",
                        self.peek_span(),
                    );
                    self.skip_type_body();
                    return None;
                }
                Visibility::Public
            } else {
                Visibility::Private
            };
            self.bump(); // fn
            let name = self.expect_ident("S0002")?;
            let own_generics = self.parse_generic_params()?;
            if !self.expect(&TokenKind::LParen, "S0003", "(") {
                return None;
            }
            let mut params = Vec::new();
            let mut receiver = false;
            if matches!(self.peek(), TokenKind::Ident)
                && self.ident_text(self.peek_span()) == "self"
            {
                let self_ident = self.expect_ident("S0002")?;
                if matches!(self.peek(), TokenKind::Colon) {
                    self.error(
                        "S0022",
                        "the receiver `self` is written without a type: its type is the type that declares the member",
                        self.peek_span(),
                    );
                    self.skip_type_body();
                    return None;
                }
                let ty = self.owner_type_ref(owner, owner_generics, self_ident.span);
                params.push(Param {
                    span: self_ident.span,
                    name: self_ident,
                    ty,
                });
                receiver = true;
                if self.eat(&TokenKind::Comma) {
                    // The remaining parameters (or the closing parenthesis after a trailing comma).
                } else if !matches!(self.peek(), TokenKind::RParen) {
                    self.error("S0003", "',' or ')' expected", self.peek_span());
                    return None;
                }
            }
            let params = self.parse_params_rest(params)?;
            let ret = if self.eat(&TokenKind::Arrow) {
                Some(self.parse_type()?)
            } else {
                None
            };
            let body = self.parse_block()?;
            let span = start.to(body.span);
            let mut generic_params = Vec::with_capacity(owner_generics.len() + own_generics.len());
            for g in owner_generics {
                // A copy with fresh node identities: the member declares the owner's parameters again.
                let id = self.fresh();
                let bounds = g
                    .bounds
                    .iter()
                    .map(|b| Ident {
                        id: self.fresh(),
                        name: b.name.clone(),
                        span: b.span,
                    })
                    .collect();
                generic_params.push(GenericParam {
                    name: Ident {
                        id,
                        name: g.name.name.clone(),
                        span: g.name.span,
                    },
                    bounds,
                    span: g.span,
                });
            }
            generic_params.extend(own_generics);
            members.push(MemberDecl {
                func: FuncDecl {
                    name,
                    vis,
                    generic_params,
                    params,
                    ret,
                    body,
                    span,
                },
                receiver,
                owner_params: owner_generics.len(),
            });
        }
        if !matches!(self.peek(), TokenKind::RBrace) && !members.is_empty() {
            self.error(
                "S0022",
                "fields and variants come before the member functions of a type",
                self.peek_span(),
            );
            self.skip_type_body();
            return None;
        }
        Some(exact(members))
    }

    /// Recovery after a malformed member declaration at the level of a type body (not inside a nested block): skips
    /// to the type's closing `}` (balancing nested braces) and consumes it, so the error does not cascade into the
    /// following declarations.
    fn skip_type_body(&mut self) {
        let mut depth: u32 = 0;
        loop {
            match self.peek() {
                TokenKind::Eof => return,
                TokenKind::LBrace => depth = depth.saturating_add(1),
                TokenKind::RBrace if depth == 0 => {
                    self.bump();
                    return;
                }
                TokenKind::RBrace => depth -= 1,
                _ => {}
            }
            self.bump();
        }
    }

    /// The type of a member's receiver: the owner type applied to its own type parameters (`Box<T>`), at `span`.
    fn owner_type_ref(&mut self, owner: &Ident, generics: &[GenericParam], span: Span) -> TypeRef {
        TypeRef {
            name: owner.name.clone(),
            args: generics
                .iter()
                .map(|g| TypeRef {
                    name: g.name.name.clone(),
                    args: Vec::new(),
                    func: None,
                    span,
                })
                .collect(),
            func: None,
            span,
        }
    }

    // ---- blocks / statements ----------------------------------------------------------

    fn parse_block(&mut self) -> Option<Block> {
        if !self.enter() {
            return None;
        }
        let r = self.parse_block_inner();
        self.leave();
        r
    }

    fn parse_block_inner(&mut self) -> Option<Block> {
        let start = self.peek_span();
        if !self.expect(&TokenKind::LBrace, "S0003", "{") {
            return None;
        }
        let mut stmts = Vec::new();
        while !matches!(self.peek(), TokenKind::RBrace) && !self.at_eof() {
            let before = self.pos;
            match self.parse_stmt() {
                Some(st) => stmts.push(st),
                None => self.synchronize(),
            }
            self.force_progress_if_stuck(before);
        }
        let end = self.peek_span();
        self.expect(&TokenKind::RBrace, "S0003", "}");
        Some(Block {
            stmts: exact(stmts),
            span: start.to(end),
        })
    }

    /// Requires a terminator: `;` consumed, OR the next token on a new line / `}` / EOF.
    fn terminate_stmt(&mut self) {
        if self.eat(&TokenKind::Semi) {
            return;
        }
        if matches!(self.peek(), TokenKind::RBrace | TokenKind::Eof) {
            return;
        }
        let prev = self.prev_hi();
        let next = self.peek_span().lo;
        if self.lines_differ(prev, next) {
            return;
        }
        self.error(
            "S0005",
            "expected ';' or newline between statements",
            self.peek_span(),
        );
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        match self.peek() {
            TokenKind::KwLet | TokenKind::KwVar => self.parse_binding(),
            TokenKind::KwConst => {
                let c = self.parse_const()?;
                Some(Stmt::Const(Box::new(c)))
            }
            TokenKind::KwIf => self.parse_if(),
            TokenKind::KwWhile => self.parse_while(),
            TokenKind::KwReturn => self.parse_return(),
            TokenKind::KwDefer => self.parse_defer(),
            TokenKind::KwUsing => self.parse_using(),
            TokenKind::KwFn => self.parse_nested_fn_item(),
            TokenKind::KwFor => self.parse_for(),
            TokenKind::KwBreak | TokenKind::KwContinue => self.parse_break_continue(),
            _ => self.parse_assign_or_expr(),
        }
    }

    fn parse_binding(&mut self) -> Option<Stmt> {
        let start = self.peek_span();
        let mutable = matches!(self.peek(), TokenKind::KwVar);
        self.bump(); // let/var
        let name = self.expect_ident("S0002")?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        if !self.expect(&TokenKind::Eq, "S0003", "=") {
            return None;
        }
        let init = self.parse_expr()?;
        let span = start.to(init.span());
        self.terminate_stmt();
        Some(Stmt::Binding {
            mutable,
            name,
            ty: ty.map(Box::new),
            init,
            span,
        })
    }

    /// Parses an `if`/`while` head expression with record literals restricted (NA-04): a bare
    /// `TypeName { … }` here would collide with the block `{`, so it must be parenthesized.
    fn parse_cond(&mut self) -> Option<Expr> {
        let saved = self.restrict_record_lit;
        self.restrict_record_lit = true;
        let e = self.parse_expr();
        self.restrict_record_lit = saved;
        e
    }

    /// `if c { … } else if c2 { … } … else { … }`. An `else if` chain is parsed by a **loop**, not by recursion:
    /// the chain is not nesting (it is bounded by no syntax-depth level), so it may be arbitrarily long. Its links
    /// are collected and then folded, innermost first, into the nested `ElseBranch::If` form; every `if` statement's
    /// span runs from its own `if` to the end of the whole chain.
    fn parse_if(&mut self) -> Option<Stmt> {
        // (start of `if`, condition, then-block) per link, outermost first.
        let mut links: Vec<(Span, Expr, Block)> = Vec::new();
        let final_else = loop {
            let start = self.peek_span();
            self.bump(); // if
            let cond = self.parse_cond()?;
            let then_block = self.parse_block()?;
            links.push((start, cond, then_block));
            if !self.eat(&TokenKind::KwElse) {
                break None;
            }
            if !matches!(self.peek(), TokenKind::KwIf) {
                break Some(self.parse_block()?);
            }
        };
        let mut else_branch = final_else.map(|b| Box::new(ElseBranch::Block(b)));
        let mut end: Option<Span> = else_branch.as_ref().map(|eb| match eb.as_ref() {
            ElseBranch::Block(b) => b.span,
            ElseBranch::If(s) => stmt_span(s),
        });
        let mut stmt = None;
        while let Some((start, cond, then_block)) = links.pop() {
            let mut span = start.to(then_block.span);
            if let Some(e) = end {
                span = span.to(e);
            }
            if let Some(inner) = stmt.take() {
                else_branch = Some(Box::new(ElseBranch::If(Box::new(inner))));
            }
            stmt = Some(Stmt::If {
                cond,
                then_block,
                else_branch: else_branch.take(),
                span,
            });
            end = Some(span);
        }
        stmt
    }

    fn parse_while(&mut self) -> Option<Stmt> {
        let start = self.peek_span();
        self.bump(); // while
        let cond = self.parse_cond()?;
        let body = self.parse_block()?;
        let span = start.to(body.span);
        Some(Stmt::While { cond, body, span })
    }

    /// `for x in e { … }` or `for a, b in e { … }` (A5). The iterable is parsed with record literals restricted, as an
    /// `if`/`while` head. A malformed header (a pattern, a third binding, a missing `in`) is `S0021`.
    fn parse_for(&mut self) -> Option<Stmt> {
        let start = self.peek_span();
        self.bump(); // for
        let header_error = |p: &mut Self| {
            p.error(
                "S0021",
                "malformed `for` header: expected `for x in …` or `for a, b in …`",
                p.peek_span(),
            );
        };
        if !matches!(self.peek(), TokenKind::Ident) {
            header_error(self);
            return None;
        }
        let first = self.expect_ident("S0021")?;
        let second = if self.eat(&TokenKind::Comma) {
            if !matches!(self.peek(), TokenKind::Ident) {
                header_error(self);
                return None;
            }
            Some(self.expect_ident("S0021")?)
        } else {
            None
        };
        if !self.eat(&TokenKind::KwIn) {
            header_error(self);
            return None;
        }
        let iterable = self.parse_cond()?;
        let body = self.parse_block()?;
        let span = start.to(body.span);
        let id = self.fresh();
        Some(Stmt::For(Box::new(pura_ast::ForStmt {
            id,
            first,
            second,
            iterable,
            body,
            span,
        })))
    }

    /// `break` / `continue` (A5): no value, no label; a token on the same line other than `;`, `}` or end of file is
    /// `S0020` (reserves `break value`).
    fn parse_break_continue(&mut self) -> Option<Stmt> {
        let span = self.peek_span();
        let is_break = matches!(self.peek(), TokenKind::KwBreak);
        self.bump();
        if !self.eat(&TokenKind::Semi)
            && !matches!(self.peek(), TokenKind::RBrace | TokenKind::Eof)
            && !self.lines_differ(self.prev_hi(), self.peek_span().lo)
        {
            self.error(
                "S0020",
                if is_break {
                    "`break` takes no value or label"
                } else {
                    "`continue` takes no value or label"
                },
                self.peek_span(),
            );
            return None;
        }
        Some(if is_break {
            Stmt::Break { span }
        } else {
            Stmt::Continue { span }
        })
    }

    fn parse_return(&mut self) -> Option<Stmt> {
        let start = self.peek_span();
        self.bump(); // return
                     // `return` without a value: next is `;`, `}`, EOF, or a new line.
        let has_value = !matches!(
            self.peek(),
            TokenKind::Semi | TokenKind::RBrace | TokenKind::Eof
        ) && !self.lines_differ(self.prev_hi(), self.peek_span().lo);
        let value = if has_value {
            Some(self.parse_expr()?)
        } else {
            None
        };
        let span = value.as_ref().map_or(start, |v| start.to(v.span()));
        self.terminate_stmt();
        Some(Stmt::Return { value, span })
    }

    /// `defer { stmts }` or `defer expr` (S0015 when neither follows on the same line).
    fn parse_defer(&mut self) -> Option<Stmt> {
        let start = self.peek_span();
        self.bump(); // defer
        if matches!(
            self.peek(),
            TokenKind::Semi | TokenKind::RBrace | TokenKind::Eof
        ) || self.lines_differ(self.prev_hi(), self.peek_span().lo)
        {
            self.error(
                "S0015",
                "expected a block or an expression after `defer`",
                self.peek_span(),
            );
            return None;
        }
        let id = self.fresh();
        let (body, end) = if matches!(self.peek(), TokenKind::LBrace) {
            let b = self.parse_block()?;
            let end = b.span;
            (pura_ast::DeferBody::Block(b), end)
        } else {
            let e = self.parse_expr()?;
            let end = e.span();
            (pura_ast::DeferBody::Expr(e), end)
        };
        self.terminate_stmt();
        Some(Stmt::Defer(Box::new(pura_ast::DeferStmt {
            id,
            body,
            span: start.to(end),
        })))
    }

    /// `using name = init { body }` (S0014 when malformed). The initializer is parsed with record literals restricted,
    /// like an `if` head, because the body's `{` follows it.
    fn parse_using(&mut self) -> Option<Stmt> {
        let start = self.peek_span();
        self.bump(); // using
        let name = self.expect_ident("S0014")?;
        if !self.expect(&TokenKind::Eq, "S0014", "=") {
            return None;
        }
        let init = self.parse_cond()?;
        if !matches!(self.peek(), TokenKind::LBrace) {
            self.error(
                "S0014",
                "expected `{` to open the body of the `using` statement",
                self.peek_span(),
            );
            return None;
        }
        let body = self.parse_block()?;
        let span = start.to(body.span);
        Some(Stmt::Using(Box::new(pura_ast::UsingStmt {
            name,
            init,
            body,
            span,
        })))
    }

    fn parse_assign_or_expr(&mut self) -> Option<Stmt> {
        // Parse the leading expression, then decide: an `=` makes it an assignment whose left side must
        // be an lvalue — a variable (`x = …`) or a field path (`x.f = …`, A1.1). `==` is a comparison,
        // handled inside `parse_expr`, so it never reaches the `=` check here.
        let e = self.parse_expr()?;
        if matches!(self.peek(), TokenKind::Eq) {
            let eq_span = self.peek_span();
            self.bump(); // '='
            let value = self.parse_expr()?;
            let span = e.span().to(value.span());
            self.terminate_stmt();
            // `Expr` has a custom (iterative) destructor, so the name is cloned out rather than moved out.
            return match &e {
                Expr::Name(target) => Some(Stmt::Assign {
                    target: target.clone(),
                    value,
                    span,
                }),
                Expr::Field { .. } => Some(Stmt::SetField {
                    target: Box::new(e),
                    value,
                    span,
                }),
                Expr::Index { .. } => Some(Stmt::SetIndex {
                    target: Box::new(e),
                    value,
                    span,
                }),
                _ => {
                    self.error("S0009", "invalid assignment target", eq_span);
                    None
                }
            };
        }
        self.terminate_stmt();
        Some(Stmt::Expr(e))
    }

    // ---- expressions (Pratt) ----------------------------------------------------------

    fn parse_expr(&mut self) -> Option<Expr> {
        self.parse_expr_bp(0)
    }

    fn parse_expr_bp(&mut self, min_bp: u8) -> Option<Expr> {
        if !self.enter() {
            return None;
        }
        let r = self.parse_expr_bp_inner(min_bp);
        self.leave();
        r
    }

    fn parse_expr_bp_inner(&mut self, min_bp: u8) -> Option<Expr> {
        let mut lhs = self.parse_prefix()?;
        while let Some((op, lbp, ntoks)) = self.peek_bin_op() {
            if lbp < min_bp {
                break;
            }
            for _ in 0..ntoks {
                self.bump(); // operator (one token, or the 2–3 adjacent `<` / `>` of a shift)
            }
            let rhs = self.parse_expr_bp(lbp + 1)?; // left-assoc
            let span = lhs.span().to(rhs.span());
            let id = self.fresh();
            lhs = Expr::Binary {
                id,
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Some(lhs)
    }

    fn parse_prefix(&mut self) -> Option<Expr> {
        if !self.enter() {
            return None;
        }
        let r = self.parse_prefix_inner();
        self.leave();
        r
    }

    fn parse_prefix_inner(&mut self) -> Option<Expr> {
        match self.peek() {
            TokenKind::Minus => {
                let start = self.peek_span();
                self.bump();
                // i64::MIN: `- IntMinMag` → i64::MIN literal (folds the sign into the literal, T-B/T-C).
                if matches!(self.peek(), TokenKind::IntMinMag) {
                    let lit = self.peek_span();
                    self.bump();
                    let id = self.fresh();
                    return Some(Expr::Int {
                        id,
                        value: i64::MIN,
                        span: start.to(lit),
                    });
                }
                let e = self.parse_prefix()?;
                let span = start.to(e.span());
                let id = self.fresh();
                Some(Expr::Unary {
                    id,
                    op: UnOp::Neg,
                    expr: Box::new(e),
                    span,
                })
            }
            TokenKind::Bang | TokenKind::Tilde => {
                let op = if matches!(self.peek(), TokenKind::Bang) {
                    UnOp::Not
                } else {
                    UnOp::BitNot
                };
                let start = self.peek_span();
                self.bump();
                let e = self.parse_prefix()?;
                let span = start.to(e.span());
                let id = self.fresh();
                Some(Expr::Unary {
                    id,
                    op,
                    expr: Box::new(e),
                    span,
                })
            }
            _ => self.parse_primary(),
        }
    }

    /// A primary expression plus its postfix chain: `.field` accesses (A1.1) and call suffixes `( … )` (A2),
    /// left-associative (`f(a)(b).c` = `((f(a))(b)).c`). A call suffix on a postfix expression requires its `(`
    /// on the **same line** as the end of the callee, so a `(` on a following line still starts a new statement
    /// (the optional-semicolon rule is unchanged). A bare identifier followed by `(` is the named call form,
    /// parsed by [`Parser::parse_atom`].
    fn parse_primary(&mut self) -> Option<Expr> {
        let mut e = self.parse_atom()?;
        // Every call suffix nests the expression one level deeper (`f(a)(b)` is an application whose callee
        // is an application), so each one holds a syntax-depth level until the whole postfix chain is parsed:
        // a chain of call suffixes is bounded by the same guard as any other nesting.
        let mut held = 0u32;
        let r = self.parse_postfix_suffixes(&mut e, &mut held);
        for _ in 0..held {
            self.leave();
        }
        r.map(|()| e)
    }

    /// Parses the suffixes of a postfix chain onto `e`, counting in `held` the depth levels taken by call
    /// suffixes (released by the caller).
    fn parse_postfix_suffixes(&mut self, e: &mut Expr, held: &mut u32) -> Option<()> {
        loop {
            if matches!(self.peek(), TokenKind::Dot) {
                self.bump(); // .
                let field = self.expect_ident("S0002")?;
                let span = e.span().to(field.span);
                let id = self.fresh();
                let base = std::mem::replace(e, Expr::Name(field.clone()));
                *e = Expr::Field {
                    id,
                    base: Box::new(base),
                    field,
                    span,
                };
                // A method call with explicit type arguments, `recv.name::<T, …>(args)`. `::` never follows a field
                // otherwise, and the call is required: a member is not a value. Nested closing `>` are separate
                // tokens, so `recv.name::<List<Int>>(x)` closes both lists.
                if matches!(self.peek(), TokenKind::ColonColon)
                    && matches!(self.peek_second(), TokenKind::Lt)
                {
                    self.bump(); // ::
                    let (type_args, _) = self.parse_type_args_angle()?;
                    if !matches!(self.peek(), TokenKind::LParen)
                        || self.lines_differ(self.prev_hi(), self.peek_span().lo)
                    {
                        self.error(
                            "S0003",
                            "'(' expected: a method with type arguments must be called, `recv.name::<…>(…)`",
                            self.peek_span(),
                        );
                        return None;
                    }
                    if !self.enter() {
                        return None;
                    }
                    *held += 1;
                    let (args, end) = self.parse_call_args()?;
                    let span = e.span().to(end);
                    let id = self.fresh();
                    let callee = std::mem::replace(
                        e,
                        Expr::Name(Ident {
                            id,
                            name: self.intern(""),
                            span,
                        }),
                    );
                    *e = Expr::Apply {
                        id,
                        callee: Box::new(callee),
                        type_args: type_args.into_boxed_slice(),
                        args,
                        span,
                    };
                }
            } else if matches!(self.peek(), TokenKind::LParen)
                && !self.lines_differ(self.prev_hi(), self.peek_span().lo)
            {
                if !self.enter() {
                    return None;
                }
                *held += 1;
                let (args, end) = self.parse_call_args()?;
                let span = e.span().to(end);
                let id = self.fresh();
                let callee = std::mem::replace(
                    e,
                    Expr::Name(Ident {
                        id,
                        name: self.intern(""),
                        span,
                    }),
                );
                *e = Expr::Apply {
                    id,
                    callee: Box::new(callee),
                    type_args: Box::new([]),
                    args,
                    span,
                };
            } else if matches!(self.peek(), TokenKind::Question)
                && !self.lines_differ(self.prev_hi(), self.peek_span().lo)
            {
                // `expr?` — error propagation; on the same line as its operand, like a call suffix, and one
                // syntax-depth level per operator (released by the caller with the call suffixes).
                if !self.enter() {
                    return None;
                }
                *held += 1;
                let q = self.peek_span();
                self.bump(); // ?
                let span = e.span().to(q);
                let id = self.fresh();
                let inner = std::mem::replace(
                    e,
                    Expr::Name(Ident {
                        id,
                        name: self.intern(""),
                        span,
                    }),
                );
                *e = Expr::Try {
                    id,
                    expr: Box::new(inner),
                    span,
                };
            } else if matches!(self.peek(), TokenKind::LBracket)
                && !self.lines_differ(self.prev_hi(), self.peek_span().lo)
            {
                // `e[i]` (A5) — on the same line as its operand (a line-initial `[` starts a new statement), and one
                // syntax-depth level per suffix, like a call suffix. Record literals are unrestricted inside.
                if !self.enter() {
                    return None;
                }
                *held += 1;
                self.bump(); // [
                let saved = self.restrict_record_lit;
                self.restrict_record_lit = false;
                let index = self.parse_expr();
                self.restrict_record_lit = saved;
                let index = index?;
                let end = self.peek_span();
                if !self.expect(&TokenKind::RBracket, "S0003", "]") {
                    return None;
                }
                let span = e.span().to(end);
                let id = self.fresh();
                let base = std::mem::replace(
                    e,
                    Expr::Name(Ident {
                        id,
                        name: self.intern(""),
                        span,
                    }),
                );
                *e = Expr::Index {
                    id,
                    base: Box::new(base),
                    index: Box::new(index),
                    span,
                };
            } else {
                return Some(());
            }
        }
    }

    fn parse_atom(&mut self) -> Option<Expr> {
        let span = self.peek_span();
        match *self.peek() {
            TokenKind::Int(v) => {
                self.bump();
                let id = self.fresh();
                Some(Expr::Int { id, value: v, span })
            }
            // `9223372036854775808` on its own (positive) is out of Int range;
            // it is valid only as `-9223372036854775808` (i64::MIN). Range diagnostic
            // (lexical/numeric category, T-C), poison to continue.
            TokenKind::IntMinMag => {
                self.diags.push(pura_diagnostics::Diagnostic::error(
                    Category::Lexical,
                    "L0004",
                    "9223372036854775808 is representable only as -9223372036854775808 (i64::MIN)",
                    span,
                ));
                self.bump();
                let id = self.fresh();
                Some(Expr::Int { id, value: 0, span })
            }
            TokenKind::Float(v) => {
                self.bump();
                let id = self.fresh();
                Some(Expr::Float { id, value: v, span })
            }
            TokenKind::KwTrue => {
                self.bump();
                let id = self.fresh();
                Some(Expr::Bool {
                    id,
                    value: true,
                    span,
                })
            }
            TokenKind::KwFalse => {
                self.bump();
                let id = self.fresh();
                Some(Expr::Bool {
                    id,
                    value: false,
                    span,
                })
            }
            TokenKind::Str(index) => {
                self.bump();
                let id = self.fresh();
                let value = self.take_string(index);
                Some(Expr::Str { id, value, span })
            }
            TokenKind::Ident => {
                let name = self.ident_text(span);
                self.bump();
                let (name, span) = self.qualified(name, span);
                let id = self.fresh();
                let ident = Ident {
                    id,
                    name: self.intern(&name),
                    span,
                };
                if matches!(self.peek(), TokenKind::ColonColon) {
                    self.bump(); // ::
                    if matches!(self.peek(), TokenKind::Lt) {
                        // Expression-position **turbofish** `Name::<T, …>` (A1.3). This is the only
                        // way to pass explicit type arguments in expression position — a bare `<` after a
                        // name is a comparison, never type arguments. The turbofish is then followed by
                        // `::Variant` (enum ctor), `(` (call), or `{` (record literal).
                        let (type_args, close) = self.parse_type_args_angle()?;
                        if matches!(self.peek(), TokenKind::ColonColon) {
                            self.bump(); // :: → Name::<T>::Variant
                            self.parse_enum_ctor_tail(ident, type_args)
                        } else if matches!(self.peek(), TokenKind::LParen) {
                            self.parse_call(ident, type_args)
                        } else if matches!(self.peek(), TokenKind::LBrace)
                            && !self.restrict_record_lit
                        {
                            self.parse_record_lit(ident, type_args)
                        } else {
                            // A2: `name::<T, …>` as a value — a generic function value with explicit type
                            // arguments (semantic analysis decides what `name` denotes).
                            let span = ident.span.to(close);
                            let id = self.fresh();
                            Some(Expr::GenericName {
                                id,
                                name: ident,
                                type_args: type_args.into_boxed_slice(),
                                span,
                            })
                        }
                    } else {
                        // Enum constructor `EnumName::Variant` / `EnumName::Variant(args)` (A1.2).
                        self.parse_enum_ctor_tail(ident, Vec::new())
                    }
                } else if matches!(self.peek(), TokenKind::LParen) {
                    self.parse_call(ident, Vec::new())
                } else if matches!(self.peek(), TokenKind::LBrace) && !self.restrict_record_lit {
                    // Record literal `TypeName { field: expr, … }`. Disabled (NA-04) in an `if`/`while`
                    // head, where `{` opens the block; a record literal there must be parenthesized.
                    self.parse_record_lit(ident, Vec::new())
                } else {
                    Some(Expr::Name(ident))
                }
            }
            TokenKind::KwMatch => self.parse_match(),
            TokenKind::KwFn => self.parse_closure_atom(),
            TokenKind::LBracket => self.parse_coll_lit(),
            TokenKind::LParen => {
                self.bump();
                // Inside parentheses, record literals are unambiguous again (NA-04).
                let saved = self.restrict_record_lit;
                self.restrict_record_lit = false;
                let e = self.parse_expr();
                self.restrict_record_lit = saved;
                let e = e?;
                self.expect(&TokenKind::RParen, "S0003", ")");
                Some(e)
            }
            _ => {
                self.error("S0004", "expression expected", span);
                None
            }
        }
    }

    /// A collection literal (A5): `[]`, `[:]` (three tokens), `[e, …]` or `[k: v, …]`, trailing comma allowed. The first
    /// entry decides list or map; mixing is `S0018`; a malformed empty map (`[::]`, `[:` not followed by `]`) is `S0019`.
    /// Record literals are unrestricted inside the brackets.
    fn parse_coll_lit(&mut self) -> Option<Expr> {
        let saved = self.restrict_record_lit;
        self.restrict_record_lit = false;
        let r = self.parse_coll_lit_inner();
        self.restrict_record_lit = saved;
        r
    }

    fn parse_coll_lit_inner(&mut self) -> Option<Expr> {
        let start = self.peek_span();
        self.bump(); // [
        let empty_map_error = |p: &mut Self, at: Span| {
            p.error("S0019", "malformed empty map literal; write `[:]`", at);
        };
        if matches!(self.peek(), TokenKind::ColonColon) {
            empty_map_error(self, self.peek_span());
            return None;
        }
        if self.eat(&TokenKind::Colon) {
            let end = self.peek_span();
            if !self.eat(&TokenKind::RBracket) {
                empty_map_error(self, end);
                return None;
            }
            let id = self.fresh();
            return Some(Expr::MapLit {
                id,
                entries: Box::new([]),
                span: start.to(end),
            });
        }
        if matches!(self.peek(), TokenKind::RBracket) {
            let end = self.peek_span();
            self.bump();
            let id = self.fresh();
            return Some(Expr::ListLit {
                id,
                elems: Box::new([]),
                span: start.to(end),
            });
        }
        let first = self.parse_expr()?;
        let is_map = matches!(self.peek(), TokenKind::Colon);
        let mixed = |p: &mut Self| {
            p.error(
                "S0018",
                "list elements and map entries mixed in one collection literal",
                p.peek_span(),
            );
        };
        if is_map {
            self.bump(); // :
            let value = self.parse_expr()?;
            let mut entries = vec![pura_ast::MapEntry { key: first, value }];
            while self.eat(&TokenKind::Comma) {
                if matches!(self.peek(), TokenKind::RBracket) {
                    break;
                }
                let key = self.parse_expr()?;
                if !self.eat(&TokenKind::Colon) {
                    mixed(self);
                    return None;
                }
                let value = self.parse_expr()?;
                entries.push(pura_ast::MapEntry { key, value });
            }
            let end = self.peek_span();
            if matches!(self.peek(), TokenKind::Colon) {
                mixed(self);
                return None;
            }
            if !self.expect(&TokenKind::RBracket, "S0003", "]") {
                return None;
            }
            let id = self.fresh();
            return Some(Expr::MapLit {
                id,
                entries: entries.into_boxed_slice(),
                span: start.to(end),
            });
        }
        let mut elems = vec![first];
        while self.eat(&TokenKind::Comma) {
            if matches!(self.peek(), TokenKind::RBracket) {
                break;
            }
            elems.push(self.parse_expr()?);
            if matches!(self.peek(), TokenKind::Colon) {
                mixed(self);
                return None;
            }
        }
        let end = self.peek_span();
        if !self.expect(&TokenKind::RBracket, "S0003", "]") {
            return None;
        }
        let id = self.fresh();
        Some(Expr::ListLit {
            id,
            elems: elems.into_boxed_slice(),
            span: start.to(end),
        })
    }

    fn parse_call(&mut self, callee: Ident, type_args: Vec<TypeRef>) -> Option<Expr> {
        let (args, end) = self.parse_call_args()?;
        let id = self.fresh();
        Some(Expr::Call {
            id,
            callee: callee.clone(),
            type_args: type_args.into_boxed_slice(),
            args: args.into_boxed_slice(),
            span: callee.span.to(end),
        })
    }

    /// Parses a parenthesized argument list `( [expr {, expr} [,]] )`, with `(` as the current token.
    /// Returns the arguments and the span of the closing token.
    fn parse_call_args(&mut self) -> Option<(Vec<Expr>, Span)> {
        self.bump(); // (
                     // Inside parentheses, record literals are unambiguous again.
        let saved = self.restrict_record_lit;
        self.restrict_record_lit = false;
        let mut args = Vec::new();
        if !matches!(self.peek(), TokenKind::RParen) {
            loop {
                match self.parse_expr() {
                    Some(a) => args.push(a),
                    None => {
                        self.restrict_record_lit = saved;
                        return None;
                    }
                }
                if self.eat(&TokenKind::Comma) {
                    if matches!(self.peek(), TokenKind::RParen) {
                        break;
                    }
                    continue;
                }
                break;
            }
        }
        self.restrict_record_lit = saved;
        let end = self.peek_span();
        self.expect(&TokenKind::RParen, "S0003", ")");
        Some((exact(args), end))
    }

    /// Parses `Variant` or `Variant(args)` of an enum constructor after the enum name and the `::` have
    /// already been consumed (the variant name is the current token). `type_args` carries any turbofish
    /// type arguments from `EnumName::<…>::Variant`. A nullary variant has no parentheses.
    fn parse_enum_ctor_tail(&mut self, enum_name: Ident, type_args: Vec<TypeRef>) -> Option<Expr> {
        // The member name of a type path is an identifier; the one keyword admitted there is `from`, the name of the
        // prelude associated function `Set::from` (a reserved word everywhere else).
        let variant = if matches!(self.peek(), TokenKind::KwFrom) {
            let span = self.peek_span();
            self.bump();
            Ident {
                id: self.fresh(),
                name: self.intern("from"),
                span,
            }
        } else {
            self.expect_ident("S0002")?
        };
        // An associated-function call with explicit type arguments of its own, `Type::name::<T, …>(args)`; the call
        // is required (a member is not a value).
        let mut member_type_args = Vec::new();
        if matches!(self.peek(), TokenKind::ColonColon)
            && matches!(self.peek_second(), TokenKind::Lt)
        {
            self.bump(); // ::
            member_type_args = self.parse_type_args_angle()?.0;
            if !matches!(self.peek(), TokenKind::LParen) {
                self.error(
                    "S0003",
                    "'(' expected: a function with type arguments must be called, `Type::name::<…>(…)`",
                    self.peek_span(),
                );
                return None;
            }
        }
        let mut args = Vec::new();
        let mut end = variant.span;
        if matches!(self.peek(), TokenKind::LParen) {
            self.bump(); // (
                         // Inside parentheses, record literals are unambiguous again (NA-04).
            let saved = self.restrict_record_lit;
            self.restrict_record_lit = false;
            if !matches!(self.peek(), TokenKind::RParen) {
                loop {
                    match self.parse_expr() {
                        Some(a) => args.push(a),
                        None => {
                            self.restrict_record_lit = saved;
                            return None;
                        }
                    }
                    if self.eat(&TokenKind::Comma) {
                        if matches!(self.peek(), TokenKind::RParen) {
                            break; // trailing comma
                        }
                        continue;
                    }
                    break;
                }
            }
            self.restrict_record_lit = saved;
            end = self.peek_span();
            self.expect(&TokenKind::RParen, "S0003", ")");
        }
        let id = self.fresh();
        let span = enum_name.span.to(end);
        Some(Expr::EnumCtor {
            id,
            enum_name: Box::new(enum_name),
            type_args: type_args.into_boxed_slice(),
            variant: Box::new(variant),
            member_type_args: member_type_args.into_boxed_slice(),
            args: args.into_boxed_slice(),
            span,
        })
    }

    /// Parses `match scrutinee { pattern => body, … }` (A1.2). The scrutinee is parsed with record
    /// literals restricted (NA-04): a bare `{` opens the match body, so a record-literal scrutinee must be
    /// parenthesized. Arms are comma-separated; a trailing comma is allowed and a comma may be omitted
    /// before the closing brace.
    fn parse_match(&mut self) -> Option<Expr> {
        let start = self.peek_span();
        self.bump(); // match
        let saved = self.restrict_record_lit;
        self.restrict_record_lit = true;
        let scrutinee = self.parse_expr();
        self.restrict_record_lit = saved;
        let scrutinee = scrutinee?;
        if !self.expect(&TokenKind::LBrace, "S0003", "{") {
            return None;
        }
        let mut arms = Vec::new();
        while !matches!(self.peek(), TokenKind::RBrace | TokenKind::Eof) {
            let arm = self.parse_match_arm()?;
            arms.push(arm);
            // Optional separator: a comma, or nothing before the closing brace / next arm.
            self.eat(&TokenKind::Comma);
        }
        let end = self.peek_span();
        if !self.expect(&TokenKind::RBrace, "S0003", "}") {
            return None;
        }
        let id = self.fresh();
        Some(Expr::Match {
            id,
            scrutinee: Box::new(scrutinee),
            arms: exact(arms),
            span: start.to(end),
        })
    }

    /// Parses one `pattern => (expr | block)` arm.
    fn parse_match_arm(&mut self) -> Option<MatchArm> {
        let pstart = self.peek_span();
        let pattern = self.parse_pattern()?;
        if !self.expect(&TokenKind::FatArrow, "S0003", "=>") {
            return None;
        }
        let body = if matches!(self.peek(), TokenKind::LBrace) {
            MatchBody::Block(self.parse_block()?)
        } else {
            // Arm body expression: record literals are unambiguous here (no NA-04 restriction).
            let saved = self.restrict_record_lit;
            self.restrict_record_lit = false;
            let e = self.parse_expr();
            self.restrict_record_lit = saved;
            MatchBody::Expr(e?)
        };
        let end = match &body {
            MatchBody::Expr(e) => e.span(),
            MatchBody::Block(b) => b.span,
        };
        Some(MatchArm {
            pattern,
            body,
            span: pstart.to(end),
        })
    }

    /// Parses a pattern: `_` (wildcard), a literal (`42`, `-1`, `true`, `"s"`, `1.5`), a bare identifier
    /// (nullary variant / constant / binding — resolved in sema), or a constructor form `Name(sub, …)`
    /// with nested sub-patterns. Recursion is depth-guarded (T-O).
    fn parse_pattern(&mut self) -> Option<Pattern> {
        if !self.enter() {
            return None;
        }
        let r = self.parse_pattern_inner();
        self.leave();
        r
    }

    fn parse_pattern_inner(&mut self) -> Option<Pattern> {
        let span = self.peek_span();
        match *self.peek() {
            TokenKind::Ident => {
                let name = self.ident_text(span);
                self.bump();
                if name == "_" {
                    return Some(Pattern::Wildcard { span });
                }
                let (name, span) = self.qualified(name, span);
                let id = self.fresh();
                let ident = Ident {
                    id,
                    name: self.intern(&name),
                    span,
                };
                if matches!(self.peek(), TokenKind::ColonColon) {
                    // `Type::Variant` or `Type::Variant(sub, …)`: a type-qualified variant pattern. The type name
                    // is kept so semantic analysis can check it names the scrutinee's enum.
                    self.bump(); // ::
                    let variant = self.expect_ident("S0002")?;
                    let (subpatterns, end) = if matches!(self.peek(), TokenKind::LParen) {
                        self.parse_variant_subpatterns()?
                    } else {
                        (Box::default(), variant.span)
                    };
                    let vid = self.fresh();
                    Some(Pattern::QualifiedVariant(Box::new(
                        QualifiedVariantPattern {
                            enum_name: ident,
                            id: vid,
                            name: variant,
                            subpatterns,
                            span: span.to(end),
                        },
                    )))
                } else if matches!(self.peek(), TokenKind::LParen) {
                    let (subpatterns, end) = self.parse_variant_subpatterns()?;
                    let vid = self.fresh();
                    Some(Pattern::Variant {
                        id: vid,
                        name: ident,
                        subpatterns,
                        span: span.to(end),
                    })
                } else {
                    Some(Pattern::Ident(ident))
                }
            }
            TokenKind::Int(v) => {
                self.bump();
                Some(Pattern::Int { value: v, span })
            }
            TokenKind::Float(v) => {
                self.bump();
                Some(Pattern::Float { value: v, span })
            }
            TokenKind::KwTrue => {
                self.bump();
                Some(Pattern::Bool { value: true, span })
            }
            TokenKind::KwFalse => {
                self.bump();
                Some(Pattern::Bool { value: false, span })
            }
            TokenKind::Str(index) => {
                self.bump();
                Some(Pattern::Str {
                    value: self.take_string(index),
                    span,
                })
            }
            // A negative numeric literal pattern: `-<int>` or `-<float>`. (Unary minus has no other role
            // in a pattern, so this is unambiguous.)
            TokenKind::Minus => {
                self.bump();
                let lit_span = self.peek_span();
                match *self.peek() {
                    TokenKind::Int(v) => {
                        self.bump();
                        Some(Pattern::Int {
                            value: -v,
                            span: span.to(lit_span),
                        })
                    }
                    TokenKind::IntMinMag => {
                        self.bump();
                        Some(Pattern::Int {
                            value: i64::MIN,
                            span: span.to(lit_span),
                        })
                    }
                    TokenKind::Float(v) => {
                        self.bump();
                        Some(Pattern::Float {
                            value: -v,
                            span: span.to(lit_span),
                        })
                    }
                    _ => {
                        self.error(
                            "S0011",
                            "expected a numeric literal after `-` in a pattern",
                            self.peek_span(),
                        );
                        None
                    }
                }
            }
            _ => {
                self.error("S0011", "pattern expected", span);
                None
            }
        }
    }

    /// Parses the parenthesized payload sub-patterns `(sub, …)` of a variant pattern, the `(` being next; returns them
    /// with the span of the closing `)` (where it is expected, if missing). A trailing comma is allowed.
    fn parse_variant_subpatterns(&mut self) -> Option<(Box<[Pattern]>, Span)> {
        self.bump(); // (
        let mut subpatterns = Vec::new();
        if !matches!(self.peek(), TokenKind::RParen) {
            loop {
                subpatterns.push(self.parse_pattern()?);
                if self.eat(&TokenKind::Comma) {
                    if matches!(self.peek(), TokenKind::RParen) {
                        break; // trailing comma
                    }
                    continue;
                }
                break;
            }
        }
        let end = self.peek_span();
        self.expect(&TokenKind::RParen, "S0003", ")");
        Some((subpatterns.into_boxed_slice(), end))
    }

    /// Parses `TypeName { field: expr, … }` after the type name has been consumed.
    fn parse_record_lit(&mut self, type_name: Ident, type_args: Vec<TypeRef>) -> Option<Expr> {
        self.bump(); // {
                     // Field values are ordinary expressions; record literals are unambiguous inside the braces.
        let saved = self.restrict_record_lit;
        self.restrict_record_lit = false;
        let mut fields = Vec::new();
        if !matches!(self.peek(), TokenKind::RBrace) {
            loop {
                let f_name = match self.expect_ident("S0002") {
                    Some(n) => n,
                    None => {
                        self.restrict_record_lit = saved;
                        return None;
                    }
                };
                if !self.expect(&TokenKind::Colon, "S0003", ":") {
                    self.restrict_record_lit = saved;
                    return None;
                }
                let value = match self.parse_expr() {
                    Some(v) => v,
                    None => {
                        self.restrict_record_lit = saved;
                        return None;
                    }
                };
                let f_span = f_name.span.to(value.span());
                fields.push(FieldInit {
                    name: f_name,
                    value,
                    span: f_span,
                });
                if self.eat(&TokenKind::Comma) {
                    if matches!(self.peek(), TokenKind::RBrace) {
                        break; // trailing comma
                    }
                    continue;
                }
                break;
            }
        }
        self.restrict_record_lit = saved;
        let end = self.peek_span();
        self.expect(&TokenKind::RBrace, "S0003", "}");
        let id = self.fresh();
        Some(Expr::RecordLit {
            id,
            type_name: type_name.clone(),
            type_args: type_args.into_boxed_slice(),
            fields: fields.into_boxed_slice(),
            span: type_name.span.to(end),
        })
    }
}

/// A finished AST list, its spare capacity returned to the allocator. Lists are built by pushing, which leaves
/// capacity for at least four elements (and up to twice the length): kept for the program's whole compilation, that
/// spare capacity would otherwise make up a large part of the syntax tree's memory.
fn exact<T>(v: Vec<T>) -> Vec<T> {
    // A boxed slice has exactly its length (converting discards the spare capacity), and a vector built from one has
    // a capacity equal to its length.
    v.into_boxed_slice().into_vec()
}

fn stmt_span(s: &Stmt) -> Span {
    match s {
        Stmt::Binding { span, .. }
        | Stmt::Assign { span, .. }
        | Stmt::SetField { span, .. }
        | Stmt::If { span, .. }
        | Stmt::While { span, .. }
        | Stmt::Return { span, .. }
        | Stmt::Break { span }
        | Stmt::Continue { span }
        | Stmt::SetIndex { span, .. } => *span,
        Stmt::For(f) => f.span,
        Stmt::Const(c) => c.span,
        Stmt::Expr(e) => e.span(),
        Stmt::Defer(d) => d.span,
        Stmt::Using(u) => u.span,
    }
}

/// The left binding power of the shifts `<<`, `>>`, `>>>` (recognized from adjacent tokens by
/// `Parser::peek_bin_op`): above `&`, below `+` / `-`.
const BP_SHIFT: u8 = 8;

/// Single-token binary operator and its *left binding power* (higher = binds tighter). All left-assoc. From loosest to
/// tightest: `||`; `&&`; `==` `!=`; `<` `<=` `>` `>=`; `|`; `^`; `&`; the shifts ([`BP_SHIFT`]); `+` `-`; `*` `/` `%`.
/// The bitwise operators bind tighter than the comparisons, so `x & 1 == 0` is `(x & 1) == 0`.
fn bin_op(k: &TokenKind) -> Option<(BinOp, u8)> {
    let r = match k {
        TokenKind::PipePipe => (BinOp::Or, 1),
        TokenKind::AmpAmp => (BinOp::And, 2),
        TokenKind::EqEq => (BinOp::Eq, 3),
        TokenKind::BangEq => (BinOp::Ne, 3),
        TokenKind::Lt => (BinOp::Lt, 4),
        TokenKind::Le => (BinOp::Le, 4),
        TokenKind::Gt => (BinOp::Gt, 4),
        TokenKind::Ge => (BinOp::Ge, 4),
        TokenKind::Pipe => (BinOp::BitOr, 5),
        TokenKind::Caret => (BinOp::BitXor, 6),
        TokenKind::Amp => (BinOp::BitAnd, 7),
        TokenKind::Plus => (BinOp::Add, 9),
        TokenKind::Minus => (BinOp::Sub, 9),
        TokenKind::Star => (BinOp::Mul, 10),
        TokenKind::Slash => (BinOp::Div, 10),
        TokenKind::Percent => (BinOp::Rem, 10),
        _ => return None,
    };
    Some(r)
}

/// The visibility given by an optional leading `pub` (A4).
fn visibility(pub_span: Option<Span>) -> Visibility {
    if pub_span.is_some() {
        Visibility::Public
    } else {
        Visibility::Private
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pura_ast::to_sexpr;

    fn sexpr(src: &str) -> String {
        let (_, p) = parse_source("t.pr", src);
        assert!(
            !p.diagnostics.has_errors(),
            "unexpected diagnostics: {:?}",
            p.diagnostics.semantic_ids()
        );
        to_sexpr(&p.program)
    }

    fn errors(src: &str) -> Vec<String> {
        let (_, p) = parse_source("t.pr", src);
        p.diagnostics.semantic_ids()
    }

    // ---- A1.3 generics: grammar / AST / parser ----------------------------------------

    #[test]
    fn generic_record_and_enum_decls_parse() {
        assert_eq!(
            sexpr("record Pair<T, U> { first: T, second: U }"),
            "(program (record Pair (generics (T) (U)) (fields (first:T) (second:U))))"
        );
        assert_eq!(
            sexpr("enum Opt<T> { None, Some(T) }"),
            "(program (enum Opt (generics (T)) (variants (None) (Some T))))"
        );
    }

    #[test]
    fn generic_param_bounds_parse() {
        assert_eq!(
            sexpr("record W<T: Equatable + Printable, U: Hashable> { a: T, b: U }"),
            "(program (record W (generics (T Equatable Printable) (U Hashable)) (fields (a:T) (b:U))))"
        );
    }

    #[test]
    fn nested_type_application_in_type_position_parses() {
        // `Pair<Int, Opt<Bool>>` — the `>>` closes two lists (two `Gt` tokens).
        assert_eq!(
            sexpr("record R { p: Pair<Int, Opt<Bool>> }"),
            "(program (record R (fields (p:Pair<Int, Opt<Bool>>))))"
        );
    }

    #[test]
    fn generic_fn_decl_and_turbofish_call_parse() {
        let s = sexpr("fn id<T>(x: T) -> T { return x }\nfn main() { let a = id::<Int>(5) }");
        assert!(
            s.contains("(fn id (generics (T)) (params (x:T)) (ret T)"),
            "{s}"
        );
        assert!(s.contains("(call id (type-args Int) (int 5))"), "{s}");
    }

    #[test]
    fn turbofish_record_lit_and_enum_ctor_parse() {
        let s = sexpr(
            "fn main() { let p = Pair::<Int, String> { first: 1, second: \"x\" }\n  let o = Opt::<Int>::None }",
        );
        assert!(
            s.contains("(record-lit Pair (type-args Int, String) (first (int 1))"),
            "{s}"
        );
        assert!(s.contains("(enum-ctor Opt::None (type-args Int))"), "{s}");
    }

    #[test]
    fn bare_angle_in_expression_position_is_comparison_not_type_args() {
        // `a < b` stays a comparison; only `::<` introduces type args (disambiguation).
        let s = sexpr("fn main() { let c = a < b }");
        assert!(s.contains("(binary < (name a) (name b))"), "{s}");
    }

    #[test]
    fn empty_angles_rejected() {
        assert!(errors("record R<> { x: Int }").contains(&"syntax:S0006".to_string()));
        assert!(errors("record R { x: Pair<> }").contains(&"syntax:S0006".to_string()));
    }

    #[test]
    fn higher_kinded_param_rejected() {
        assert!(errors("record R<T<Int>> { x: Int }").contains(&"syntax:S0006".to_string()));
    }

    #[test]
    fn record_decl_literal_and_field_access_parse() {
        // Record declaration.
        assert_eq!(
            sexpr("record Point { x: Int, y: Int }"),
            "(program (record Point (fields (x:Int) (y:Int))))"
        );
        // Record literal (trailing comma allowed) + field access, inside a function.
        let s = sexpr("fn main() { let p = Point { x: 1, y: 2 }\n  let a = p.x }");
        assert!(
            s.contains("(record-lit Point (x (int 1)) (y (int 2)))"),
            "record literal s-expr: {s}"
        );
        assert!(s.contains("(field (name p) x)"), "field access s-expr: {s}");
    }

    #[test]
    fn enum_decl_and_constructor_parse() {
        // Enum declaration: nullary, single-payload, and multi-payload variants.
        assert_eq!(
            sexpr("enum Status { Offline, Online(Bool), Pair(Int, Int) }"),
            "(program (enum Status (variants (Offline) (Online Bool) (Pair Int Int))))"
        );
        // Constructors: nullary (no parens) and with arguments, inside a function.
        let s = sexpr(
            "enum Status { Offline, Online(Bool) }\nfn main() {\n  let a = Status::Offline\n  let b = Status::Online(true)\n}",
        );
        assert!(
            s.contains("(enum-ctor Status::Offline)"),
            "nullary ctor s-expr: {s}"
        );
        assert!(
            s.contains("(enum-ctor Status::Online (bool true))"),
            "payload ctor s-expr: {s}"
        );
    }

    #[test]
    fn enum_empty_payload_list_is_a_syntax_error() {
        // `V()` is rejected — a nullary variant is written without parentheses.
        assert!(
            errors("enum E { V() }").contains(&"syntax:S0010".to_string()),
            "empty payload list must be S0010"
        );
    }

    #[test]
    fn match_expression_parses() {
        let s = sexpr(
            "enum Status { Offline, Online(Int) }\nfn main() {\n  let x = match Status::Offline {\n    Offline => 0,\n    Online(n) => n,\n    _ => -1\n  }\n}",
        );
        assert!(
            s.contains("(match (enum-ctor Status::Offline)"),
            "match head: {s}"
        );
        assert!(
            s.contains("(arm (pat-ident Offline) => (int 0))"),
            "nullary arm: {s}"
        );
        assert!(
            s.contains("(arm (pat-variant Online (pat-ident n)) => (name n))"),
            "variant arm with binding: {s}"
        );
        assert!(
            s.contains("(arm _ => (unary - (int 1)))"),
            "wildcard arm: {s}"
        );
    }

    #[test]
    fn negative_int_literal_pattern_parses() {
        let s = sexpr("fn main() { match 0 { -1 => { } _ => { } } }");
        assert!(
            s.contains("(arm (pat-int -1) =>"),
            "negative literal pattern: {s}"
        );
    }

    #[test]
    fn match_literal_and_block_arms_parse() {
        let s = sexpr(
            "fn main() {\n  var r = 0\n  match 2 {\n    1 => { r = 10 }\n    2 => { r = 20 }\n    _ => { r = 0 }\n  }\n}",
        );
        assert!(s.contains("(match (int 2)"), "literal match head: {s}");
        assert!(
            s.contains("(arm (pat-int 1) => (block (assign r (int 10))))"),
            "literal arm with block body: {s}"
        );
    }

    #[test]
    fn record_literal_in_condition_head_needs_parens() {
        // A bare record literal in an `if` head is NOT a record literal — `{` opens the block (NA-04).
        // `if Flag { }` parses as: condition = name `Flag`, then an (empty) block — no error.
        assert!(
            !errors("fn main() { if Flag { } }").iter().any(|_| true),
            "bare ident in if-head is a condition, not a record literal"
        );
        // Parenthesized, it IS a record literal condition.
        let s = sexpr("fn main() { if (Flag { }) { } }");
        assert!(
            s.contains("(record-lit Flag)"),
            "parenthesized record literal in if-head: {s}"
        );
    }

    #[test]
    fn simple_main() {
        let s = sexpr("fn main() { let x = 2 + 2 }");
        assert_eq!(
            s,
            "(program (fn main (params) (block (let x (binary + (int 2) (int 2))))))"
        );
    }

    #[test]
    fn precedence() {
        let s = sexpr("fn main() { let x = 1 + 2 * 3 }");
        assert_eq!(s, "(program (fn main (params) (block (let x (binary + (int 1) (binary * (int 2) (int 3)))))))");
    }

    #[test]
    fn comparison_and_logic_precedence() {
        let s = sexpr("fn main() { let b = 1 < 2 && 3 == 3 }");
        assert_eq!(
            s,
            "(program (fn main (params) (block (let b (binary && (binary < (int 1) (int 2)) (binary == (int 3) (int 3)))))))"
        );
    }

    #[test]
    fn unary_and_calls() {
        let s = sexpr("fn main() { print(-1, !true) }");
        assert_eq!(
            s,
            "(program (fn main (params) (block (expr (call print (unary - (int 1)) (unary ! (bool true)))))))"
        );
    }

    #[test]
    fn if_else_while_return() {
        let s = sexpr("fn f(n: Int) -> Int { if n < 0 { return 0 } else { return n }\nwhile n > 0 { n = n - 1 }\nreturn n }");
        assert!(s.contains("(if (binary < (name n) (int 0))"));
        assert!(s.contains("(while (binary > (name n) (int 0))"));
        assert!(s.contains("(ret Int)"));
    }

    #[test]
    fn statements_separated_by_newline() {
        // no ';', separated by a newline
        let s = sexpr("fn main() {\n  let a = 1\n  let b = 2\n}");
        assert_eq!(
            s,
            "(program (fn main (params) (block (let a (int 1)) (let b (int 2)))))"
        );
    }

    #[test]
    fn two_stmts_same_line_without_semicolon_is_error() {
        let e = errors("fn main() { let a = 1 let b = 2 }");
        assert!(e.contains(&"syntax:S0005".to_string()), "got {e:?}");
    }

    #[test]
    fn toplevel_executable_rejected() {
        let e = errors("print(1)");
        assert_eq!(e, vec!["syntax:S0001".to_string()]);
    }

    #[test]
    fn missing_expr_diag() {
        let e = errors("fn main() { let x = }");
        assert!(e.contains(&"syntax:S0004".to_string()));
    }

    #[test]
    fn assignment_vs_equality() {
        let s = sexpr("fn main() { var a = 1\n a = a + 1 }");
        assert!(s.contains("(assign a (binary + (name a) (int 1)))"));
    }

    // ---- Checkpoint M0.1: i64::MIN boundaries (T-B/T-C) -------------------------------

    #[test]
    fn i64_min_literal_is_valid() {
        let s = sexpr("fn main() { let x = -9223372036854775808 }");
        assert!(s.contains("(int -9223372036854775808)"), "got {s}");
    }

    #[test]
    fn negative_normal_is_unary_over_literal() {
        let s = sexpr("fn main() { let x = -5 }");
        assert!(s.contains("(unary - (int 5))"), "got {s}");
    }

    #[test]
    fn bare_min_magnitude_is_range_error() {
        let e = errors("fn main() { let x = 9223372036854775808 }");
        assert!(e.contains(&"lexical:L0004".to_string()), "got {e:?}");
    }

    #[test]
    fn double_negative_min() {
        // `- -MIN` = unary over the i64::MIN literal (negation overflow is checked later).
        let s = sexpr("fn main() { let x = - -9223372036854775808 }");
        assert!(
            s.contains("(unary - (int -9223372036854775808))"),
            "got {s}"
        );
    }

    // ---- Associativity --------------------------------------------------------------

    #[test]
    fn subtraction_is_left_associative() {
        let s = sexpr("const K = 10 - 3 - 2");
        assert_eq!(
            s,
            "(program (const K (binary - (binary - (int 10) (int 3)) (int 2))))"
        );
    }

    // ---- Statement termination in multiline expressions (point 2) --------------------

    #[test]
    fn newline_does_not_break_binary_in_progress() {
        // operator at end of line: the expression continues on the next line (deterministic).
        let s = sexpr("fn main() { let x = 1 +\n 2 }");
        assert_eq!(
            s,
            "(program (fn main (params) (block (let x (binary + (int 1) (int 2))))))"
        );
    }

    #[test]
    fn multiline_call_arguments() {
        let s = sexpr("fn main() { print(\n  1,\n  2\n) }");
        assert!(s.contains("(call print (int 1) (int 2))"), "got {s}");
    }

    #[test]
    fn multiline_parenthesized() {
        let s = sexpr("fn main() { let x = (\n  1 + 2\n) }");
        assert!(s.contains("(let x (binary + (int 1) (int 2)))"), "got {s}");
    }

    #[test]
    fn incomplete_expr_after_operator_is_error() {
        let e = errors("const K = 1 +");
        assert!(e.contains(&"syntax:S0004".to_string()), "got {e:?}");
    }

    // ---- Error recovery + empty/malformed input (point 3) ----------------------------

    #[test]
    fn empty_input_is_ok() {
        let (_, p) = parse_source("t.pr", "");
        assert!(!p.diagnostics.has_errors());
        assert_eq!(to_sexpr(&p.program), "(program)");
    }

    #[test]
    fn whitespace_and_comment_only_is_ok() {
        let (_, p) = parse_source("t.pr", "  // só comentário\n\n");
        assert!(!p.diagnostics.has_errors());
        assert_eq!(to_sexpr(&p.program), "(program)");
    }

    #[test]
    fn recovery_continues_after_bad_item() {
        // invalid top-level item followed by a valid function: diagnostic + parsed function.
        let (_, p) = parse_source("t.pr", "garbage +\nfn ok() { let a = 1 }");
        assert!(p.diagnostics.has_errors());
        let s = to_sexpr(&p.program);
        assert!(s.contains("(fn ok "), "recovered? got {s}");
    }

    // ---- Syntactic depth limit (T-O / point 3) ---------------------------------------

    #[test]
    fn deep_nesting_is_limited_not_crash() {
        // Many nested parentheses: must emit S0007 and NOT overflow the stack.
        let src = format!("const K = {}1{}", "(".repeat(2000), ")".repeat(2000));
        let (_, p) = parse_source("t.pr", src);
        assert!(
            p.diagnostics
                .semantic_ids()
                .iter()
                .any(|d| d == "syntax:S0007"),
            "expected S0007; got {:?}",
            p.diagnostics.semantic_ids()
        );
    }

    #[test]
    fn deep_nested_blocks_are_bounded_not_runaway() {
        // deep-nesting regression: deeply nested statement blocks must be rejected with a controlled
        // S0007 and a **bounded** number of diagnostics — never a non-progressing recovery loop that
        // accumulates diagnostics without end. Previously this drove `diags` to multi-GiB and aborted.
        let depth = 4000;
        let src = format!(
            "fn main() {{ {} let x = 1 {} }}",
            "if true { ".repeat(depth),
            "}".repeat(depth)
        );
        let (_, p) = parse_source("t.pr", src);
        let ids = p.diagnostics.semantic_ids();
        assert!(
            ids.iter().any(|d| d == "syntax:S0007"),
            "expected S0007; got {} ids",
            ids.len()
        );
        // Diagnostics scale at worst O(tokens); the token count here is ~4 * depth, so a few times
        // `depth` is a generous, clearly-bounded ceiling (the bug produced millions for this input).
        assert!(
            ids.len() < depth * 8,
            "diagnostics must be bounded by input size, got {} for depth {depth}",
            ids.len()
        );
    }

    #[test]
    fn recovery_on_a_stray_closing_brace_terminates() {
        // The minimal shape of the non-progressing loop: a stray `}` at the top level. `synchronize()`
        // stops *on* `}` without consuming it; `recover()` forces progress so `parse_program` cannot
        // spin. Must terminate with a bounded diagnostic set.
        let (_, p) = parse_source("t.pr", "}}}}".to_string());
        assert!(p.diagnostics.has_errors());
        assert!(
            p.diagnostics.semantic_ids().len() <= 8,
            "a handful of stray braces must yield a handful of diagnostics, got {}",
            p.diagnostics.semantic_ids().len()
        );
    }

    // ---- §2 recover() complementary validation (no recovery regressions) -------------------
    // Each case must terminate (the test itself hanging would be the failure) with a bounded
    // diagnostic set, and recovery must still resume at the right boundary without consuming valid
    // tokens indiscriminately. These guard the `recover()` + `enter()`/`leave()` changes.

    /// A valid function following orphan closing braces at the top level is still parsed (recovery
    /// consumes the stray `}` and resumes at the `fn` boundary — not indiscriminate consumption).
    #[test]
    fn recovery_orphan_braces_then_valid_fn() {
        let (_, p) = parse_source("t.pr", "}} fn ok() { let a = 1 }".to_string());
        assert!(p.diagnostics.has_errors());
        let s = to_sexpr(&p.program);
        assert!(
            s.contains("(fn ok "),
            "valid fn after orphan braces must parse: {s}"
        );
        assert!(p.diagnostics.semantic_ids().len() <= 8);
    }

    /// A closing delimiter belonging to a higher context (an extra `}` after a complete function body)
    /// ends that context; the valid function is parsed and the stray brace is a bounded top-level error.
    #[test]
    fn recovery_closing_delimiter_of_higher_context() {
        let (_, p) = parse_source("t.pr", "fn a() { let x = 1 } }".to_string());
        assert!(p.diagnostics.has_errors());
        assert!(to_sexpr(&p.program).contains("(fn a "), "fn a must parse");
    }

    /// Truncated input at EOF (missing operand and closing braces) terminates controlled — no hang.
    #[test]
    fn recovery_truncated_at_eof_terminates() {
        let (_, p) = parse_source("t.pr", "fn a() { let x = ".to_string());
        assert!(p.diagnostics.has_errors());
        assert!(p.diagnostics.semantic_ids().len() <= 8);
    }

    /// A valid declaration following a malformed one is recovered at the declaration boundary.
    #[test]
    fn recovery_valid_decl_after_malformed_decl() {
        // `fn` with a missing name is malformed; the following complete fn must still parse.
        let (_, p) = parse_source("t.pr", "fn () { } fn ok() { let a = 1 }".to_string());
        assert!(p.diagnostics.has_errors());
        assert!(
            to_sexpr(&p.program).contains("(fn ok "),
            "valid decl after a malformed decl must parse"
        );
    }

    /// A valid statement following a malformed statement is recovered at the statement boundary.
    #[test]
    fn recovery_valid_stmt_after_malformed_stmt() {
        let (_, p) = parse_source("t.pr", "fn a() { let = 1\n let y = 2 }".to_string());
        assert!(p.diagnostics.has_errors());
        assert!(
            to_sexpr(&p.program).contains("(fn a "),
            "fn body must still parse to a block"
        );
        // bounded diagnostics for a small malformed input
        assert!(p.diagnostics.semantic_ids().len() <= 8);
    }

    /// Multiple independent syntax errors are each reported and recovery continues to the end, with a
    /// diagnostic count bounded by (not wildly exceeding) the number of errors.
    #[test]
    fn recovery_multiple_independent_errors() {
        let (_, p) = parse_source(
            "t.pr",
            "garbage1 +\n fn ok1() { let a = 1 }\n garbage2 *\n fn ok2() { let b = 2 }".to_string(),
        );
        assert!(p.diagnostics.has_errors());
        let s = to_sexpr(&p.program);
        assert!(
            s.contains("(fn ok1 ") && s.contains("(fn ok2 "),
            "both valid fns must parse: {s}"
        );
        assert!(p.diagnostics.semantic_ids().len() <= 12);
    }

    /// Nested malformed blocks terminate controlled and recovery reaches the following valid function.
    #[test]
    fn recovery_nested_malformed_blocks() {
        let (_, p) = parse_source(
            "t.pr",
            "fn a() { if true { let = } while false { let z } }\n fn ok() { let a = 1 }"
                .to_string(),
        );
        assert!(p.diagnostics.has_errors());
        assert!(
            to_sexpr(&p.program).contains("(fn ok "),
            "valid fn after nested malformed blocks"
        );
        assert!(p.diagnostics.semantic_ids().len() <= 16);
    }

    /// Depth accounting is restored after a failed `enter()`: a deep expression that trips S0007 must
    /// not leave the depth counter elevated, so a shallow valid function *after* it parses normally
    /// (a leak would make the later, shallow construct spuriously hit the limit).
    #[test]
    fn depth_accounting_restored_after_failed_enter() {
        let src = format!(
            "const K = {}1{}\n fn ok() {{ let a = 1 }}",
            "(".repeat(600),
            ")".repeat(600)
        );
        let (_, p) = parse_source("t.pr", src);
        let ids = p.diagnostics.semantic_ids();
        assert!(
            ids.iter().any(|d| d == "syntax:S0007"),
            "deep const must trip S0007"
        );
        assert!(
            to_sexpr(&p.program).contains("(fn ok "),
            "shallow fn after a depth-limited const must parse (depth restored): {:?}",
            ids
        );
    }

    /// Depth accounting is restored after error propagation unwinds several levels: a deep *block*
    /// structure (which trips S0007 and recovers) followed by a valid top-level function still parses
    /// the function — the depth counter returned to baseline during recovery.
    #[test]
    fn depth_accounting_restored_after_error_propagation() {
        let src = format!(
            "fn deep() {{ {} let x = 1 {} }}\n fn ok() {{ let a = 1 }}",
            "if true { ".repeat(400),
            "}".repeat(400)
        );
        let (_, p) = parse_source("t.pr", src);
        assert!(p
            .diagnostics
            .semantic_ids()
            .iter()
            .any(|d| d == "syntax:S0007"));
        assert!(
            to_sexpr(&p.program).contains("(fn ok "),
            "valid fn after deep recovered blocks must parse (depth restored)"
        );
    }

    // ---- A2: function types, the postfix call chain, value turbofish ---------------------------------

    #[test]
    fn postfix_call_chain_is_left_associative() {
        let s = sexpr("fn main() { f(1)(2) }");
        assert!(s.contains("(apply (call f (int 1)) (int 2))"), "{s}");
        let s = sexpr("fn main() { a.b(1).c }");
        assert!(
            s.contains("(field (apply (field (name a) b) (int 1)) c)"),
            "{s}"
        );
        let s = sexpr("fn main() { (g)(1) }");
        assert!(s.contains("(apply (name g) (int 1))"), "{s}");
    }

    #[test]
    fn postfix_binds_tighter_than_unary() {
        let s = sexpr("fn main() { let x = -f(1)\n let y = !g()(2) }");
        assert!(s.contains("(unary - (call f (int 1)))"), "{s}");
        assert!(s.contains("(unary ! (apply (call g) (int 2)))"), "{s}");
    }

    #[test]
    fn value_turbofish_is_a_generic_name() {
        let s = sexpr("fn main() { let f = id::<Int>\n id::<Int>(1) }");
        assert!(s.contains("(name id (type-args Int))"), "{s}");
        assert!(s.contains("(call id (type-args Int) (int 1))"), "{s}");
    }

    #[test]
    fn function_types_parse_right_associatively() {
        let s = sexpr("fn main() { let f: fn(Int) -> fn(Int) -> Int = g\n let h: fn() -> Unit = k\n let t: fn(Int, Bool,) -> Box<fn(Int) -> Int> = u }");
        assert!(s.contains("fn(Int) -> fn(Int) -> Int"), "{s}");
        assert!(s.contains("fn() -> Unit"), "{s}");
        assert!(s.contains("fn(Int, Bool) -> Box<fn(Int) -> Int>"), "{s}");
        // The return type is mandatory in a function type.
        assert_eq!(
            errors("fn main() { let f: fn(Int) = g }"),
            vec!["syntax:S0003"]
        );
    }

    #[test]
    fn a_call_suffix_on_a_postfix_expression_needs_its_paren_on_the_same_line() {
        // After a call result, a `(` on the next line starts a new statement; after a bare name the named
        // call form still applies (unchanged).
        let s = sexpr("fn main() {\n let y = f(1)\n (2)\n}");
        assert!(!s.contains("apply"), "{s}");
        let s = sexpr("fn main() {\n let y = f\n (2)\n}");
        assert!(s.contains("(call f (int 2))"), "{s}");
    }

    #[test]
    fn deeply_nested_function_types_and_call_chains_are_depth_guarded() {
        // Both are recursive productions bounded by the syntax-depth guard: a controlled S0007, never a stack
        // overflow.
        let ty = format!("{}Int{}", "fn(".repeat(400), ") -> Int".repeat(400));
        let ids = errors(&format!("fn main() {{ let f: {ty} = g }}"));
        assert!(ids.iter().any(|d| d == "syntax:S0007"), "{ids:?}");
        let chain = format!("fn main() {{ f{} }}", "(1)".repeat(400));
        let ids = errors(&chain);
        assert!(ids.iter().any(|d| d == "syntax:S0007"), "{ids:?}");
    }

    /// Parses `src` on a thread with a 1 MiB stack, renders it, and destroys the tree there.
    fn render_on_small_stack(src: String) -> (Vec<String>, String) {
        std::thread::Builder::new()
            .stack_size(1024 * 1024)
            .spawn(move || {
                let (_, parsed) = parse_source("t.pr", src);
                let ids = parsed.diagnostics.semantic_ids();
                let text = pura_ast::to_sexpr(&parsed.program);
                (ids, text)
            })
            .expect("spawn")
            .join()
            .expect("parsed, rendered and dropped on a 1 MiB stack")
    }

    #[test]
    fn unbounded_chains_parse_render_and_drop_iteratively() {
        // Binary-operator, field-access and `else if` chains are bounded by no syntax-depth level; parsing,
        // rendering and destroying them must not recurse along the chain. The rendering is exactly the
        // recursive form's.
        let n = 200_000;
        let (ids, text) = render_on_small_stack(format!(
            "fn main() {{ let x = {} }}",
            vec!["1"; n].join(" + ")
        ));
        assert!(ids.is_empty(), "{ids:?}");
        let expected = format!(
            "{}(int 1){}",
            "(binary + ".repeat(n - 1),
            " (int 1))".repeat(n - 1)
        );
        assert!(text.contains(&format!("(let x {expected})")));

        let (ids, text) =
            render_on_small_stack(format!("fn main() {{ print(r{}) }}", ".a".repeat(n)));
        assert!(ids.is_empty(), "{ids:?}");
        let expected = format!("{}(name r){}", "(field ".repeat(n), " a)".repeat(n));
        assert!(text.contains(&expected));

        let mut src = "fn main() { if c { f(0) }".to_string();
        for i in 1..n {
            src.push_str(&format!(" else if c {{ f({i}) }}"));
        }
        src.push_str(" else { f(-1) } }");
        let (ids, text) = render_on_small_stack(src);
        assert!(ids.is_empty(), "{ids:?}");
        let link = |i: i64| format!("(if (name c) (block (expr (call f (int {i})))) (else ");
        let mut expected: String = (0..n as i64).map(link).collect();
        expected.push_str("(block (expr (call f (unary - (int 1)))))");
        expected.push_str(&"))".repeat(n));
        assert!(text.contains(&expected));
    }

    #[test]
    fn if_chain_spans_run_to_the_end_of_the_chain() {
        // Every `if` of an `else if` chain spans from its own `if` to the end of the whole chain.
        let src = "fn main() {\n    if a { f() } else if b { g() } else { h() }\n}";
        let (_, parsed) = parse_source("t.pr", src);
        let Item::Func(f) = &parsed.program.items[0] else {
            panic!("function expected")
        };
        let Stmt::If {
            span, else_branch, ..
        } = &f.body.stmts[0]
        else {
            panic!("if expected")
        };
        // One past the `}` closing the `else` block (spans are half-open); it precedes `\n}`.
        let end = src.rfind('}').unwrap() as u32 - 1;
        assert_eq!((span.lo, span.hi), (16, end));
        let Some(eb) = else_branch else {
            panic!("else expected")
        };
        let ElseBranch::If(inner) = eb.as_ref() else {
            panic!("else if expected")
        };
        assert_eq!(
            (stmt_span(inner).lo, stmt_span(inner).hi),
            (src.find("if b").unwrap() as u32, end)
        );
    }

    #[test]
    fn closure_literals_parse_in_expression_position() {
        let s = sexpr("fn main() { let f = fn(x: Int) -> Int { return x } }");
        assert!(
            s.contains("(closure (params (x:Int)) (ret Int) (block (return (name x))))"),
            "{s}"
        );
        // A named literal, no return type, a trailing comma, nested literals.
        let s = sexpr("fn main() { let f = fn me(a: Int,) { let g = fn() {} } }");
        assert!(s.contains("(closure me (params (a:Int)) (block"), "{s}");
        assert!(s.contains("(closure (params) (block))"), "{s}");
        // A parenthesized literal may be called; record literals are allowed inside a literal in a condition.
        assert!(errors("fn main() { let x = (fn(a: Int) -> Int { return a })(1) }").is_empty());
        assert!(errors("fn main() { if g(fn() -> R { return R { a: 1 } }) { } }").is_empty());
    }

    #[test]
    fn a_closure_literal_called_directly_is_rejected() {
        assert_eq!(
            errors("fn main() { let x = fn(a: Int) -> Int { return a }(1) }"),
            vec!["syntax:S0012".to_string()]
        );
        // On the next line, `(` starts a new statement instead (the line rule for calls).
        assert!(errors("fn main() { let f = fn() {}\n(1) }").is_empty());
    }

    #[test]
    fn a_statement_starting_with_fn_is_rejected_without_cascading_errors() {
        assert_eq!(
            errors("fn main() {\n    fn inner(a: Int) { }\n    let x = 1\n}"),
            vec!["syntax:S0013".to_string()]
        );
        assert_eq!(
            errors("fn main() {\n    fn() { }\n}"),
            vec!["syntax:S0013".to_string()]
        );
    }
}

#[cfg(test)]
mod a4_tests;
#[cfg(test)]
mod a5_tests;
#[cfg(test)]
mod bitwise_tests;
#[cfg(test)]
mod capacity_tests;
#[cfg(test)]
mod member_tests;
