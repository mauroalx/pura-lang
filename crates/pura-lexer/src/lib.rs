//! Lexer for the Milestone 0 subset of Pura-Lang.
//!
//! **Decision (ADR-0021 / Reuse First):** a **hand-written** lexer (no external deps) — full
//! control over byte spans (T-N) and diagnostics; `logos` was evaluated and kept in reserve
//! for later should performance require it.
//!
//! Contracts (MILESTONE_0): canonical offsets **in bytes** (T-D/T-N); ASCII identifiers in
//! M0.1 (Unicode is a future evolution, documented as a limitation); `//` line comments;
//! integer (i64) and float (f64) numbers; UTF-8 strings with basic escapes; integer-literal
//! overflow is a **lexical** diagnostic (T-B/T-C).

use pura_diagnostics::{Category, Diagnostic, Diagnostics, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_span::Span;

#[derive(Clone, Debug, PartialEq)]
pub enum TokenKind {
    // M0 reserved keywords.
    KwFn,
    KwLet,
    KwVar,
    KwConst,
    KwIf,
    KwElse,
    KwWhile,
    KwReturn,
    KwTrue,
    KwFalse,
    /// `record` (A1.1).
    KwRecord,
    /// `enum` (A1.2).
    KwEnum,
    /// `match` (A1.2).
    KwMatch,
    /// `using` (A3, reserved with bytecode v6): a resource scope.
    KwUsing,
    /// `defer` (A3, reserved with bytecode v6): a cleanup registration.
    KwDefer,
    /// `import` (A4): a module import.
    KwImport,
    /// `from` (A4): a selective, wildcard or re-export import.
    KwFrom,
    /// `as` (A4): an import alias.
    KwAs,
    /// `pub` (A4): public visibility.
    KwPub,
    // Literals and names.
    Ident(String),
    Int(i64),
    /// Magnitude exactly equal to `i64::MAX + 1` (9223372036854775808): representable
    /// **only** as `-9223372036854775808` (i64::MIN). On its own (positive) it is an error in
    /// the parser. Contract T-B/T-C (separate the unary minus from the literal).
    IntMinMag,
    Float(f64),
    Str(String),
    // Punctuation and operators.
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Colon,
    ColonColon, // :: (enum constructor, A1.2)
    Semi,
    Dot,      // . (field access, A1.1)
    Arrow,    // ->
    FatArrow, // => (match arm, A1.2)
    Eq,       // =
    EqEq,     // ==
    BangEq,   // !=
    Lt,       // <
    Le,       // <=
    Gt,       // >
    Ge,       // >=
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    AmpAmp,   // &&
    PipePipe, // ||
    Bang,     // !
    Question, // ? (error propagation)
    /// `@` (A4): the start of a rooted module path. Produced only immediately after `import` or `from`; anywhere else
    /// `@` stays the lexical error `L0001`.
    At,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// Result of tokenization: tokens (terminated by `Eof`) + lexical diagnostics.
pub struct Lexed {
    pub tokens: Vec<Token>,
    pub diagnostics: Diagnostics,
}

struct Lexer<'a> {
    src: &'a str,
    // (byte offset, character) for each char of the source.
    chars: Vec<(u32, char)>,
    i: usize,
    diags: Diagnostics,
    /// Base of this file in a shared global offset space (A4). Every produced span is `base + local offset`; the
    /// caller guarantees `base + src.len()` fits in `u32` (`pura_span::SourceSet::add`). Zero for a single file.
    base: u32,
    /// True when the previous token is `import` or `from`: only there may `@` start a rooted module path.
    at_allowed: bool,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str) -> Self {
        Self::with_budget(src, DEFAULT_DIAGNOSTIC_BUDGET)
    }

    fn with_budget(src: &'a str, budget: usize) -> Self {
        Self::with_base(src, budget, 0)
    }

    fn with_base(src: &'a str, budget: usize, base: u32) -> Self {
        let chars = src.char_indices().map(|(o, c)| (o as u32, c)).collect();
        Lexer {
            src,
            chars,
            i: 0,
            diags: Diagnostics::with_budget(budget),
            base,
            at_allowed: false,
        }
    }

    /// A file-local span shifted into the global offset space (saturating: the caller's offset-space check makes
    /// saturation unreachable, and it can never wrap).
    fn global(&self, span: Span) -> Span {
        Span::new(
            self.base.saturating_add(span.lo),
            self.base.saturating_add(span.hi),
        )
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.i).map(|&(_, c)| c)
    }

    fn peek2(&self) -> Option<char> {
        self.chars.get(self.i + 1).map(|&(_, c)| c)
    }

    /// Byte offset of the current char (or end of source).
    fn offset(&self) -> u32 {
        self.chars
            .get(self.i)
            .map_or(self.src.len() as u32, |&(o, _)| o)
    }

    fn bump(&mut self) -> Option<(u32, char)> {
        let r = self.chars.get(self.i).copied();
        if r.is_some() {
            self.i += 1;
        }
        r
    }

    fn error(&mut self, code: &'static str, msg: impl Into<String>, span: Span) {
        let span = self.global(span);
        self.diags
            .push(Diagnostic::error(Category::Lexical, code, msg, span));
    }

    fn run(mut self) -> Lexed {
        let mut tokens = Vec::new();
        loop {
            self.skip_trivia();
            let start = self.offset();
            let Some(c) = self.peek() else {
                let eof = self.global(Span::point(self.src.len() as u32));
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span: eof,
                });
                break;
            };
            let tok = if c.is_ascii_digit() {
                self.lex_number()
            } else if c == '_' || c.is_ascii_alphabetic() {
                self.lex_ident_or_keyword()
            } else if c == '"' {
                self.lex_string()
            } else {
                self.lex_symbol()
            };
            if let Some(kind) = tok {
                self.at_allowed = matches!(kind, TokenKind::KwImport | TokenKind::KwFrom);
                let span = self.global(Span::new(start, self.offset()));
                tokens.push(Token { kind, span });
            }
            // On error, lex_* has already consumed at least 1 char and returned None; continue.
        }
        Lexed {
            tokens,
            diagnostics: self.diags,
        }
    }

    fn skip_trivia(&mut self) {
        loop {
            match self.peek() {
                Some(c) if c == ' ' || c == '\t' || c == '\n' || c == '\r' => {
                    self.bump();
                }
                Some('/') if self.peek2() == Some('/') => {
                    // line comment
                    while let Some(c) = self.peek() {
                        if c == '\n' {
                            break;
                        }
                        self.bump();
                    }
                }
                _ => break,
            }
        }
    }

    fn lex_number(&mut self) -> Option<TokenKind> {
        let start = self.offset();
        while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
            self.bump();
        }
        let mut is_float = false;
        // fraction: '.' followed by a digit
        if self.peek() == Some('.') && matches!(self.peek2(), Some(d) if d.is_ascii_digit()) {
            is_float = true;
            self.bump(); // '.'
            while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                self.bump();
            }
        }
        // exponent
        if matches!(self.peek(), Some('e' | 'E')) {
            is_float = true;
            self.bump();
            if matches!(self.peek(), Some('+' | '-')) {
                self.bump();
            }
            if !matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                let span = Span::new(start, self.offset());
                self.error("L0007", "numeric exponent without digits", span);
            }
            while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                self.bump();
            }
        }
        let end = self.offset();
        let text = &self.src[start as usize..end as usize];
        if is_float {
            match text.parse::<f64>() {
                Ok(v) => Some(TokenKind::Float(v)),
                Err(_) => {
                    self.error("L0008", "invalid float literal", Span::new(start, end));
                    Some(TokenKind::Float(0.0))
                }
            }
        } else {
            // Parse by MAGNITUDE (u64): the sign decision (incl. i64::MIN) is the parser's,
            // separating the unary minus from the literal (T-B/T-C).
            const I64_MIN_MAG: u64 = (i64::MAX as u64) + 1; // 9223372036854775808
            match text.parse::<u64>() {
                Ok(v) if v <= i64::MAX as u64 => Some(TokenKind::Int(v as i64)),
                Ok(v) if v == I64_MIN_MAG => Some(TokenKind::IntMinMag),
                _ => {
                    self.error(
                        "L0004",
                        format!("integer literal out of range for Int (i64): {text}"),
                        Span::new(start, end),
                    );
                    Some(TokenKind::Int(0))
                }
            }
        }
    }

    fn lex_ident_or_keyword(&mut self) -> Option<TokenKind> {
        let start = self.offset();
        while matches!(self.peek(), Some(c) if c == '_' || c.is_ascii_alphanumeric()) {
            self.bump();
        }
        let text = &self.src[start as usize..self.offset() as usize];
        let kind = match text {
            "fn" => TokenKind::KwFn,
            "let" => TokenKind::KwLet,
            "var" => TokenKind::KwVar,
            "const" => TokenKind::KwConst,
            "if" => TokenKind::KwIf,
            "else" => TokenKind::KwElse,
            "while" => TokenKind::KwWhile,
            "return" => TokenKind::KwReturn,
            "true" => TokenKind::KwTrue,
            "false" => TokenKind::KwFalse,
            "record" => TokenKind::KwRecord,
            "enum" => TokenKind::KwEnum,
            "match" => TokenKind::KwMatch,
            "using" => TokenKind::KwUsing,
            "defer" => TokenKind::KwDefer,
            "import" => TokenKind::KwImport,
            "from" => TokenKind::KwFrom,
            "as" => TokenKind::KwAs,
            "pub" => TokenKind::KwPub,
            _ => TokenKind::Ident(text.to_string()),
        };
        Some(kind)
    }

    fn lex_string(&mut self) -> Option<TokenKind> {
        let start = self.offset();
        self.bump(); // opening quote
        let mut value = String::new();
        loop {
            match self.peek() {
                None | Some('\n') => {
                    self.error(
                        "L0002",
                        "unterminated string",
                        Span::new(start, self.offset()),
                    );
                    return None;
                }
                Some('"') => {
                    self.bump();
                    return Some(TokenKind::Str(value));
                }
                Some('\\') => {
                    let esc_start = self.offset();
                    self.bump(); // '\'
                    match self.peek() {
                        Some('n') => {
                            value.push('\n');
                            self.bump();
                        }
                        Some('t') => {
                            value.push('\t');
                            self.bump();
                        }
                        Some('r') => {
                            value.push('\r');
                            self.bump();
                        }
                        Some('\\') => {
                            value.push('\\');
                            self.bump();
                        }
                        Some('"') => {
                            value.push('"');
                            self.bump();
                        }
                        Some('0') => {
                            value.push('\0');
                            self.bump();
                        }
                        other => {
                            let end = other.map_or(self.offset(), |_| self.offset() + 1);
                            self.error(
                                "L0003",
                                "invalid escape sequence",
                                Span::new(esc_start, end),
                            );
                            if other.is_some() {
                                self.bump();
                            }
                        }
                    }
                }
                Some(c) => {
                    value.push(c);
                    self.bump();
                }
            }
        }
    }

    fn lex_symbol(&mut self) -> Option<TokenKind> {
        let start = self.offset();
        let c = self.peek().expect("lex_symbol with empty source");
        // two-char operators
        let two = (c, self.peek2());
        let kind = match two {
            ('-', Some('>')) => {
                self.bump();
                self.bump();
                TokenKind::Arrow
            }
            ('=', Some('=')) => {
                self.bump();
                self.bump();
                TokenKind::EqEq
            }
            ('=', Some('>')) => {
                self.bump();
                self.bump();
                TokenKind::FatArrow
            }
            ('!', Some('=')) => {
                self.bump();
                self.bump();
                TokenKind::BangEq
            }
            ('<', Some('=')) => {
                self.bump();
                self.bump();
                TokenKind::Le
            }
            ('>', Some('=')) => {
                self.bump();
                self.bump();
                TokenKind::Ge
            }
            ('&', Some('&')) => {
                self.bump();
                self.bump();
                TokenKind::AmpAmp
            }
            ('|', Some('|')) => {
                self.bump();
                self.bump();
                TokenKind::PipePipe
            }
            (':', Some(':')) => {
                self.bump();
                self.bump();
                TokenKind::ColonColon
            }
            _ => {
                self.bump();
                match c {
                    '(' => TokenKind::LParen,
                    ')' => TokenKind::RParen,
                    '{' => TokenKind::LBrace,
                    '}' => TokenKind::RBrace,
                    ',' => TokenKind::Comma,
                    ':' => TokenKind::Colon,
                    ';' => TokenKind::Semi,
                    '.' => TokenKind::Dot,
                    '=' => TokenKind::Eq,
                    '<' => TokenKind::Lt,
                    '>' => TokenKind::Gt,
                    '+' => TokenKind::Plus,
                    '-' => TokenKind::Minus,
                    '*' => TokenKind::Star,
                    '/' => TokenKind::Slash,
                    '%' => TokenKind::Percent,
                    '!' => TokenKind::Bang,
                    '?' => TokenKind::Question,
                    '@' if self.at_allowed => TokenKind::At,
                    '&' => {
                        self.error(
                            "L0005",
                            "lone '&' operator; use '&&'",
                            Span::new(start, self.offset()),
                        );
                        return None;
                    }
                    '|' => {
                        self.error(
                            "L0005",
                            "lone '|' operator; use '||'",
                            Span::new(start, self.offset()),
                        );
                        return None;
                    }
                    other => {
                        self.error(
                            "L0001",
                            format!("unexpected character: {other:?}"),
                            Span::new(start, self.offset()),
                        );
                        return None;
                    }
                }
            }
        };
        Some(kind)
    }
}

/// Tokenizes `src`, returning tokens (terminated by `Eof`) and lexical diagnostics.
#[must_use]
pub fn lex(src: &str) -> Lexed {
    Lexer::new(src).run()
}

/// Tokenizes `src` under an explicit compilation-wide diagnostic budget.
///
/// The pipeline threads the **remaining** shared budget into the lexer so lexical diagnostics draw on
/// the single compilation-wide budget together with later stages, rather than each stage getting a fresh
/// per-stage budget. `lex` is the default-budget form.
#[must_use]
pub fn lex_with_budget(src: &str, budget: usize) -> Lexed {
    Lexer::with_budget(src, budget).run()
}

/// Tokenizes `src` as one file of a multi-file compilation (A4): every token and diagnostic span is shifted by `base`
/// into the shared global offset space (`pura_span::SourceSet`). `base` MUST come from `SourceSet::add`, which
/// guarantees `base + src.len()` fits in `u32`. With `base == 0` this is exactly [`lex_with_budget`].
#[must_use]
pub fn lex_with_base(src: &str, budget: usize, base: u32) -> Lexed {
    Lexer::with_base(src, budget, base).run()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a4_keywords_are_tokens_and_at_is_contextual() {
        assert_eq!(
            kinds("import from as pub"),
            vec![
                TokenKind::KwImport,
                TokenKind::KwFrom,
                TokenKind::KwAs,
                TokenKind::KwPub,
                TokenKind::Eof
            ]
        );
        // `@` right after `import`/`from` (whitespace allowed between them) is the root marker.
        assert_eq!(
            kinds("import @lib")[..3],
            [
                TokenKind::KwImport,
                TokenKind::At,
                TokenKind::Ident("lib".into())
            ]
        );
        assert_eq!(kinds("from  @x")[1], TokenKind::At);
        // Anywhere else it stays L0001 (and produces no token).
        let l = lex("let x = @");
        assert_eq!(l.diagnostics.semantic_ids(), vec!["lexical:L0001"]);
        let l = lex("import a @b");
        assert_eq!(l.diagnostics.semantic_ids(), vec!["lexical:L0001"]);
    }

    #[test]
    fn a4_base_shifts_every_span_and_diagnostic() {
        let base = 1000;
        let l = lex_with_base("import a\n@", 100, base);
        let spans: Vec<(u32, u32)> = l.tokens.iter().map(|t| (t.span.lo, t.span.hi)).collect();
        assert_eq!(spans, vec![(1000, 1006), (1007, 1008), (1010, 1010)]);
        let d = &l.diagnostics.items()[0];
        assert_eq!((d.code, d.span.lo, d.span.hi), ("L0001", 1009, 1010));
        // Base 0 is the single-file lexer.
        let a = lex_with_base("fn f() {}", 100, 0);
        let b = lex("fn f() {}");
        assert_eq!(
            a.tokens.iter().map(|t| t.span).collect::<Vec<_>>(),
            b.tokens.iter().map(|t| t.span).collect::<Vec<_>>()
        );
    }

    fn kinds(src: &str) -> Vec<TokenKind> {
        lex(src).tokens.into_iter().map(|t| t.kind).collect()
    }

    #[test]
    fn keywords_and_idents() {
        let k = kinds("fn main let x true");
        assert_eq!(k[0], TokenKind::KwFn);
        assert_eq!(k[1], TokenKind::Ident("main".into()));
        assert_eq!(k[2], TokenKind::KwLet);
        assert_eq!(k[3], TokenKind::Ident("x".into()));
        assert_eq!(k[4], TokenKind::KwTrue);
        assert_eq!(k[5], TokenKind::Eof);
    }

    #[test]
    fn numbers_int_float() {
        let k = kinds("10 1.5 2e3");
        assert_eq!(k[0], TokenKind::Int(10));
        assert_eq!(k[1], TokenKind::Float(1.5));
        assert!(matches!(k[2], TokenKind::Float(_)));
    }

    #[test]
    fn int_overflow_is_lexical_diag() {
        let out = lex("99999999999999999999");
        assert!(out.diagnostics.has_errors());
        assert_eq!(
            out.diagnostics.semantic_ids(),
            vec!["lexical:L0004".to_string()]
        );
    }

    #[test]
    fn i64_max_is_int() {
        let out = lex("9223372036854775807");
        assert!(!out.diagnostics.has_errors());
        assert_eq!(out.tokens[0].kind, TokenKind::Int(i64::MAX));
    }

    #[test]
    fn i64_min_magnitude_is_special_token_no_error() {
        // magnitude of i64::MIN: valid only when negated (the parser decides). The lexer does not error.
        let out = lex("9223372036854775808");
        assert!(!out.diagnostics.has_errors());
        assert_eq!(out.tokens[0].kind, TokenKind::IntMinMag);
    }

    #[test]
    fn above_min_magnitude_overflows() {
        let out = lex("9223372036854775809");
        assert_eq!(
            out.diagnostics.semantic_ids(),
            vec!["lexical:L0004".to_string()]
        );
    }

    #[test]
    fn operators_two_char() {
        let k = kinds("a == b && c -> d");
        assert!(k.contains(&TokenKind::EqEq));
        assert!(k.contains(&TokenKind::AmpAmp));
        assert!(k.contains(&TokenKind::Arrow));
    }

    #[test]
    fn string_escapes() {
        let out = lex(r#""a\nb\"c""#);
        assert!(!out.diagnostics.has_errors());
        assert_eq!(out.tokens[0].kind, TokenKind::Str("a\nb\"c".into()));
    }

    #[test]
    fn unterminated_string() {
        let out = lex("\"abc");
        assert_eq!(
            out.diagnostics.semantic_ids(),
            vec!["lexical:L0002".to_string()]
        );
    }

    #[test]
    fn line_comment_skipped() {
        let k = kinds("1 // comentário\n2");
        assert_eq!(k[0], TokenKind::Int(1));
        assert_eq!(k[1], TokenKind::Int(2));
    }

    #[test]
    fn unknown_char_diag() {
        let out = lex("@");
        assert_eq!(
            out.diagnostics.semantic_ids(),
            vec!["lexical:L0001".to_string()]
        );
    }

    #[test]
    fn spans_are_byte_offsets() {
        // Multibyte string: "á" = quote(1) + á(2 bytes) + quote(1) = bytes 0..4.
        let out = lex("\"á\"");
        assert!(!out.diagnostics.has_errors());
        assert_eq!(out.tokens[0].span, Span::new(0, 4));
        assert_eq!(out.tokens[0].kind, TokenKind::Str("á".into()));
    }

    #[test]
    fn non_ascii_identifier_is_lexical_error_m0() {
        // Documented M0.1 limitation: ASCII-only identifiers.
        let out = lex("á");
        assert_eq!(
            out.diagnostics.semantic_ids(),
            vec!["lexical:L0001".to_string()]
        );
    }
}
