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

#[derive(Clone, Copy, Debug, PartialEq)]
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
    /// `for` (A5): a collection loop.
    KwFor,
    /// `in` (A5): separates a `for` loop's bindings from its iterable.
    KwIn,
    /// `break` (A5): leaves the innermost loop.
    KwBreak,
    /// `continue` (A5): starts the innermost loop's next iteration.
    KwContinue,
    // Literals and names.
    /// An identifier; its text is the source text at the token's span.
    Ident,
    Int(i64),
    /// Magnitude exactly equal to `i64::MAX + 1` (9223372036854775808): representable
    /// **only** as `-9223372036854775808` (i64::MIN). On its own (positive) it is an error in
    /// the parser. Contract T-B/T-C (separate the unary minus from the literal).
    IntMinMag,
    Float(f64),
    /// A string literal: its decoded value is `Lexed::strings[i]` (escapes resolved, so it is not the source text).
    Str(u32),
    // Punctuation and operators.
    LParen,
    RParen,
    LBrace,
    RBrace,
    /// `[` (A5): a collection literal or an index suffix.
    LBracket,
    /// `]` (A5).
    RBracket,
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
    /// `&` (bitwise and). Before bitwise operators existed a lone `&` was the lexical error `L0005`.
    Amp,
    /// `|` (bitwise or). Before bitwise operators existed a lone `|` was the lexical error `L0005`.
    Pipe,
    /// `^` (bitwise exclusive or).
    Caret,
    /// `~` (bitwise complement).
    Tilde,
    Bang,     // !
    Question, // ? (error propagation)
    /// `@` (A4): the start of a rooted module path. Produced only immediately after `import` or `from`; anywhere else
    /// `@` stays the lexical error `L0001`.
    At,
    Eof,
}

#[derive(Clone, Copy, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// Result of tokenization: tokens (terminated by `Eof`) + lexical diagnostics.
pub struct Lexed {
    pub tokens: Vec<Token>,
    /// The decoded values of the string literals, indexed by [`TokenKind::Str`].
    pub strings: Vec<String>,
    pub diagnostics: Diagnostics,
}

struct Lexer<'a> {
    src: &'a str,
    /// Byte offset of the current character in `src` (always at a character boundary).
    i: usize,
    /// The decoded string literals so far.
    strings: Vec<String>,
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
        Lexer {
            src,
            i: 0,
            strings: Vec::new(),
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
        self.src[self.i..].chars().next()
    }

    fn peek2(&self) -> Option<char> {
        let mut rest = self.src[self.i..].chars();
        rest.next();
        rest.next()
    }

    /// Byte offset of the current char (or end of source).
    fn offset(&self) -> u32 {
        self.i as u32
    }

    fn bump(&mut self) -> Option<(u32, char)> {
        let c = self.peek()?;
        let at = self.i as u32;
        self.i += c.len_utf8();
        Some((at, c))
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
            } else if c == 'r' && self.raw_string_ahead() {
                self.lex_raw_string()
            } else if c == '_' || c.is_ascii_alphabetic() {
                self.lex_ident_or_keyword()
            } else if self.src[self.i..].starts_with("\"\"\"") {
                self.lex_multiline_string()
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
            // Kept while the file is parsed: no spare capacity.
            tokens: tokens.into_boxed_slice().into_vec(),
            strings: self.strings,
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

    /// Consumes the digits of a numeric literal in `radix`, with `_` separators, appending the digits (without the
    /// separators) to `out`. Returns whether every separator stands between two digits (no leading, trailing or
    /// doubled `_`) and, with `alnum_tail`, the first ASCII alphanumeric character that follows and is not a digit of
    /// `radix` (such characters are consumed as part of the literal, so `0x1G` is one malformed literal).
    fn scan_digits(
        &mut self,
        radix: u32,
        out: &mut String,
        alnum_tail: bool,
    ) -> (bool, Option<char>) {
        let mut separators_ok = true;
        let mut after_digit = false;
        let mut bad = None;
        loop {
            match self.peek() {
                Some('_') => {
                    self.bump();
                    let digit_follows = matches!(self.peek(), Some(c) if c.is_digit(radix));
                    separators_ok &= after_digit && digit_follows;
                    after_digit = false;
                }
                Some(c) if c.is_digit(radix) => {
                    out.push(c);
                    self.bump();
                    after_digit = true;
                }
                Some(c) if alnum_tail && c.is_ascii_alphanumeric() => {
                    bad.get_or_insert(c);
                    self.bump();
                    after_digit = true;
                }
                _ => break,
            }
        }
        (separators_ok, bad)
    }

    fn lex_number(&mut self) -> Option<TokenKind> {
        let start = self.offset();
        if self.peek() == Some('0') {
            let radix = match self.peek2() {
                Some('x') => 16,
                Some('o') => 8,
                Some('b') => 2,
                _ => 0,
            };
            if radix != 0 {
                return Some(self.lex_radix_int(start, radix));
            }
        }
        let mut digits = String::new();
        let (mut separators_ok, _) = self.scan_digits(10, &mut digits, false);
        let mut is_float = false;
        // fraction: '.' followed by a digit
        if self.peek() == Some('.') && matches!(self.peek2(), Some(d) if d.is_ascii_digit()) {
            is_float = true;
            self.bump(); // '.'
            digits.push('.');
            separators_ok &= self.scan_digits(10, &mut digits, false).0;
        }
        // exponent
        if matches!(self.peek(), Some('e' | 'E')) {
            is_float = true;
            self.bump();
            digits.push('e');
            if let Some(sign @ ('+' | '-')) = self.peek() {
                self.bump();
                digits.push(sign);
            }
            if !matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                let span = Span::new(start, self.offset());
                self.error("L0007", "numeric exponent without digits", span);
            }
            separators_ok &= self.scan_digits(10, &mut digits, false).0;
        }
        let end = self.offset();
        let source_text = &self.src[start as usize..end as usize];
        if !separators_ok {
            self.error(
                "L0009",
                format!("misplaced digit separator in `{source_text}`: `_` must stand between two digits"),
                Span::new(start, end),
            );
            return Some(if is_float {
                TokenKind::Float(0.0)
            } else {
                TokenKind::Int(0)
            });
        }
        let text = digits.as_str();
        if is_float {
            // The literal's value is the nearest binary64 (round-half-to-even). A value that rounds to infinity is not
            // a valid `Float` literal (the largest finite value, about 1.7976931348623157e308, is accepted); a value
            // below the smallest subnormal rounds to a subnormal or to zero, which are ordinary representable values.
            // The sign is not part of the literal (`-1e400` is the negation of `1e400`), so one check covers both.
            match text.parse::<f64>() {
                Ok(v) if v.is_infinite() => {
                    self.error(
                        "L0008",
                        format!(
                            "float literal out of range for Float (f64): {source_text} rounds to infinity"
                        ),
                        Span::new(start, end),
                    );
                    Some(TokenKind::Float(0.0))
                }
                Ok(v) => Some(TokenKind::Float(v)),
                Err(_) => {
                    self.error("L0008", "invalid float literal", Span::new(start, end));
                    Some(TokenKind::Float(0.0))
                }
            }
        } else {
            Some(self.int_from_magnitude(
                text.parse::<u64>().ok(),
                source_text,
                Span::new(start, end),
            ))
        }
    }

    /// The token of an integer literal whose magnitude is `magnitude` (`None` when it does not fit in `u64`). The
    /// magnitude is checked against the range of `Int`: the sign decision (including `i64::MIN`) is the parser's, which
    /// keeps the unary minus apart from the literal.
    fn int_from_magnitude(
        &mut self,
        magnitude: Option<u64>,
        source_text: &str,
        span: Span,
    ) -> TokenKind {
        const I64_MIN_MAG: u64 = (i64::MAX as u64) + 1; // 9223372036854775808
        match magnitude {
            Some(v) if v <= i64::MAX as u64 => TokenKind::Int(v as i64),
            Some(v) if v == I64_MIN_MAG => TokenKind::IntMinMag,
            _ => {
                self.error(
                    "L0004",
                    format!("integer literal out of range for Int (i64): {source_text}"),
                    span,
                );
                TokenKind::Int(0)
            }
        }
    }

    /// An integer literal with a radix prefix: `0x` (hexadecimal, digits `0-9`, `a-f`, `A-F`), `0o` (octal) or `0b`
    /// (binary), with `_` separators between digits. Its value is a magnitude like a decimal literal's: it must fit in
    /// `Int` (`0x8000_0000_0000_0000` only as the operand of a unary minus), and is never reinterpreted as a negative
    /// two's-complement bit pattern.
    fn lex_radix_int(&mut self, start: u32, radix: u32) -> TokenKind {
        self.bump(); // '0'
        self.bump(); // radix letter
        let mut digits = String::new();
        let (separators_ok, bad) = self.scan_digits(radix, &mut digits, true);
        let end = self.offset();
        let span = Span::new(start, end);
        let source_text = &self.src[start as usize..end as usize];
        let name = match radix {
            16 => "hexadecimal",
            8 => "octal",
            _ => "binary",
        };
        let problem = if let Some(c) = bad {
            Some(format!(
                "invalid digit `{c}` in {name} literal `{source_text}`"
            ))
        } else if digits.is_empty() {
            Some(format!("{name} literal `{source_text}` has no digits"))
        } else if !separators_ok {
            Some(format!(
                "misplaced digit separator in `{source_text}`: `_` must stand between two digits"
            ))
        } else {
            None
        };
        if let Some(message) = problem {
            self.error("L0009", message, span);
            return TokenKind::Int(0);
        }
        let magnitude = u64::from_str_radix(&digits, radix).ok();
        self.int_from_magnitude(magnitude, source_text, span)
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
            "for" => TokenKind::KwFor,
            "in" => TokenKind::KwIn,
            "break" => TokenKind::KwBreak,
            "continue" => TokenKind::KwContinue,
            _ => TokenKind::Ident,
        };
        Some(kind)
    }

    /// Records a string literal's value and returns its token.
    fn push_string(&mut self, value: String) -> TokenKind {
        // A literal takes at least its two quotes and offsets fit in `u32`, so there are fewer than 2^31 literals and
        // the index always fits.
        let index = u32::try_from(self.strings.len()).unwrap_or(u32::MAX);
        self.strings.push(value);
        TokenKind::Str(index)
    }

    /// One escape sequence of a (non-raw) string literal, at a `\`: `\n`, `\t`, `\r`, `\\`, `\"`, `\0`, or `\u{H…}`
    /// with 1 to 6 hexadecimal digits naming a Unicode scalar value (not a surrogate, at most `10FFFF`). An invalid
    /// escape is `L0003` and contributes nothing to the value.
    fn lex_escape(&mut self, value: &mut String) {
        let esc_start = self.offset();
        self.bump(); // '\'
        let simple = match self.peek() {
            Some('n') => Some('\n'),
            Some('t') => Some('\t'),
            Some('r') => Some('\r'),
            Some('\\') => Some('\\'),
            Some('"') => Some('"'),
            Some('0') => Some('\0'),
            _ => None,
        };
        if let Some(c) = simple {
            value.push(c);
            self.bump();
            return;
        }
        if self.peek() == Some('u') {
            self.bump(); // 'u'
            let mut code: u32 = 0;
            let mut count = 0usize;
            let mut closed = false;
            if self.peek() == Some('{') {
                self.bump();
                while let Some(c) = self.peek() {
                    if c == '}' {
                        self.bump();
                        closed = true;
                        break;
                    }
                    let Some(d) = c.to_digit(16) else { break };
                    if count < 6 {
                        code = code * 16 + d;
                    }
                    count += 1;
                    self.bump();
                }
            }
            let span = Span::new(esc_start, self.offset());
            if !closed || count == 0 || count > 6 {
                self.error(
                    "L0003",
                    "invalid Unicode escape: `\\u{...}` takes 1 to 6 hexadecimal digits between braces",
                    span,
                );
            } else if let Some(c) = char::from_u32(code) {
                value.push(c);
            } else {
                self.error(
                    "L0003",
                    format!("invalid Unicode escape: U+{code:X} is not a Unicode scalar value"),
                    span,
                );
            }
            return;
        }
        let other = self.peek();
        let end = other.map_or(self.offset(), |c| self.offset() + c.len_utf8() as u32);
        self.error(
            "L0003",
            "invalid escape sequence",
            Span::new(esc_start, end),
        );
        if other.is_some() {
            self.bump();
        }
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
                    return Some(self.push_string(value));
                }
                Some('\\') => self.lex_escape(&mut value),
                Some(c) => {
                    value.push(c);
                    self.bump();
                }
            }
        }
    }

    /// A multi-line string literal: `"""`, then any characters (newlines included) and the escapes of an ordinary
    /// string, then `"""`. A line break directly after the opening delimiter is not part of the value; nothing else is
    /// removed (no indentation stripping). The first `"""` closes the literal.
    fn lex_multiline_string(&mut self) -> Option<TokenKind> {
        let start = self.offset();
        for _ in 0..3 {
            self.bump();
        }
        if self.peek() == Some('\n') {
            self.bump();
        } else if self.peek() == Some('\r') && self.peek2() == Some('\n') {
            self.bump();
            self.bump();
        }
        let mut value = String::new();
        loop {
            match self.peek() {
                None => {
                    self.error(
                        "L0002",
                        "unterminated multi-line string",
                        Span::new(start, self.offset()),
                    );
                    return None;
                }
                Some('"') if self.src[self.i..].starts_with("\"\"\"") => {
                    for _ in 0..3 {
                        self.bump();
                    }
                    return Some(self.push_string(value));
                }
                Some('\\') => self.lex_escape(&mut value),
                Some(c) => {
                    value.push(c);
                    self.bump();
                }
            }
        }
    }

    /// `r`, then zero or more `#`, then `"`: the start of a raw string literal.
    fn raw_string_ahead(&self) -> bool {
        let mut rest = self.src[self.i..].chars();
        rest.next(); // 'r'
        for c in rest {
            match c {
                '#' => {}
                '"' => return true,
                _ => return false,
            }
        }
        false
    }

    /// A raw string literal: `r`, N `#` (N >= 0), `"`, any characters (newlines included, no escapes), `"`, N `#`.
    /// The value is the text between the quotes exactly as written. Each `"` is checked against at most the `#` run
    /// that follows it, so lexing stays linear in the literal's length.
    fn lex_raw_string(&mut self) -> Option<TokenKind> {
        let start = self.offset();
        self.bump(); // 'r'
        let mut hashes = 0usize;
        while self.peek() == Some('#') {
            self.bump();
            hashes += 1;
        }
        self.bump(); // opening quote
        let body_start = self.i;
        loop {
            match self.peek() {
                None => {
                    self.error(
                        "L0002",
                        "unterminated raw string",
                        Span::new(start, self.offset()),
                    );
                    return None;
                }
                Some('"') => {
                    let after = &self.src.as_bytes()[self.i + 1..];
                    let closes =
                        after.len() >= hashes && after[..hashes].iter().all(|&b| b == b'#');
                    if closes {
                        let value = self.src[body_start..self.i].to_string();
                        self.bump();
                        for _ in 0..hashes {
                            self.bump();
                        }
                        return Some(self.push_string(value));
                    }
                    self.bump();
                }
                Some(_) => {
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
                    '[' => TokenKind::LBracket,
                    ']' => TokenKind::RBracket,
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
                    // Bitwise operators. `L0005` (the former "lone `&`/`|`" error) is no longer produced; the code
                    // stays reserved and is never reused. `<<`, `>>` and `>>>` are not tokens: the expression parser
                    // recognizes them from adjacent `<` / `>` tokens, so nested type arguments still close with
                    // separate `>` tokens.
                    '&' => TokenKind::Amp,
                    '|' => TokenKind::Pipe,
                    '^' => TokenKind::Caret,
                    '~' => TokenKind::Tilde,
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
            [TokenKind::KwImport, TokenKind::At, TokenKind::Ident]
        );
        assert_eq!(kinds("from  @x")[1], TokenKind::At);
        // Anywhere else it stays L0001 (and produces no token).
        let l = lex("let x = @");
        assert_eq!(l.diagnostics.semantic_ids(), vec!["lexical:L0001"]);
        let l = lex("import a @b");
        assert_eq!(l.diagnostics.semantic_ids(), vec!["lexical:L0001"]);
    }

    #[test]
    fn bitwise_operator_tokens() {
        use TokenKind as K;
        assert_eq!(
            kinds("a & b | c ^ ~d"),
            vec![
                K::Ident,
                K::Amp,
                K::Ident,
                K::Pipe,
                K::Ident,
                K::Caret,
                K::Tilde,
                K::Ident,
                K::Eof
            ]
        );
        // `&&` / `||` stay single tokens (longest match); a third character starts a new token.
        assert_eq!(
            kinds("a&&&b||| c"),
            vec![
                K::Ident,
                K::AmpAmp,
                K::Amp,
                K::Ident,
                K::PipePipe,
                K::Pipe,
                K::Ident,
                K::Eof
            ]
        );
        // The lexer has no shift tokens: `<<`, `>>`, `>>>` are single `<` / `>` tokens (the parser joins adjacent ones),
        // while `<=` / `>=` remain tokens.
        assert_eq!(
            kinds("<< >>> >>= <<="),
            vec![
                K::Lt,
                K::Lt,
                K::Gt,
                K::Gt,
                K::Gt,
                K::Gt,
                K::Ge,
                K::Lt,
                K::Le,
                K::Eof
            ]
        );
        // `L0005` (a lone `&` / `|`) is no longer produced.
        for src in ["a & b", "a | b", "|x| x", "&"] {
            assert!(lex(src).diagnostics.semantic_ids().is_empty(), "{src}");
        }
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
        let src = "fn main let x true";
        let k = kinds(src);
        assert_eq!(k[0], TokenKind::KwFn);
        assert_eq!(k[1], TokenKind::Ident);
        assert_eq!(k[2], TokenKind::KwLet);
        assert_eq!(k[3], TokenKind::Ident);
        // An identifier's text is the source text at its span.
        let toks = lex(src).tokens;
        let text = |t: &Token| &src[t.span.lo as usize..t.span.hi as usize];
        assert_eq!((text(&toks[1]), text(&toks[3])), ("main", "x"));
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

    /// The single diagnostic of lexing `src` as `(id, source text under its span)`, and the first token.
    fn one_diag(src: &str) -> ((String, String), TokenKind) {
        let out = lex(src);
        let items = out.diagnostics.items();
        assert_eq!(
            items.len(),
            1,
            "for {src}: {:?}",
            out.diagnostics.semantic_ids()
        );
        let d = &items[0];
        let text = src[d.span.lo as usize..d.span.hi as usize].to_string();
        ((d.semantic_id(), text), out.tokens[0].kind)
    }

    /// The value of the single `Float` token of `src`, which must lex without diagnostics.
    fn float_of(src: &str) -> f64 {
        let out = lex(src);
        assert!(
            out.diagnostics.is_empty(),
            "for {src}: {:?}",
            out.diagnostics.semantic_ids()
        );
        match out.tokens[0].kind {
            TokenKind::Float(v) => v,
            ref k => panic!("for {src}: not a Float token: {k:?}"),
        }
    }

    /// The exact decimal value halfway between `f64::MAX` and 2^1024 (that is, 2^1024 - 2^970). Ties round to even,
    /// and `f64::MAX`'s significand is odd, so this value rounds to infinity.
    const OVERFLOW_179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792: &str = "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792";

    #[test]
    fn float_literal_rounding_to_infinity_is_a_lexical_error() {
        let halfway = format!("{OVERFLOW_179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792}.0");
        for src in [
            "1e400",
            "1.0e309",
            "1.7976931348623159e308",
            halfway.as_str(),
            "1e99999999999999999999",
        ] {
            let ((id, text), kind) = one_diag(src);
            assert_eq!(id, "lexical:L0008", "for {src}");
            // Located on the whole literal; the token keeps a finite placeholder so parsing can continue.
            assert_eq!(text, src);
            assert_eq!(kind, TokenKind::Float(0.0), "for {src}");
        }
        // The sign is not part of the literal: `-1e400` is `-` applied to an invalid literal.
        let out = lex("-1e400");
        assert_eq!(
            out.diagnostics.semantic_ids(),
            vec!["lexical:L0008".to_string()]
        );
        let d = &out.diagnostics.items()[0];
        assert_eq!((d.span.lo, d.span.hi), (1, 6));
        // In context, the error does not stop lexing what follows.
        let out = lex("let x = 1e400 + 2.5");
        assert_eq!(
            out.diagnostics.semantic_ids(),
            vec!["lexical:L0008".to_string()]
        );
        assert!(out.tokens.iter().any(|t| t.kind == TokenKind::Float(2.5)));
    }

    #[test]
    fn largest_finite_float_literal_is_accepted() {
        assert_eq!(float_of("1.7976931348623157e308"), f64::MAX);
        // Values above `f64::MAX` but below the halfway point round down to it.
        assert_eq!(float_of("1.7976931348623158e308"), f64::MAX);
        let below_halfway = format!("{}1.0", &OVERFLOW_179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792[..OVERFLOW_179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.len() - 1]);
        assert_eq!(float_of(&below_halfway), f64::MAX);
        // Zero with a huge exponent is zero, not an overflow.
        assert_eq!(float_of("0e999999").to_bits(), 0);
        assert_eq!(float_of("0.0e400").to_bits(), 0);
    }

    #[test]
    fn float_literal_underflow_keeps_the_nearest_representable_value() {
        // Below half the smallest subnormal: positive zero.
        assert_eq!(float_of("1e-400").to_bits(), 0);
        assert_eq!(float_of("2e-324").to_bits(), 0);
        // The smallest subnormal and values that round to it.
        assert_eq!(float_of("5e-324").to_bits(), 1);
        assert_eq!(float_of("4.9406564584124654e-324").to_bits(), 1);
        assert_eq!(float_of("3e-324").to_bits(), 1);
        // The smallest normal value.
        assert_eq!(float_of("2.2250738585072014e-308"), f64::MIN_POSITIVE);
        // A subnormal between them is kept exactly.
        assert_eq!(float_of("1e-310"), 1e-310);
        assert!(float_of("1e-310").is_subnormal());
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
        assert_eq!(out.tokens[0].kind, TokenKind::Str(0));
        assert_eq!(out.strings, vec!["a\nb\"c".to_string()]);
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
        assert_eq!(out.tokens[0].kind, TokenKind::Str(0));
        assert_eq!(out.strings, vec!["á".to_string()]);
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

    fn ids(src: &str) -> Vec<String> {
        lex(src).diagnostics.semantic_ids()
    }

    fn one_string(src: &str) -> String {
        let l = lex(src);
        assert!(
            l.diagnostics.semantic_ids().is_empty(),
            "{src}: {:?}",
            l.diagnostics.semantic_ids()
        );
        assert!(matches!(l.tokens[0].kind, TokenKind::Str(0)), "{src}");
        assert_eq!(l.tokens.len(), 2, "{src}");
        l.strings[0].clone()
    }

    #[test]
    fn radix_literals_have_the_value_of_their_digits() {
        for (src, v) in [
            ("0x0", 0),
            ("0xff", 255),
            ("0xFF", 255),
            ("0xDead_Beef", 0xDEAD_BEEF),
            ("0o17", 15),
            ("0o7_7_7", 0o777),
            ("0b0", 0),
            ("0b1010_1010", 0b1010_1010),
            ("0x7fff_ffff_ffff_ffff", i64::MAX),
            (
                "0b111111111111111111111111111111111111111111111111111111111111111",
                i64::MAX,
            ),
            ("0o777777777777777777777", i64::MAX),
        ] {
            assert_eq!(kinds(src), vec![TokenKind::Int(v), TokenKind::Eof], "{src}");
            assert!(ids(src).is_empty(), "{src}");
        }
        // The magnitude of i64::MIN is only the operand of a unary minus, as in decimal.
        assert_eq!(kinds("0x8000_0000_0000_0000")[0], TokenKind::IntMinMag);
        // One past it, and anything wider than 64 bits, is out of range.
        for src in [
            "0x8000_0000_0000_0001",
            "0xffff_ffff_ffff_ffff",
            "0x1_0000_0000_0000_0000",
        ] {
            assert_eq!(ids(src), vec!["lexical:L0004"], "{src}");
        }
    }

    #[test]
    fn malformed_radix_literals_are_one_diagnosed_literal() {
        for src in [
            "0x", "0b", "0o", "0x_1", "0x1_", "0x1__2", "0xg", "0x1G", "0b102", "0o8", "0b1e5",
        ] {
            let got = ids(src);
            assert_eq!(got, vec!["lexical:L0009"], "{src}");
            assert_eq!(kinds(src), vec![TokenKind::Int(0), TokenKind::Eof], "{src}");
        }
        // A `.` ends a radix literal (there are no radix floats): `0o1.x` is `0o1`, `.`, `x`.
        assert_eq!(
            kinds("0o1.x")[..3],
            [TokenKind::Int(1), TokenKind::Dot, TokenKind::Ident]
        );
        // Uppercase prefixes are not radix prefixes: `0X1F` is `0` followed by the identifier `X1F`.
        assert_eq!(kinds("0X1F")[..2], [TokenKind::Int(0), TokenKind::Ident]);
    }

    #[test]
    fn digit_separators_stand_between_digits() {
        for (src, k) in [
            ("1_000", TokenKind::Int(1000)),
            ("1_2_3", TokenKind::Int(123)),
            ("9_223_372_036_854_775_807", TokenKind::Int(i64::MAX)),
            ("1_000.000_1", TokenKind::Float(1000.0001)),
            ("1e1_0", TokenKind::Float(1e10)),
            ("6.022_140_76e2_3", TokenKind::Float(6.022_140_76e23)),
        ] {
            assert_eq!(kinds(src), vec![k, TokenKind::Eof], "{src}");
            assert!(ids(src).is_empty(), "{src}");
        }
        for src in [
            "1_",
            "1__0",
            "1_.5",
            "1.5_",
            "1e_5",
            "1e5_",
            "1_e5",
            "9_223_372_036_854_775_80_8_",
        ] {
            let got = ids(src);
            assert!(
                got.iter()
                    .any(|i| i == "lexical:L0009" || i == "lexical:L0007"),
                "{src}: {got:?}"
            );
        }
        // Out of range after removing the separators is still L0004.
        assert_eq!(ids("9_223_372_036_854_775_809"), vec!["lexical:L0004"]);
        // A leading underscore makes an identifier, as before.
        assert_eq!(kinds("_1")[0], TokenKind::Ident);
    }

    #[test]
    fn unicode_escapes_name_scalar_values() {
        assert_eq!(one_string(r#""\u{41}""#), "A");
        assert_eq!(one_string(r#""\u{e9}\u{00E9}""#), "éé");
        assert_eq!(one_string(r#""\u{1F600}""#), "😀");
        assert_eq!(one_string(r#""\u{10FFFF}""#), "\u{10FFFF}");
        assert_eq!(one_string(r#""\u{0}""#), "\0");
        assert_eq!(one_string(r#""\u{00000A}""#), "\n");
        for src in [
            r#""\u{}""#,
            r#""\u{1234567}""#,
            r#""\u{110000}""#,
            r#""\u{D800}""#,
            r#""\u{DFFF}""#,
            r#""\u41""#,
            r#""\u{41""#,
            r#""\u{4g}""#,
            r#""\u{_41}""#,
        ] {
            let got = ids(src);
            assert_eq!(
                got.first().map(String::as_str),
                Some("lexical:L0003"),
                "{src}: {got:?}"
            );
        }
    }

    #[test]
    fn raw_strings_keep_their_text() {
        assert_eq!(one_string(r#"r"a\nb""#), "a\\nb");
        assert_eq!(one_string(r#"r"""#), "");
        assert_eq!(one_string("r#\"say \"hi\"\"#"), "say \"hi\"");
        assert_eq!(one_string("r##\"a \"# b\"##"), "a \"# b");
        assert_eq!(one_string("r\"line 1\nline 2\""), "line 1\nline 2");
        assert_eq!(one_string("r\"é😀\""), "é😀");
        // Unterminated, also when the closing quote lacks its hashes.
        assert_eq!(ids("r\"abc"), vec!["lexical:L0002"]);
        assert_eq!(ids("r#\"abc\""), vec!["lexical:L0002"]);
        // `r` not followed by hashes and a quote is an identifier, as before.
        assert_eq!(kinds("r")[0], TokenKind::Ident);
        assert_eq!(kinds("raw")[0], TokenKind::Ident);
        assert_eq!(kinds("r #")[0], TokenKind::Ident);
        // Linear time with many quotes inside a many-hash literal.
        let n = 20_000;
        let src = format!(
            "r{h}\"{body}\"{h}",
            h = "#".repeat(n),
            body = format!("\"{}", "#".repeat(n - 1)).repeat(50)
        );
        let l = lex(&src);
        assert!(l.diagnostics.semantic_ids().is_empty());
        assert_eq!(l.strings[0].len(), 50 * n);
    }

    #[test]
    fn multiline_strings_span_lines_and_take_escapes() {
        assert_eq!(
            one_string("\"\"\"\nline 1\n  line 2\n\"\"\""),
            "line 1\n  line 2\n"
        );
        assert_eq!(one_string("\"\"\"a\"b\"\"c\"\"\""), "a\"b\"\"c");
        assert_eq!(one_string("\"\"\"x\\ty\\u{41}\"\"\""), "x\tyA");
        assert_eq!(one_string("\"\"\"\r\nz\"\"\""), "z");
        assert_eq!(one_string("\"\"\"\"\"\""), "");
        assert_eq!(ids("\"\"\"abc"), vec!["lexical:L0002"]);
        assert_eq!(ids("\"\"\"abc\"\""), vec!["lexical:L0002"]);
        // An ordinary string still may not contain an unescaped newline.
        assert_eq!(ids("\"a\nb\""), vec!["lexical:L0002", "lexical:L0002"]);
    }
}
