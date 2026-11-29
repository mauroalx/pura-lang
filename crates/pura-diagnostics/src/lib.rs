//! Structured diagnostics for Pura-Lang (Milestone 0).
//!
//! Contract (MILESTONE_0 §10, T-H/T-Q): every error has a **category + stable code +
//! message + location (span)**. The conformance suite compares **category:code**, not the
//! full message text (which may evolve). No secrets/sensitive data (§14).

use pura_span::{SourceFile, Span};

/// Stable semantic category of a diagnostic (MILESTONE_0 §10 — error planes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Category {
    /// Lexical error (tokenization).
    Lexical,
    /// Syntax error (parser).
    Syntax,
    /// Semantic error (name resolution, type checking — M0.2).
    Semantic,
}

impl Category {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Category::Lexical => "lexical",
            Category::Syntax => "syntax",
            Category::Semantic => "semantic",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

/// A structured diagnostic. `code` is stable (e.g. "E0001"); `message` is presentation only.
#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub category: Category,
    pub code: &'static str,
    pub message: String,
    pub span: Span,
}

impl Diagnostic {
    #[must_use]
    pub fn error(
        category: Category,
        code: &'static str,
        message: impl Into<String>,
        span: Span,
    ) -> Self {
        Diagnostic {
            severity: Severity::Error,
            category,
            code,
            message: message.into(),
            span,
        }
    }

    /// A non-blocking warning. Its `category:code` identity is stable exactly like an error's;
    /// severity is a separate axis, so a code is not tied to a single severity. A warning does
    /// not make [`Diagnostics::has_errors`] true and does not gate later phases.
    #[must_use]
    pub fn warning(
        category: Category,
        code: &'static str,
        message: impl Into<String>,
        span: Span,
    ) -> Self {
        Diagnostic {
            severity: Severity::Warning,
            category,
            code,
            message: message.into(),
            span,
        }
    }

    /// Stable semantic identity used by the conformance suite: `category:code`.
    #[must_use]
    pub fn semantic_id(&self) -> String {
        format!("{}:{}", self.category.as_str(), self.code)
    }

    /// Human-readable rendering with `file:line:column` + the source line + a caret.
    #[must_use]
    pub fn render(&self, sf: &SourceFile) -> String {
        let lc = sf.line_col(self.span.lo);
        let line_text = sf.line_text(self.span.lo);
        let caret_pad = (lc.col.saturating_sub(1)) as usize;
        let caret_len = (self.span.len().max(1) as usize).min(line_text.len().max(1));
        let caret = format!("{}{}", " ".repeat(caret_pad), "^".repeat(caret_len.max(1)));
        format!(
            "{sev}[{code}] ({cat}): {msg}\n  --> {name}:{line}:{col}\n   | {line_text}\n   | {caret}",
            sev = self.severity.as_str(),
            code = self.code,
            cat = self.category.as_str(),
            msg = self.message,
            name = sf.name,
            line = lc.line,
            col = lc.col,
            line_text = line_text,
            caret = caret,
        )
    }
}

/// A collection of diagnostics produced by a phase.
#[derive(Clone, Debug, Default)]
pub struct Diagnostics {
    items: Vec<Diagnostic>,
}

impl Diagnostics {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, d: Diagnostic) {
        self.items.push(d);
    }

    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Error)
    }

    #[must_use]
    pub fn has_warnings(&self) -> bool {
        self.items.iter().any(|d| d.severity == Severity::Warning)
    }

    #[must_use]
    pub fn items(&self) -> &[Diagnostic] {
        &self.items
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// List of `category:code` in emission order (for conformance).
    #[must_use]
    pub fn semantic_ids(&self) -> Vec<String> {
        self.items.iter().map(Diagnostic::semantic_id).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn semantic_id_and_errors() {
        let mut ds = Diagnostics::new();
        assert!(ds.is_empty());
        ds.push(Diagnostic::error(
            Category::Syntax,
            "E0100",
            "x",
            Span::new(0, 1),
        ));
        assert!(ds.has_errors());
        assert_eq!(ds.semantic_ids(), vec!["syntax:E0100".to_string()]);
    }

    #[test]
    fn render_points_to_location() {
        let sf = SourceFile::new("t.pr", "let = 1\n");
        let d = Diagnostic::error(
            Category::Syntax,
            "E0101",
            "identifier expected",
            Span::new(4, 5),
        );
        let out = d.render(&sf);
        assert!(out.contains("t.pr:1:5"));
        assert!(out.contains("syntax"));
    }

    #[test]
    fn warning_does_not_trigger_has_errors() {
        let mut ds = Diagnostics::new();
        ds.push(Diagnostic::warning(
            Category::Semantic,
            "E0019",
            "unreachable code",
            Span::new(0, 1),
        ));
        assert!(!ds.has_errors(), "a warning must not set has_errors");
        assert!(ds.has_warnings());
        assert_eq!(ds.semantic_ids(), vec!["semantic:E0019".to_string()]);
    }
}
