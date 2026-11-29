//! Source mapping (M0.3 step 8): the association between bytecode instructions and source
//! positions, for **diagnostics** — precise error locations, AST↔lowering↔bytecode traceability,
//! and a foundation for future runtime diagnostics and stack traces.
//!
//! **Boundary (deliberate).** A source map is **optional diagnostic metadata that lives in memory**
//! and is produced by lowering alongside the [`BytecodeModule`](pura_bytecode::BytecodeModule). It is
//! **not** part of the bytecode model and is **not** serialized into the v1 binary format (the
//! encoder/decoder are unchanged). Its absence therefore **cannot change program semantics**, and it
//! is **never** an authority for executing the bytecode — the verifier and the future VM decide
//! admissibility and execution from the bytecode alone (MILESTONE_0 §7; this step's contract).
//!
//! **Source identity.** The map carries the **logical source name** the front end assigned (what was
//! passed to the parser, e.g. `"calculator.pr"`), never a machine-absolute path — identity is the
//! caller's logical name, resolved against a [`SourceFile`] for line/column.
//!
//! **Units.** Spans are half-open **byte** ranges `[lo, hi)` into UTF-8 source (the `pura-span`
//! contract). Byte offset, Unicode scalar, grapheme cluster, and visual column are distinct: this
//! map stores **byte** spans; conversion to 1-based (line, column in Unicode scalars) is done on
//! demand via [`SourceFile`], never pre-computed or conflated.

use std::fmt;

use pura_bytecode::{BytecodeModule, FuncIdx};
use pura_span::{LineCol, SourceFile, Span};

/// The per-instruction spans of one function: `spans[i]` is the source span attributed to
/// instruction `i` of that function's `code`. Same length and order as the function's code.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FunctionSpans {
    spans: Vec<Span>,
}

impl FunctionSpans {
    #[must_use]
    pub fn new(spans: Vec<Span>) -> Self {
        FunctionSpans { spans }
    }

    /// The span of instruction `offset`, if present.
    #[must_use]
    pub fn span(&self, offset: usize) -> Option<Span> {
        self.spans.get(offset).copied()
    }

    #[must_use]
    pub fn spans(&self) -> &[Span] {
        &self.spans
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }
}

/// A whole module's source map: the logical source name plus one [`FunctionSpans`] per function,
/// indexed by [`FuncIdx`] exactly as the module's function table.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceMap {
    source: String,
    functions: Vec<FunctionSpans>,
}

/// A controlled source-map validation failure. These report an **inconsistent map**, never a reason
/// to change execution: a malformed or absent map leaves the bytecode's meaning untouched.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SourceMapError {
    /// The map has a different number of functions than the module.
    FunctionCountMismatch { map: usize, module: usize },
    /// A function's span count differs from its instruction count.
    LengthMismatch {
        func: u32,
        spans: usize,
        code: usize,
    },
    /// A span lies outside the source (`hi` beyond the source length, or inverted).
    SpanOutOfBounds { func: u32, offset: u32 },
}

impl fmt::Display for SourceMapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SourceMapError::FunctionCountMismatch { map, module } => write!(
                f,
                "source map has {map} functions but the module has {module}"
            ),
            SourceMapError::LengthMismatch { func, spans, code } => {
                write!(f, "function {func}: {spans} spans for {code} instructions")
            }
            SourceMapError::SpanOutOfBounds { func, offset } => {
                write!(
                    f,
                    "function {func} instr {offset}: span out of source bounds"
                )
            }
        }
    }
}

impl std::error::Error for SourceMapError {}

impl SourceMap {
    #[must_use]
    pub fn new(source: impl Into<String>) -> Self {
        SourceMap {
            source: source.into(),
            functions: Vec::new(),
        }
    }

    pub fn push_function(&mut self, spans: FunctionSpans) {
        self.functions.push(spans);
    }

    /// The logical source name (never a machine-absolute path).
    #[must_use]
    pub fn source_name(&self) -> &str {
        &self.source
    }

    #[must_use]
    pub fn function_spans(&self, func: FuncIdx) -> Option<&FunctionSpans> {
        self.functions.get(func.0 as usize)
    }

    /// The span of a single instruction, by function and instruction offset.
    #[must_use]
    pub fn span(&self, func: FuncIdx, offset: usize) -> Option<Span> {
        self.function_spans(func)?.span(offset)
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.functions.len()
    }

    /// Resolves an instruction's span to 1-based start/end (line, column) against `sf`. Returns
    /// `None` if there is no mapping. Column is in Unicode scalars (presentation), distinct from the
    /// byte offset the map stores.
    #[must_use]
    pub fn line_col(
        &self,
        sf: &SourceFile,
        func: FuncIdx,
        offset: usize,
    ) -> Option<(LineCol, LineCol)> {
        let s = self.span(func, offset)?;
        Some((sf.line_col(s.lo), sf.line_col(s.hi)))
    }

    /// Validates the map against its module and source length: one `FunctionSpans` per function,
    /// each with exactly one span per instruction, every span well-formed (`lo <= hi`) and within
    /// `[0, source_len]`. Returns the first inconsistency. An absent map is simply not validated —
    /// it is optional and never affects execution.
    ///
    /// # Errors
    /// Returns a [`SourceMapError`] on the first mismatch or out-of-bounds span.
    pub fn validate(&self, module: &BytecodeModule, source_len: u32) -> Result<(), SourceMapError> {
        if self.functions.len() != module.functions.len() {
            return Err(SourceMapError::FunctionCountMismatch {
                map: self.functions.len(),
                module: module.functions.len(),
            });
        }
        for (fi, (fspans, chunk)) in self
            .functions
            .iter()
            .zip(module.functions.iter())
            .enumerate()
        {
            let func = fi as u32;
            if fspans.len() != chunk.code.len() {
                return Err(SourceMapError::LengthMismatch {
                    func,
                    spans: fspans.len(),
                    code: chunk.code.len(),
                });
            }
            for (offset, s) in fspans.spans().iter().enumerate() {
                if s.lo > s.hi || s.hi > source_len {
                    return Err(SourceMapError::SpanOutOfBounds {
                        func,
                        offset: offset as u32,
                    });
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pura_bytecode::{BytecodeModule, FunctionChunk, Instr};

    fn module_with_code(codes: &[usize]) -> BytecodeModule {
        let mut m = BytecodeModule::new();
        for (i, &n) in codes.iter().enumerate() {
            let mut f = FunctionChunk::new(format!("f{i}"), 0);
            f.num_registers = 1;
            f.code = (0..n).map(|_| Instr::Return { src: None }).collect();
            m.functions.push(f);
        }
        m
    }

    #[test]
    fn span_lookup_by_function_and_offset() {
        let mut sm = SourceMap::new("x.pr");
        sm.push_function(FunctionSpans::new(vec![Span::new(0, 3), Span::new(4, 7)]));
        assert_eq!(sm.span(FuncIdx(0), 0), Some(Span::new(0, 3)));
        assert_eq!(sm.span(FuncIdx(0), 1), Some(Span::new(4, 7)));
        assert_eq!(sm.span(FuncIdx(0), 2), None);
        assert_eq!(sm.span(FuncIdx(1), 0), None);
        assert_eq!(sm.source_name(), "x.pr");
    }

    #[test]
    fn validate_accepts_consistent_map() {
        let m = module_with_code(&[2, 1]);
        let mut sm = SourceMap::new("x.pr");
        sm.push_function(FunctionSpans::new(vec![Span::new(0, 1), Span::new(1, 2)]));
        sm.push_function(FunctionSpans::new(vec![Span::new(2, 3)]));
        assert_eq!(sm.validate(&m, 10), Ok(()));
    }

    #[test]
    fn validate_rejects_function_count_mismatch() {
        let m = module_with_code(&[1, 1]);
        let mut sm = SourceMap::new("x.pr");
        sm.push_function(FunctionSpans::new(vec![Span::new(0, 1)]));
        assert_eq!(
            sm.validate(&m, 10).unwrap_err(),
            SourceMapError::FunctionCountMismatch { map: 1, module: 2 }
        );
    }

    #[test]
    fn validate_rejects_length_mismatch() {
        let m = module_with_code(&[2]);
        let mut sm = SourceMap::new("x.pr");
        sm.push_function(FunctionSpans::new(vec![Span::new(0, 1)])); // 1 span, 2 instrs
        assert_eq!(
            sm.validate(&m, 10).unwrap_err(),
            SourceMapError::LengthMismatch {
                func: 0,
                spans: 1,
                code: 2
            }
        );
    }

    #[test]
    fn validate_rejects_out_of_bounds_span() {
        let m = module_with_code(&[1]);
        let mut sm = SourceMap::new("x.pr");
        sm.push_function(FunctionSpans::new(vec![Span::new(5, 99)])); // hi beyond source length 10
        assert_eq!(
            sm.validate(&m, 10).unwrap_err(),
            SourceMapError::SpanOutOfBounds { func: 0, offset: 0 }
        );
    }

    #[test]
    fn line_col_resolves_against_source_file() {
        // Source with a newline; byte offsets map to 1-based (line, col) in Unicode scalars.
        let sf = SourceFile::new("x.pr", "ab\ncde");
        let mut sm = SourceMap::new("x.pr");
        // instr 0 → "cde" on line 2 (bytes 3..6)
        sm.push_function(FunctionSpans::new(vec![Span::new(3, 6)]));
        let (lo, hi) = sm.line_col(&sf, FuncIdx(0), 0).unwrap();
        assert_eq!((lo.line, lo.col), (2, 1));
        assert_eq!((hi.line, hi.col), (2, 4));
    }

    #[test]
    fn error_displays() {
        let e = SourceMapError::SpanOutOfBounds { func: 1, offset: 2 };
        assert!(e.to_string().contains("out of source bounds"));
    }

    #[test]
    fn line_col_does_not_panic_on_tampered_multibyte_span() {
        // A span whose endpoints fall *inside* multi-byte characters (a corrupted/tampered map)
        // must resolve without panicking — diagnostics degrade, they never crash.
        let sf = SourceFile::new("x.pr", "áé日本"); // 2+2+3+3 = 10 bytes
        let mut sm = SourceMap::new("x.pr");
        sm.push_function(FunctionSpans::new(vec![
            Span::new(1, 4),    // lo inside "á", hi inside "é"
            Span::new(5, 9999), // hi far past the end
        ]));
        // Both resolutions must succeed (floored to boundaries / clamped), not panic.
        let _ = sm.line_col(&sf, FuncIdx(0), 0).unwrap();
        let _ = sm.line_col(&sf, FuncIdx(0), 1).unwrap();
    }
}
