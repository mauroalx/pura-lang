//! Spans and source mapping for Pura-Lang (Milestone 0).
//!
//! Contract (MILESTONE_0 §6/§12, T-N): canonical offsets are **byte** offsets into UTF-8
//! source, with an explicit unit. `Span` is half-open `[lo, hi)`. `SourceFile` maps an
//! offset to a (line, column) pair for diagnostics. Line and column are 1-based; the column
//! is counted in **Unicode scalar values** (for presentation), distinct from the byte offset.

/// Half-open byte range `[lo, hi)` in the source file. Unit: **bytes** (UTF-8).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub lo: u32,
    pub hi: u32,
}

impl Span {
    #[must_use]
    pub fn new(lo: u32, hi: u32) -> Self {
        debug_assert!(lo <= hi, "inverted span: lo > hi");
        Span { lo, hi }
    }

    /// Empty (point) span at `pos`.
    #[must_use]
    pub fn point(pos: u32) -> Self {
        Span { lo: pos, hi: pos }
    }

    /// Union covering both spans (from the smallest `lo` to the largest `hi`).
    #[must_use]
    pub fn to(self, other: Span) -> Span {
        Span {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    #[must_use]
    pub fn len(self) -> u32 {
        self.hi - self.lo
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.lo == self.hi
    }
}

impl core::fmt::Debug for Span {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}..{}", self.lo, self.hi)
    }
}

/// Human-readable 1-based position for diagnostics. `col` is in Unicode scalar values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LineCol {
    pub line: u32,
    pub col: u32,
}

/// A source file plus a line-start index, used to map an offset to a (line, column).
pub struct SourceFile {
    pub name: String,
    pub src: String,
    /// Byte offset of the start of each line. `line_starts[0] == 0`.
    line_starts: Vec<u32>,
}

impl SourceFile {
    #[must_use]
    pub fn new(name: impl Into<String>, src: impl Into<String>) -> Self {
        let src = src.into();
        let mut line_starts = vec![0u32];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                // the next line starts right after the '\n'
                line_starts.push((i + 1) as u32);
            }
        }
        SourceFile {
            name: name.into(),
            src,
            line_starts,
        }
    }

    /// 1-based line number containing `offset` (returned as a 0-based index here).
    #[must_use]
    pub fn line_index(&self, offset: u32) -> usize {
        match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i - 1,
        }
    }

    /// Map a byte offset to a 1-based (line, column) (column in Unicode scalar values).
    ///
    /// **Total and panic-free for any `offset`.** An out-of-range offset is clamped to the source
    /// length, and an offset that falls **inside** a multi-byte UTF-8 character (e.g. a tampered or
    /// malformed span) is floored to the nearest character boundary before measuring — so resolving
    /// a bogus span can never panic. For a valid offset (already on a boundary) the result is
    /// unchanged.
    #[must_use]
    pub fn line_col(&self, offset: u32) -> LineCol {
        let mut offset = (offset as usize).min(self.src.len());
        while offset > 0 && !self.src.is_char_boundary(offset) {
            offset -= 1;
        }
        let line_idx = self.line_index(offset as u32);
        let line_start = self.line_starts[line_idx] as usize;
        // column = number of Unicode scalars between the line start and the (boundary) offset
        let col = self.src[line_start..offset].chars().count() as u32 + 1;
        LineCol {
            line: line_idx as u32 + 1,
            col,
        }
    }

    /// True if `a` and `b` are on different lines (used by the statement-termination rule:
    /// `;` OR newline — T-A/§6).
    #[must_use]
    pub fn different_lines(&self, a: u32, b: u32) -> bool {
        self.line_index(a) != self.line_index(b)
    }

    /// Text of the line (without the trailing `\n`) containing `offset`, for diagnostic
    /// rendering.
    #[must_use]
    pub fn line_text(&self, offset: u32) -> &str {
        let (start, end) = self.line_bounds(offset);
        &self.src[start..end]
    }

    /// The byte range `(start, end)` of the line containing `offset`, without its trailing `\n`/`\r` bytes — the same
    /// line as [`SourceFile::line_text`]. The line is found through the line table in O(log lines); stripping the
    /// trailing terminator bytes then costs the length of that run (which a source can make as long as the line), and
    /// no other byte of the line is examined. A caller that needs the same line repeatedly should keep the result.
    #[must_use]
    pub fn line_bounds(&self, offset: u32) -> (usize, usize) {
        let idx = self.line_index(offset);
        let start = self.line_starts[idx] as usize;
        let mut end = self
            .line_starts
            .get(idx + 1)
            .map_or(self.src.len(), |&s| s as usize);
        // Drop the trailing `\n`/`\r` bytes, exactly as `line_text` always did (only those bytes are examined).
        let bytes = self.src.as_bytes();
        while end > start && matches!(bytes[end - 1], b'\n' | b'\r') {
            end -= 1;
        }
        (start, end)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn span_union_and_len() {
        let a = Span::new(2, 5);
        let b = Span::new(4, 9);
        assert_eq!(a.to(b), Span::new(2, 9));
        assert_eq!(a.len(), 3);
        assert!(!a.is_empty());
        assert!(Span::point(7).is_empty());
    }

    #[test]
    fn line_col_ascii() {
        let sf = SourceFile::new("t", "ab\ncde\n");
        assert_eq!(sf.line_col(0), LineCol { line: 1, col: 1 });
        assert_eq!(sf.line_col(1), LineCol { line: 1, col: 2 });
        assert_eq!(sf.line_col(3), LineCol { line: 2, col: 1 });
        assert_eq!(sf.line_col(5), LineCol { line: 2, col: 3 });
    }

    #[test]
    fn line_col_unicode_column_in_scalars() {
        // "áé\n": á and é are 2 bytes each in UTF-8; the column counts scalars.
        let sf = SourceFile::new("t", "áé\n");
        // offset 4 = after "áé" (4 bytes), still line 1, column 3 (2 scalars + 1)
        assert_eq!(sf.line_col(4), LineCol { line: 1, col: 3 });
    }

    #[test]
    fn different_lines() {
        let sf = SourceFile::new("t", "a\nb");
        assert!(sf.different_lines(0, 2));
        assert!(!sf.different_lines(0, 0));
    }

    #[test]
    fn line_col_is_panic_free_for_tampered_offsets() {
        // A multi-byte source: "á" is 2 bytes, "日本" are 3 bytes each.
        let sf = SourceFile::new("t", "á日本");
        // Offset 1 is *inside* "á" (not a char boundary); must not panic — floored to boundary 0.
        assert_eq!(sf.line_col(1), LineCol { line: 1, col: 1 });
        // Offset inside "日" (byte 3 is a boundary, byte 4 is mid-char).
        let _ = sf.line_col(4); // must not panic
                                // Way past the end is clamped.
        let _ = sf.line_col(9_999);
        // Every byte offset across the string resolves without panicking.
        for off in 0..=(sf_src_len(&sf) + 5) {
            let _ = sf.line_col(off);
        }
    }

    fn sf_src_len(sf: &SourceFile) -> u32 {
        sf.src.len() as u32
    }
}
