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

/// Identity of one source file inside a [`SourceSet`] (A4). Files are numbered in the order they are added.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct FileId(pub u32);

/// Why a file could not be added to a [`SourceSet`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SourceSetError {
    /// The file would not fit in the shared `u32` offset space.
    OffsetSpaceExhausted,
}

/// A set of source files sharing **one global byte-offset space** (A4). Each file occupies `[base, base + len]`, and the
/// next file starts one byte later, so a point span at the end of one file never coincides with the first byte of the
/// next. A [`Span`] is therefore file-aware without carrying a file id: [`SourceSet::locate`] maps its offset back to
/// the file and the file-local offset. A single file added first gets base 0, so its spans are exactly the spans a
/// stand-alone [`SourceFile`] produces.
#[derive(Default)]
pub struct SourceSet {
    /// `(base, file)` in increasing base order.
    files: Vec<(u32, SourceFile)>,
}

impl SourceSet {
    #[must_use]
    pub fn new() -> Self {
        SourceSet { files: Vec::new() }
    }

    /// The base offset the next added file will receive, or `None` if the offset space is exhausted.
    #[must_use]
    pub fn next_base(&self) -> Option<u32> {
        match self.files.last() {
            None => Some(0),
            Some((base, sf)) => {
                let len = u32::try_from(sf.src.len()).ok()?;
                base.checked_add(len)?.checked_add(1)
            }
        }
    }

    /// Adds a file and returns its id and base offset. Fails closed when `base + len` does not fit in `u32` (checked
    /// arithmetic; the caller's source-byte budget normally stops far earlier).
    pub fn add(&mut self, sf: SourceFile) -> Result<(FileId, u32), SourceSetError> {
        let base = self
            .next_base()
            .ok_or(SourceSetError::OffsetSpaceExhausted)?;
        let len = u32::try_from(sf.src.len()).map_err(|_| SourceSetError::OffsetSpaceExhausted)?;
        base.checked_add(len)
            .ok_or(SourceSetError::OffsetSpaceExhausted)?;
        let id = FileId(
            u32::try_from(self.files.len()).map_err(|_| SourceSetError::OffsetSpaceExhausted)?,
        );
        self.files.push((base, sf));
        Ok((id, base))
    }

    /// Number of files.
    #[must_use]
    pub fn len(&self) -> usize {
        self.files.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// The file with id `id`.
    #[must_use]
    pub fn file(&self, id: FileId) -> Option<&SourceFile> {
        self.files.get(id.0 as usize).map(|(_, sf)| sf)
    }

    /// The base offset of file `id`.
    #[must_use]
    pub fn base(&self, id: FileId) -> Option<u32> {
        self.files.get(id.0 as usize).map(|(b, _)| *b)
    }

    /// The file containing global `offset` and the offset local to that file. An offset in the one-byte gap after a
    /// file (or past the last file) maps to the end of the preceding file; `None` only for an empty set.
    #[must_use]
    pub fn locate(&self, offset: u32) -> Option<(FileId, &SourceFile, u32)> {
        let idx = match self.files.binary_search_by(|(b, _)| b.cmp(&offset)) {
            Ok(i) => i,
            Err(0) => return None,
            Err(i) => i - 1,
        };
        let (base, sf) = &self.files[idx];
        let local = (offset - base).min(u32::try_from(sf.src.len()).unwrap_or(u32::MAX));
        Some((FileId(idx as u32), sf, local))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_source_set_gives_each_file_its_own_offset_range() {
        let mut set = SourceSet::new();
        let (a, base_a) = set.add(SourceFile::new("a.pr", "ab\ncd")).unwrap();
        let (b, base_b) = set.add(SourceFile::new("b.pr", "xyz")).unwrap();
        assert_eq!((a, base_a), (FileId(0), 0));
        // One byte of gap after `a` (len 5): the end-of-file point 5 is still `a`, and `b` starts at 6.
        assert_eq!((b, base_b), (FileId(1), 6));
        assert_eq!(set.locate(0).map(|(f, _, l)| (f, l)), Some((FileId(0), 0)));
        assert_eq!(set.locate(5).map(|(f, _, l)| (f, l)), Some((FileId(0), 5)));
        assert_eq!(set.locate(6).map(|(f, _, l)| (f, l)), Some((FileId(1), 0)));
        assert_eq!(set.locate(8).map(|(f, _, l)| (f, l)), Some((FileId(1), 2)));
        // Past the last file: clamped to its end.
        assert_eq!(
            set.locate(1000).map(|(f, _, l)| (f, l)),
            Some((FileId(1), 3))
        );
        assert_eq!(SourceSet::new().locate(0).map(|(f, _, _)| f), None);
        // Equal file-local offsets in two files are distinct global spans.
        assert_ne!(
            Span::new(base_a + 1, base_a + 2),
            Span::new(base_b + 1, base_b + 2)
        );
    }

    #[test]
    fn a_source_set_fails_closed_when_the_offset_space_is_exhausted() {
        let mut set = SourceSet::new();
        // Simulate a nearly full space with a file whose end sits just below `u32::MAX`.
        set.files
            .push((u32::MAX - 3, SourceFile::new("big.pr", "ab")));
        // next base = (MAX - 3) + 2 + 1 = MAX: a 0-byte file still fits, a 1-byte file does not.
        assert_eq!(set.next_base(), Some(u32::MAX));
        assert_eq!(
            set.add(SourceFile::new("one.pr", "x")),
            Err(SourceSetError::OffsetSpaceExhausted)
        );
        assert!(set.add(SourceFile::new("empty.pr", "")).is_ok());
        assert_eq!(set.next_base(), None);
        assert_eq!(
            set.add(SourceFile::new("more.pr", "")),
            Err(SourceSetError::OffsetSpaceExhausted)
        );
    }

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
