//! The source-access contract and an in-memory implementation.
//!
//! The resolver never touches a filesystem: it asks a [`PackageSource`] for the bytes of one logical module, or an
//! [`EntrySource`] for the entry file, with an explicit byte bound. Platform providers (for example a Linux provider
//! built on directory descriptors) implement these traits outside this crate.

use std::cell::Cell;
use std::collections::BTreeMap;

/// Why a source could not be read. The resolver maps each case to a fixed diagnostic.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SourceError {
    /// No file exists for the logical path.
    NotFound,
    /// The file exists but must not be read; `reason` is a short fixed word such as `symlink`, `fifo`, `directory`,
    /// `device`, `socket`, `mount`, `permission` or `unstable`.
    Rejected { reason: &'static str },
    /// The file holds more than the requested bound.
    TooLarge,
    /// A kernel or platform facility the provider requires is missing; the provider fails closed.
    FacilityUnavailable,
    /// Any other read failure, with a short description.
    Io(String),
}

/// Read access to the modules of one package.
pub trait PackageSource {
    /// Reads the module at `path` (validated segments, at least one). Must return [`SourceError::TooLarge`] rather than
    /// more than `max_bytes` bytes, and must never read more than `max_bytes + 1` bytes from the file.
    fn read(&self, path: &[String], max_bytes: u64) -> Result<Vec<u8>, SourceError>;
}

impl<T: PackageSource + ?Sized> PackageSource for std::rc::Rc<T> {
    fn read(&self, path: &[String], max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        (**self).read(path, max_bytes)
    }
}

/// Read access to the entry file.
pub trait EntrySource {
    /// Reads the entry file under the same bound contract as [`PackageSource::read`].
    fn read(&self, max_bytes: u64) -> Result<Vec<u8>, SourceError>;
}

/// An in-memory package for tests and tools: logical paths mapped to bytes or to an error. It counts reads, so tests
/// can prove that a decision was taken before any source access.
#[derive(Default)]
pub struct MemoryPackage {
    files: BTreeMap<Vec<String>, Result<Vec<u8>, SourceError>>,
    reads: Cell<u64>,
    /// The byte bound of the most recent read request.
    last_bound: Cell<Option<u64>>,
}

impl MemoryPackage {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a module at a dot-separated logical path (`"geo.shapes"`).
    #[must_use]
    pub fn with(mut self, dotted: &str, src: &str) -> Self {
        self.files
            .insert(split(dotted), Ok(src.as_bytes().to_vec()));
        self
    }

    /// Adds a module with raw bytes (for encoding tests).
    #[must_use]
    pub fn with_bytes(mut self, dotted: &str, bytes: Vec<u8>) -> Self {
        self.files.insert(split(dotted), Ok(bytes));
        self
    }

    /// Makes a logical path fail with `err`.
    #[must_use]
    pub fn with_error(mut self, dotted: &str, err: SourceError) -> Self {
        self.files.insert(split(dotted), Err(err));
        self
    }

    /// How many reads were attempted.
    #[must_use]
    pub fn reads(&self) -> u64 {
        self.reads.get()
    }

    /// The `max_bytes` bound passed to the most recent read, so tests can check the bound a provider was given.
    #[must_use]
    pub fn last_bound(&self) -> Option<u64> {
        self.last_bound.get()
    }
}

fn split(dotted: &str) -> Vec<String> {
    dotted.split('.').map(str::to_string).collect()
}

fn bounded(bytes: &[u8], max_bytes: u64) -> Result<Vec<u8>, SourceError> {
    if u64::try_from(bytes.len()).map_or(true, |n| n > max_bytes) {
        Err(SourceError::TooLarge)
    } else {
        Ok(bytes.to_vec())
    }
}

impl PackageSource for MemoryPackage {
    fn read(&self, path: &[String], max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        self.reads.set(self.reads.get().saturating_add(1));
        self.last_bound.set(Some(max_bytes));
        match self.files.get(path) {
            None => Err(SourceError::NotFound),
            Some(Err(e)) => Err(e.clone()),
            Some(Ok(bytes)) => bounded(bytes, max_bytes),
        }
    }
}

/// An in-memory entry file.
pub struct MemoryEntry {
    bytes: Result<Vec<u8>, SourceError>,
}

impl MemoryEntry {
    #[must_use]
    pub fn new(src: &str) -> Self {
        MemoryEntry {
            bytes: Ok(src.as_bytes().to_vec()),
        }
    }

    #[must_use]
    pub fn bytes(bytes: Vec<u8>) -> Self {
        MemoryEntry { bytes: Ok(bytes) }
    }

    #[must_use]
    pub fn error(err: SourceError) -> Self {
        MemoryEntry { bytes: Err(err) }
    }
}

impl EntrySource for MemoryEntry {
    fn read(&self, max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        match &self.bytes {
            Err(e) => Err(e.clone()),
            Ok(b) => bounded(b, max_bytes),
        }
    }
}
