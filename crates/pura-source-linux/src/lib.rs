//! Linux source provider for Pura-Lang module resolution.
//!
//! The resolver in `pura-modules` reads sources only through its `PackageSource` and `EntrySource` contracts. This
//! crate implements those contracts on Linux with descriptor-relative path resolution, so that a source path can never
//! leave its authorized package root, even if the tree is changed concurrently by another process.
//!
//! # Guarantees
//!
//! - **Stable root authority.** A package root is opened once, as a directory descriptor, when
//!   [`LinuxSources::root`] is called. The pathname given there is trusted at that moment (it is the user's own
//!   choice). Every later lookup is relative to the descriptor, so renaming or replacing the root pathname afterwards
//!   has no effect.
//! - **Confined resolution.** Each source path is resolved by the kernel with `openat2` and the flags
//!   `RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS | RESOLVE_NO_XDEV`. The whole path is resolved
//!   atomically: no component may be a symbolic link, a magic link, a `..` escape, or a mount crossing (bind mounts
//!   included). A concurrent substitution of any component by a symbolic link is rejected by the kernel; there is no
//!   check-then-use gap in user space.
//! - **Inspection before any I/O open.** The first descriptor is opened with `O_PATH | O_NOFOLLOW`, which does not
//!   open the file itself: no FIFO open (which could block), no device open. Its type is checked with `fstat`; anything
//!   but a regular file is rejected. A trailing symbolic link yields an `O_PATH` descriptor *to the link* under this
//!   flag combination, and is rejected by the same type check.
//! - **Identity-preserving read access.** The validated descriptor is reopened for reading through the process's own
//!   descriptor directory in procfs (`/proc/self/fd/<n>`), which reaches the already validated file object instead of
//!   resolving the source path again. The procfs directory is anchored once, at [`LinuxSources::acquire`], and
//!   verified: `/proc` must be a procfs root, `self/fd` is reached beneath it without magic links or mount crossings,
//!   and a probe through it must reach one of this process's own descriptors. The validated descriptor stays open
//!   until the reopened one has been checked, so its number cannot be reused meanwhile. The reopened descriptor must
//!   again be a regular file with the same device and inode.
//! - **Bounded reads.** At most `max_bytes + 1` bytes are read. More than `max_bytes` is reported as too large. Growth
//!   of the file during the read cannot exceed the bound.
//! - **Bounded retries.** Transient failures (`EAGAIN`, `EINTR`) are retried, but one source acquisition gets at most
//!   [`RETRIES_PER_ACQUISITION`] retries in total, across all of its steps, and one [`LinuxSources`] at most
//!   [`AGGREGATE_RETRIES`] retries over its lifetime. Exhausted retries fail closed.
//! - **Fail closed.** Without `openat2` (Linux before 5.6, or a blocking seccomp policy) or without a usable procfs,
//!   [`LinuxSources::acquire`] fails with [`AcquireError::FacilityUnavailable`]. There is no fallback to unconfined
//!   path access.
//!
//! # Non-guarantees
//!
//! This is path-resolution confinement, not a sandbox. It does not make file contents immutable, and different
//! modules are read at different moments, so a compilation is not an atomic snapshot of the project. Hard links are
//! permitted: a hard-linked file inside the root is an ordinary regular file there, and nothing is claimed about which
//! other paths may reach the same data. A privileged attacker (one who can change mounts, procfs or the kernel) is out
//! of scope.
//!
//! # Platforms
//!
//! The provider is implemented for Linux on x86-64 and 64-bit ARM. On every other target this crate still compiles,
//! and [`LinuxSources::acquire`] reports [`AcquireError::FacilityUnavailable`].
#![forbid(unsafe_code)]

use std::path::Path;

pub use pura_modules::SourceError;

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod imp;
#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
#[path = "unsupported.rs"]
mod imp;

/// Transient-failure retries allowed for one source acquisition, shared by all of its steps (resolve, inspect, reopen,
/// verify, read). Two retries mean at most three attempts of a single step, and at most `steps + 2` system calls that
/// can fail transiently for the whole acquisition.
pub const RETRIES_PER_ACQUISITION: u32 = 2;

/// Transient-failure retries allowed over the lifetime of one [`LinuxSources`], across all acquisitions.
pub const AGGREGATE_RETRIES: u32 = 64;

/// Why the provider, a root or an entry could not be acquired.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AcquireError {
    /// A kernel or platform facility the provider needs is missing or not permitted. The provider fails closed.
    FacilityUnavailable(&'static str),
    /// The package root could not be opened as a directory.
    Root(String),
    /// The entry path cannot be expressed as plain components beneath its root.
    EntryPath(&'static str),
}

/// The provider: owns the verified procfs anchor and the retry accounting. Acquire it once per compilation.
pub struct LinuxSources {
    inner: imp::Sources,
}

/// An authorized package root, held as a directory descriptor.
#[derive(Clone)]
pub struct RootDir {
    inner: imp::Root,
}

/// The modules of one package, read beneath its root.
pub struct LinuxPackage {
    inner: imp::Package,
}

/// The entry file, read beneath its root.
pub struct LinuxEntry {
    inner: imp::Entry,
}

impl RootDir {
    /// The (device, inode) of the directory this root capability holds, read from the descriptor itself. A driver can
    /// compare it with paths the user spelled, so that path derivation is bound to the capability actually acquired.
    ///
    /// # Errors
    ///
    /// [`AcquireError::Root`] if the descriptor cannot be inspected.
    pub fn identity(&self) -> Result<(u64, u64), AcquireError> {
        self.inner.identity()
    }
}

impl LinuxSources {
    /// Checks the required kernel facilities and anchors procfs.
    ///
    /// # Errors
    ///
    /// [`AcquireError::FacilityUnavailable`] if `openat2` with the required resolution flags or a verified procfs is
    /// not available.
    pub fn acquire() -> Result<Self, AcquireError> {
        imp::Sources::acquire().map(|inner| LinuxSources { inner })
    }

    /// Opens `path` as a package root. Authority over the root is established here, once; nothing later depends on the
    /// pathname.
    ///
    /// # Errors
    ///
    /// [`AcquireError::Root`] if `path` cannot be opened as a directory.
    pub fn root(&self, path: &Path) -> Result<RootDir, AcquireError> {
        self.inner.root(path).map(|inner| RootDir { inner })
    }

    /// A package source reading beneath `root`.
    #[must_use]
    pub fn package(&self, root: &RootDir) -> LinuxPackage {
        LinuxPackage {
            inner: self.inner.package(&root.inner),
        }
    }

    /// The entry file at `relative` beneath `root`. Every component must be a plain name (no `.`, `..` or root). The
    /// entry file name itself is unrestricted.
    ///
    /// # Errors
    ///
    /// [`AcquireError::EntryPath`] if `relative` is empty or not made of plain components.
    pub fn entry(&self, root: &RootDir, relative: &Path) -> Result<LinuxEntry, AcquireError> {
        self.inner
            .entry(&root.inner, relative)
            .map(|inner| LinuxEntry { inner })
    }

    /// Transient-failure retries used so far, across all acquisitions.
    #[must_use]
    pub fn retries_used(&self) -> u32 {
        self.inner.retries_used()
    }
}

/// The operating system's wording for a missing file, so a driver reports it as before.
#[must_use]
pub fn not_found_text() -> String {
    imp::not_found_text()
}

impl pura_modules::PackageSource for LinuxPackage {
    fn read(&self, path: &[String], max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        self.inner.read(path, max_bytes)
    }
}

impl pura_modules::EntrySource for LinuxEntry {
    fn read(&self, max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        self.inner.read(max_bytes)
    }
}
