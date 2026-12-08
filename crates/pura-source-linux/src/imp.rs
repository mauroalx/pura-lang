//! The Linux implementation (x86-64 and 64-bit ARM, raw-syscall backend). Nothing from the external library appears in
//! this crate's public interface.

use std::cell::Cell;
use std::ffi::OsString;
use std::io::{ErrorKind, Read};
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::ffi::OsStringExt;
use std::path::{Component, Path};
use std::rc::Rc;

use rustix::fs::{FileType, Mode, OFlags, ResolveFlags, Stat};
use rustix::io::Errno;

use crate::{AcquireError, SourceError, AGGREGATE_RETRIES, RETRIES_PER_ACQUISITION};

/// The resolution constraints applied to every source path beneath a root.
pub(crate) const CONFINED: ResolveFlags = ResolveFlags::BENEATH
    .union(ResolveFlags::NO_SYMLINKS)
    .union(ResolveFlags::NO_MAGICLINKS)
    .union(ResolveFlags::NO_XDEV);

/// The inode number of a procfs root directory (`PROC_ROOT_INO` in the kernel).
const PROC_ROOT_INO: u64 = 1;

pub(crate) struct Sources {
    /// `/proc/self/fd`, verified at acquisition.
    fd_dir: Rc<OwnedFd>,
    retries: Rc<Cell<u32>>,
}

#[derive(Clone)]
pub(crate) struct Root {
    fd: Rc<OwnedFd>,
}

pub(crate) struct Package {
    root: Root,
    fd_dir: Rc<OwnedFd>,
    retries: Rc<Cell<u32>>,
}

pub(crate) struct Entry {
    root: Root,
    relative: OsString,
    fd_dir: Rc<OwnedFd>,
    retries: Rc<Cell<u32>>,
}

impl Sources {
    /// Acquires the provider. Every failure names the operation that failed (with the operating system's wording of
    /// its errno) or the check that rejected what was inspected; every failure is fail-closed.
    pub(crate) fn acquire() -> Result<Self, AcquireError> {
        let fail = AcquireError::FacilityUnavailable;
        let proc = rustix::fs::open(
            "/proc",
            OFlags::PATH | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .map_err(|e| fail(format!("/proc cannot be opened ({})", os_text(e))))?;
        check_procfs_root(&proc).map_err(fail)?;
        // `openat2` itself, with every flag the provider relies on. Without it (before Linux 5.6, or blocked by a
        // seccomp policy) the provider must not run at all.
        let fd_dir = rustix::fs::openat2(
            &proc,
            "self/fd",
            OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_MAGICLINKS | ResolveFlags::NO_XDEV,
        )
        .map_err(|e| fail(fd_dir_open_failure(e)))?;
        rustix::fs::openat2(
            &proc,
            ".",
            OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
            CONFINED,
        )
        .map_err(|e| fail(capability_probe_failure(e)))?;
        check_on_procfs(&fd_dir).map_err(fail)?;
        // The directory must be this process's own descriptor table: a descriptor that only this process holds,
        // reached through it, must be the very object we hold.
        reaches_own_descriptor(&fd_dir).map_err(fail)?;
        Ok(Sources {
            fd_dir: Rc::new(fd_dir),
            retries: Rc::new(Cell::new(0)),
        })
    }

    pub(crate) fn root(&self, path: &Path) -> Result<Root, AcquireError> {
        let fd = rustix::fs::open(
            path,
            OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
        )
        // The operating system's wording (for example "No such file or directory (os error 2)").
        .map_err(|e| {
            AcquireError::Root(std::io::Error::from_raw_os_error(e.raw_os_error()).to_string())
        })?;
        Ok(Root { fd: Rc::new(fd) })
    }

    pub(crate) fn package(&self, root: &Root) -> Package {
        Package {
            root: root.clone(),
            fd_dir: Rc::clone(&self.fd_dir),
            retries: Rc::clone(&self.retries),
        }
    }

    pub(crate) fn entry(&self, root: &Root, relative: &Path) -> Result<Entry, AcquireError> {
        let mut parts = Vec::new();
        for c in relative.components() {
            match c {
                Component::Normal(s) => parts.push(s.to_os_string().into_vec()),
                _ => {
                    return Err(AcquireError::EntryPath(
                        "the entry path must be plain names beneath its root",
                    ))
                }
            }
        }
        if parts.is_empty() {
            return Err(AcquireError::EntryPath("the entry path is empty"));
        }
        Ok(Entry {
            root: root.clone(),
            relative: OsString::from_vec(parts.join(&b'/')),
            fd_dir: Rc::clone(&self.fd_dir),
            retries: Rc::clone(&self.retries),
        })
    }

    pub(crate) fn retries_used(&self) -> u32 {
        self.retries.get()
    }
}

impl Root {
    pub(crate) fn identity(&self) -> Result<(u64, u64), AcquireError> {
        let st = rustix::fs::fstat(&*self.fd).map_err(|e| {
            AcquireError::Root(std::io::Error::from_raw_os_error(e.raw_os_error()).to_string())
        })?;
        Ok((st.st_dev, st.st_ino))
    }
}

impl Package {
    pub(crate) fn read(&self, path: &[String], max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        // The resolver passes validated segments; refuse anything else rather than trust the caller.
        if path.is_empty() || !path.iter().all(|s| pura_modules::ids::is_valid_segment(s)) {
            return Err(SourceError::Rejected {
                reason: "invalid logical path",
            });
        }
        let mut rel = path.join("/");
        rel.push_str(".pr");
        let mut attempts = Attempts::new(&self.retries);
        acquire_source(
            &self.root.fd,
            Path::new(&rel),
            &self.fd_dir,
            max_bytes,
            &mut attempts,
        )
    }
}

impl Entry {
    pub(crate) fn read(&self, max_bytes: u64) -> Result<Vec<u8>, SourceError> {
        let mut attempts = Attempts::new(&self.retries);
        acquire_source(
            &self.root.fd,
            Path::new(&self.relative),
            &self.fd_dir,
            max_bytes,
            &mut attempts,
        )
    }
}

/// The retry allowance of one acquisition, drawing on the provider-wide aggregate.
pub(crate) struct Attempts<'a> {
    left: u32,
    aggregate: &'a Cell<u32>,
}

impl<'a> Attempts<'a> {
    pub(crate) fn new(aggregate: &'a Cell<u32>) -> Self {
        Attempts {
            left: RETRIES_PER_ACQUISITION,
            aggregate,
        }
    }

    /// Consumes one retry if both the per-acquisition and the aggregate allowance permit it.
    fn take(&mut self) -> bool {
        let used = self.aggregate.get();
        if self.left == 0 || used >= AGGREGATE_RETRIES {
            return false;
        }
        self.left -= 1;
        self.aggregate.set(used + 1);
        true
    }
}

/// A failure of one step: a definitive errno, or transient failures beyond the retry allowance.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum StepError {
    Errno(Errno),
    RetriesExhausted,
}

/// Runs `op`, retrying only `EAGAIN` and `EINTR`, within `attempts`.
pub(crate) fn with_retries<T>(
    attempts: &mut Attempts<'_>,
    mut op: impl FnMut() -> Result<T, Errno>,
) -> Result<T, StepError> {
    loop {
        match op() {
            Ok(v) => return Ok(v),
            Err(Errno::AGAIN | Errno::INTR) => {
                if !attempts.take() {
                    return Err(StepError::RetriesExhausted);
                }
            }
            Err(e) => return Err(StepError::Errno(e)),
        }
    }
}

/// Opens `rel` beneath `root` without opening the file itself, checks that it is a regular file, reopens that same
/// file for reading through procfs, verifies the identity, and reads at most `max_bytes + 1` bytes.
pub(crate) fn acquire_source(
    root: &OwnedFd,
    rel: &Path,
    fd_dir: &OwnedFd,
    max_bytes: u64,
    attempts: &mut Attempts<'_>,
) -> Result<Vec<u8>, SourceError> {
    let (validated, st) = open_validated(root, rel, attempts)?;
    let file = reopen_validated(fd_dir, &validated, &st, attempts)?;
    // `validated` lives until here: its descriptor number cannot be reused before the reopened file is verified.
    drop(validated);
    read_bounded(file, &st, max_bytes, attempts)
}

/// Step 1–2: confined `O_PATH` resolution and type inspection. No I/O open happens.
pub(crate) fn open_validated(
    root: &OwnedFd,
    rel: &Path,
    attempts: &mut Attempts<'_>,
) -> Result<(OwnedFd, Stat), SourceError> {
    let fd = with_retries(attempts, || {
        rustix::fs::openat2(
            root,
            rel,
            OFlags::PATH | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
            CONFINED,
        )
    })
    .map_err(|e| resolve_failure(&e))?;
    let st =
        with_retries(attempts, || rustix::fs::fstat(&fd)).map_err(|e| io_failure("inspect", &e))?;
    match FileType::from_raw_mode(st.st_mode) {
        FileType::RegularFile => Ok((fd, st)),
        other => Err(SourceError::Rejected {
            reason: non_regular_reason(other),
        }),
    }
}

/// Step 3–4: reopen the validated object for reading through the anchored procfs descriptor directory. This is the
/// one intentional magic-link traversal: a single numeric component naming a descriptor this process holds, resolved
/// inside the verified procfs directory. Source paths never traverse magic links (`CONFINED`).
pub(crate) fn reopen_validated(
    fd_dir: &OwnedFd,
    validated: &OwnedFd,
    st: &Stat,
    attempts: &mut Attempts<'_>,
) -> Result<std::fs::File, SourceError> {
    let name = validated.as_raw_fd().to_string();
    let fd = with_retries(attempts, || {
        rustix::fs::openat(
            fd_dir,
            name.as_str(),
            OFlags::RDONLY | OFlags::NOCTTY | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )
    })
    .map_err(|e| match e {
        StepError::Errno(Errno::ACCESS) => SourceError::Rejected {
            reason: "permission denied",
        },
        e => io_failure("reopen", &e),
    })?;
    let st2 =
        with_retries(attempts, || rustix::fs::fstat(&fd)).map_err(|e| io_failure("verify", &e))?;
    if FileType::from_raw_mode(st2.st_mode) != FileType::RegularFile
        || st2.st_dev != st.st_dev
        || st2.st_ino != st.st_ino
    {
        return Err(SourceError::Rejected {
            reason: "file identity changed during access",
        });
    }
    Ok(std::fs::File::from(fd))
}

/// Step 5: read at most `max_bytes + 1` bytes; more than `max_bytes` is too large.
pub(crate) fn read_bounded(
    mut file: std::fs::File,
    st: &Stat,
    max_bytes: u64,
    attempts: &mut Attempts<'_>,
) -> Result<Vec<u8>, SourceError> {
    let cap = max_bytes
        .checked_add(1)
        .and_then(|c| usize::try_from(c).ok())
        .ok_or_else(|| SourceError::Io("byte bound not representable".to_string()))?;
    // The size reported at inspection is not trusted for allocation: the file may change.
    let _ = st;
    // Requested capacity grows by doubling and is clamped to `cap` = max_bytes + 1; a failed reservation fails closed
    // instead of aborting. Because the buffer only grows when the next bytes do not fit, the requested capacity is at
    // most min(cap, 2 * bytes read). That is what Rust requests from the allocator; the block the allocator actually
    // provides may be larger (allocator-dependent rounding), and a reallocation briefly holds the old block and the new
    // one (old <= new / 2 while doubling), plus the fixed 8 KiB stack chunk.
    let mut buf: Vec<u8> = Vec::new();
    let mut chunk = [0u8; 8192];
    while buf.len() < cap {
        let want = chunk.len().min(cap - buf.len());
        match file.read(&mut chunk[..want]) {
            Ok(0) => break,
            Ok(n) => {
                if buf.capacity() - buf.len() < n {
                    let target = grown_capacity(buf.capacity(), buf.len() + n, cap);
                    buf.try_reserve_exact(target - buf.len()).map_err(|_| {
                        SourceError::Io("cannot allocate the source buffer".to_string())
                    })?;
                }
                buf.extend_from_slice(&chunk[..n]);
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => {
                if !attempts.take() {
                    return Err(SourceError::Rejected {
                        reason: "retries exhausted",
                    });
                }
            }
            Err(e) => return Err(SourceError::Io(format!("read failed ({e})"))),
        }
    }
    if u64::try_from(buf.len()).map_or(true, |n| n > max_bytes) {
        return Err(SourceError::TooLarge);
    }
    // No shrink: `shrink_to_fit` reallocates, and a failed reallocation aborts the process instead of failing closed.
    // The requested capacity is already at most twice the bytes read (and at most `cap`).
    Ok(buf)
}

pub(crate) fn not_found_text() -> String {
    std::io::Error::from_raw_os_error(Errno::NOENT.raw_os_error()).to_string()
}

/// The capacity to grow a read buffer to: at least `needed`, doubling the current capacity for amortized growth, and
/// never more than `cap` (the read bound plus its sentinel byte). `needed` never exceeds `cap` in the read loop.
pub(crate) fn grown_capacity(capacity: usize, needed: usize, cap: usize) -> usize {
    cap.min(capacity.saturating_mul(2).max(needed))
}

/// The rejection word for a non-regular object.
pub(crate) fn non_regular_reason(t: FileType) -> &'static str {
    match t {
        FileType::RegularFile => "regular file",
        FileType::Directory => "directory",
        FileType::Symlink => "symbolic link",
        FileType::Fifo => "fifo",
        FileType::Socket => "socket",
        FileType::CharacterDevice | FileType::BlockDevice => "device",
        _ => "unknown file type",
    }
}

/// Maps a failure of confined resolution. Only causes the errno actually establishes are named: `EXDEV` covers both
/// an escape and a mount crossing, and `EPERM` has several causes, so neither is attributed further.
pub(crate) fn resolve_failure(e: &StepError) -> SourceError {
    let reason = match e {
        StepError::RetriesExhausted => "retries exhausted",
        StepError::Errno(Errno::NOENT) => return SourceError::NotFound,
        StepError::Errno(Errno::NOSYS) => return SourceError::FacilityUnavailable,
        StepError::Errno(Errno::LOOP) => "symbolic link in path",
        StepError::Errno(Errno::XDEV) => "path leaves the root or crosses a mount",
        StepError::Errno(Errno::NOTDIR) => "a path component is not a directory",
        StepError::Errno(Errno::ACCESS) => "permission denied",
        StepError::Errno(Errno::PERM) => "operation not permitted",
        StepError::Errno(Errno::NAMETOOLONG) => "name too long",
        StepError::Errno(e) => return SourceError::Io(format!("open failed ({e})")),
    };
    SourceError::Rejected { reason }
}

fn io_failure(step: &str, e: &StepError) -> SourceError {
    match e {
        StepError::RetriesExhausted => SourceError::Rejected {
            reason: "retries exhausted",
        },
        StepError::Errno(e) => SourceError::Io(format!("{step} failed ({e})")),
    }
}

/// The operating system's wording of an errno (for example "Operation not permitted (os error 1)").
pub(crate) fn os_text(e: Errno) -> String {
    std::io::Error::from_raw_os_error(e.raw_os_error()).to_string()
}

/// Opening `/proc/self/fd` with `openat2` failed. `ENOSYS` and `EPERM` concern `openat2` itself (a kernel before 5.6,
/// or a seccomp policy refusing the call); `EINVAL`/`E2BIG` mean the resolution flags are not accepted; anything else
/// is a failure to open the directory.
pub(crate) fn fd_dir_open_failure(e: Errno) -> String {
    match e {
        Errno::NOSYS => format!("openat2 is not implemented by this kernel ({})", os_text(e)),
        Errno::PERM => format!(
            "openat2 was refused (for example by a seccomp policy) ({})",
            os_text(e)
        ),
        Errno::INVAL | Errno::TOOBIG => format!(
            "openat2 does not accept the required resolution flags ({})",
            os_text(e)
        ),
        _ => format!("/proc/self/fd cannot be opened ({})", os_text(e)),
    }
}

/// The `openat2` capability probe (every confinement flag the provider uses, on `/proc` itself) failed.
pub(crate) fn capability_probe_failure(e: Errno) -> String {
    match e {
        Errno::NOSYS => format!("openat2 is not implemented by this kernel ({})", os_text(e)),
        Errno::PERM => format!(
            "openat2 was refused (for example by a seccomp policy) ({})",
            os_text(e)
        ),
        Errno::INVAL | Errno::TOOBIG => format!(
            "openat2 does not accept the required resolution flags ({})",
            os_text(e)
        ),
        _ => format!("the openat2 capability probe failed ({})", os_text(e)),
    }
}

/// `fd` must be the root directory of a procfs filesystem: a failed inspection and a rejected object are reported
/// differently.
pub(crate) fn check_procfs_root(fd: &OwnedFd) -> Result<(), String> {
    let fs = rustix::fs::fstatfs(fd)
        .map_err(|e| format!("/proc cannot be inspected (fstatfs: {})", os_text(e)))?;
    if fs.f_type != rustix::fs::PROC_SUPER_MAGIC {
        return Err("/proc is not a procfs filesystem".to_string());
    }
    let st = rustix::fs::fstat(fd)
        .map_err(|e| format!("/proc cannot be inspected (fstat: {})", os_text(e)))?;
    if st.st_ino != PROC_ROOT_INO || FileType::from_raw_mode(st.st_mode) != FileType::Directory {
        return Err("/proc is not the root directory of a procfs filesystem".to_string());
    }
    Ok(())
}

/// `fd` (the opened `/proc/self/fd`) must be on procfs.
pub(crate) fn check_on_procfs(fd: &OwnedFd) -> Result<(), String> {
    let fs = rustix::fs::fstatfs(fd).map_err(|e| {
        format!(
            "/proc/self/fd cannot be inspected (fstatfs: {})",
            os_text(e)
        )
    })?;
    if fs.f_type != rustix::fs::PROC_SUPER_MAGIC {
        return Err("/proc/self/fd is not on procfs".to_string());
    }
    Ok(())
}

/// Checks that `fd_dir` is this process's own descriptor table; the error names the step that failed.
pub(crate) fn reaches_own_descriptor(fd_dir: &OwnedFd) -> Result<(), String> {
    // The probe object is an anonymous memory file created here, close-on-exec, never passed to anyone: its inode
    // exists in this process's descriptor table only. A table that resolves the probe's number to that same inode is
    // therefore this process's own. (Probing with a shared object, such as the `/proc` directory itself, would not
    // discriminate: another process may hold a descriptor to the same object under the same number.)
    let probe = rustix::fs::memfd_create("pura-procfs-probe", rustix::fs::MemfdFlags::CLOEXEC)
        .map_err(|e| {
            format!(
                "the procfs probe cannot create its anonymous memory file (memfd_create: {})",
                os_text(e)
            )
        })?;
    let want = rustix::fs::fstat(&probe).map_err(|e| {
        format!(
            "the procfs probe file cannot be inspected (fstat: {})",
            os_text(e)
        )
    })?;
    let name = probe.as_raw_fd().to_string();
    let got = rustix::fs::openat(
        fd_dir,
        name.as_str(),
        OFlags::PATH | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map_err(|e| {
        format!(
            "/proc/self/fd does not resolve this process's descriptors ({})",
            os_text(e)
        )
    })?;
    let got = rustix::fs::fstat(&got).map_err(|e| {
        format!(
            "the descriptor resolved through /proc/self/fd cannot be inspected (fstat: {})",
            os_text(e)
        )
    })?;
    if got.st_dev == want.st_dev && got.st_ino == want.st_ino {
        Ok(())
    } else {
        Err("/proc/self/fd is not this process's descriptor table (a descriptor resolves to another object)".to_string())
    }
}

#[cfg(test)]
mod tests;
