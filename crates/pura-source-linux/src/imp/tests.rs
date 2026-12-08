//! Unit tests of the provider steps, the retry policy and the failure mapping.

use super::*;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};

static SEQ: AtomicU32 = AtomicU32::new(0);

/// A fresh directory under the system temporary directory, removed on drop. Its canonical path is checked to lie
/// inside the temporary directory before anything is written.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        let base = fs::canonicalize(std::env::temp_dir()).expect("temp dir");
        let p = base.join(format!(
            "pura-src-unit-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&p).expect("create scratch");
        assert!(fs::canonicalize(&p).expect("canonical").starts_with(&base));
        Scratch(p)
    }
    fn root(&self) -> OwnedFd {
        rustix::fs::open(
            &self.0,
            OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
        )
        .expect("root")
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fd_dir() -> OwnedFd {
    let s = Sources::acquire().expect("provider available on the test host");
    Rc::try_unwrap(s.fd_dir).expect("sole owner")
}

#[test]
fn two_retries_mean_three_attempts_of_one_step() {
    let agg = Cell::new(0);
    let mut a = Attempts::new(&agg);
    let mut calls = 0;
    let r: Result<(), StepError> = with_retries(&mut a, || {
        calls += 1;
        Err(Errno::AGAIN)
    });
    assert_eq!(r, Err(StepError::RetriesExhausted));
    assert_eq!(calls, 3);
    assert_eq!(agg.get(), 2);
}

#[test]
fn a_transient_failure_followed_by_success_succeeds() {
    let agg = Cell::new(0);
    let mut a = Attempts::new(&agg);
    let mut calls = 0;
    let r = with_retries(&mut a, || {
        calls += 1;
        if calls < 3 {
            Err(Errno::INTR)
        } else {
            Ok(7)
        }
    });
    assert_eq!(r, Ok(7));
    assert_eq!(agg.get(), 2);
}

#[test]
fn retries_are_shared_across_the_steps_of_one_acquisition() {
    let agg = Cell::new(0);
    let mut a = Attempts::new(&agg);
    let mut n = 0;
    // Step one consumes one retry, step two another; step three's first transient failure finds none left.
    assert_eq!(
        with_retries(&mut a, || {
            n += 1;
            if n == 1 {
                Err(Errno::AGAIN)
            } else {
                Ok(())
            }
        }),
        Ok(())
    );
    let mut m = 0;
    assert_eq!(
        with_retries(&mut a, || {
            m += 1;
            if m == 1 {
                Err(Errno::INTR)
            } else {
                Ok(())
            }
        }),
        Ok(())
    );
    let mut k = 0;
    let r: Result<(), StepError> = with_retries(&mut a, || {
        k += 1;
        Err(Errno::AGAIN)
    });
    assert_eq!(r, Err(StepError::RetriesExhausted));
    assert_eq!(k, 1);
    assert_eq!(agg.get(), RETRIES_PER_ACQUISITION);
}

#[test]
fn the_aggregate_retry_allowance_bounds_every_later_acquisition() {
    let agg = Cell::new(AGGREGATE_RETRIES - 1);
    let mut a = Attempts::new(&agg);
    let mut calls = 0;
    let r: Result<(), StepError> = with_retries(&mut a, || {
        calls += 1;
        Err(Errno::AGAIN)
    });
    assert_eq!(r, Err(StepError::RetriesExhausted));
    assert_eq!(calls, 2, "one retry left in the aggregate");
    assert_eq!(agg.get(), AGGREGATE_RETRIES);
    let mut b = Attempts::new(&agg);
    let mut calls = 0;
    let r: Result<(), StepError> = with_retries(&mut b, || {
        calls += 1;
        Err(Errno::INTR)
    });
    assert_eq!(r, Err(StepError::RetriesExhausted));
    assert_eq!(calls, 1);
}

#[test]
fn definitive_failures_are_never_retried() {
    let agg = Cell::new(0);
    let mut a = Attempts::new(&agg);
    let mut calls = 0;
    let r: Result<(), StepError> = with_retries(&mut a, || {
        calls += 1;
        Err(Errno::LOOP)
    });
    assert_eq!(r, Err(StepError::Errno(Errno::LOOP)));
    assert_eq!((calls, agg.get()), (1, 0));
}

#[test]
fn resolution_failures_map_to_truthful_categories() {
    let m = |e| resolve_failure(&StepError::Errno(e));
    assert_eq!(m(Errno::NOENT), SourceError::NotFound);
    assert_eq!(m(Errno::NOSYS), SourceError::FacilityUnavailable);
    assert_eq!(
        m(Errno::LOOP),
        SourceError::Rejected {
            reason: "symbolic link in path"
        }
    );
    // EXDEV is either an escape or a mount crossing; the reason names both rather than guessing.
    assert_eq!(
        m(Errno::XDEV),
        SourceError::Rejected {
            reason: "path leaves the root or crosses a mount"
        }
    );
    // EPERM has several causes; it is reported as such, not as a blocked syscall or a permission problem.
    assert_eq!(
        m(Errno::PERM),
        SourceError::Rejected {
            reason: "operation not permitted"
        }
    );
    assert_eq!(
        m(Errno::ACCESS),
        SourceError::Rejected {
            reason: "permission denied"
        }
    );
    assert_eq!(
        m(Errno::NOTDIR),
        SourceError::Rejected {
            reason: "a path component is not a directory"
        }
    );
    assert!(matches!(m(Errno::MFILE), SourceError::Io(_)));
    assert_eq!(
        resolve_failure(&StepError::RetriesExhausted),
        SourceError::Rejected {
            reason: "retries exhausted"
        }
    );
}

#[test]
fn capability_probe_failures_name_only_what_the_errno_shows() {
    assert!(probe_failure(Errno::NOSYS).contains("not implemented"));
    assert!(probe_failure(Errno::PERM).contains("not permitted"));
    assert!(probe_failure(Errno::INVAL).contains("resolution flags"));
    assert!(probe_failure(Errno::TOOBIG).contains("resolution flags"));
}

#[test]
fn every_non_regular_type_has_a_rejection_reason() {
    // Device nodes are never created by these tests; the mapping is checked here instead.
    assert_eq!(non_regular_reason(FileType::CharacterDevice), "device");
    assert_eq!(non_regular_reason(FileType::BlockDevice), "device");
    assert_eq!(non_regular_reason(FileType::Fifo), "fifo");
    assert_eq!(non_regular_reason(FileType::Socket), "socket");
    assert_eq!(non_regular_reason(FileType::Directory), "directory");
    assert_eq!(non_regular_reason(FileType::Symlink), "symbolic link");
    assert_eq!(non_regular_reason(FileType::Unknown), "unknown file type");
}

#[test]
fn a_trailing_symlink_yields_an_o_path_descriptor_that_the_type_check_rejects() {
    let s = Scratch::new();
    fs::write(s.0.join("real.pr"), "fn main() {}\n").expect("write");
    std::os::unix::fs::symlink("real.pr", s.0.join("link.pr")).expect("symlink");
    let root = s.root();
    // The kernel behavior this guards against: O_PATH | O_NOFOLLOW with RESOLVE_NO_SYMLINKS returns a descriptor to
    // the link itself instead of failing with ELOOP.
    let fd = rustix::fs::openat2(
        &root,
        "link.pr",
        OFlags::PATH | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
        CONFINED,
    )
    .expect("the kernel returns a descriptor for a trailing symlink");
    let st = rustix::fs::fstat(&fd).expect("fstat");
    assert_eq!(FileType::from_raw_mode(st.st_mode), FileType::Symlink);
    let agg = Cell::new(0);
    let r = open_validated(&root, Path::new("link.pr"), &mut Attempts::new(&agg));
    assert_eq!(
        r.map(|_| ()),
        Err(SourceError::Rejected {
            reason: "symbolic link"
        })
    );
}

#[test]
fn reading_reaches_the_validated_file_not_a_later_one_at_the_same_path() {
    let s = Scratch::new();
    fs::write(s.0.join("m.pr"), "original").expect("write");
    let root = s.root();
    let agg = Cell::new(0);
    let mut a = Attempts::new(&agg);
    let (validated, st) = open_validated(&root, Path::new("m.pr"), &mut a).expect("validated");
    // Replace the path between validation and reopening.
    fs::rename(s.0.join("m.pr"), s.0.join("old.pr")).expect("rename");
    fs::write(s.0.join("m.pr"), "replacement").expect("write");
    let dir = fd_dir();
    let file = reopen_validated(&dir, &validated, &st, &mut a).expect("reopen");
    let bytes = read_bounded(file, &st, 1024, &mut a).expect("read");
    assert_eq!(bytes, b"original");
}

#[test]
fn growth_after_validation_cannot_exceed_the_bound() {
    let s = Scratch::new();
    fs::write(s.0.join("g.pr"), "12345").expect("write");
    let root = s.root();
    let dir = fd_dir();
    for (extra, bound, want_ok) in [
        (0usize, 5u64, true),
        (1, 5, false),
        (0, 4, false),
        (3, 8, true),
    ] {
        let agg = Cell::new(0);
        let mut a = Attempts::new(&agg);
        let (validated, st) = open_validated(&root, Path::new("g.pr"), &mut a).expect("validated");
        let file = reopen_validated(&dir, &validated, &st, &mut a).expect("reopen");
        if extra > 0 {
            let mut w = fs::OpenOptions::new()
                .append(true)
                .open(s.0.join("g.pr"))
                .expect("append");
            w.write_all(&b"xxxxxxxx"[..extra]).expect("grow");
        }
        let r = read_bounded(file, &st, bound, &mut a);
        assert_eq!(r.is_ok(), want_ok, "extra {extra} bound {bound}: {r:?}");
        if !want_ok {
            assert_eq!(r, Err(SourceError::TooLarge));
        }
        fs::write(s.0.join("g.pr"), "12345").expect("reset");
    }
}

#[test]
fn the_procfs_anchor_is_verified_against_an_own_descriptor() {
    let dir = fd_dir();
    assert!(is_procfs(&dir));
    let s = Scratch::new();
    let probe = s.root();
    assert!(reaches_own_descriptor(&dir, &probe));
    // A directory that is not the descriptor table fails the probe.
    assert!(!reaches_own_descriptor(&probe, &probe));
}
