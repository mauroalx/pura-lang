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
fn acquisition_failures_name_the_operation_and_keep_the_errno() {
    // `openat2` itself (ENOSYS, EPERM) and its flags (EINVAL, E2BIG) are named; any other errno of the same call is a
    // failure to open `/proc/self/fd`, or of the capability probe. The operating system's errno wording is kept.
    assert!(
        fd_dir_open_failure(Errno::NOSYS).starts_with("openat2 is not implemented by this kernel")
    );
    assert!(fd_dir_open_failure(Errno::PERM).starts_with("openat2 was refused"));
    assert!(fd_dir_open_failure(Errno::INVAL).contains("resolution flags"));
    assert!(fd_dir_open_failure(Errno::TOOBIG).contains("resolution flags"));
    assert!(fd_dir_open_failure(Errno::NOENT).starts_with("/proc/self/fd cannot be opened"));
    assert!(fd_dir_open_failure(Errno::ACCESS).starts_with("/proc/self/fd cannot be opened"));
    assert!(capability_probe_failure(Errno::NOSYS).starts_with("openat2 is not implemented"));
    assert!(
        capability_probe_failure(Errno::XDEV).starts_with("the openat2 capability probe failed")
    );
    for (e, f) in [
        (Errno::PERM, fd_dir_open_failure(Errno::PERM)),
        (Errno::NOENT, fd_dir_open_failure(Errno::NOENT)),
        (Errno::XDEV, capability_probe_failure(Errno::XDEV)),
    ] {
        assert!(f.ends_with(&format!("({})", os_text(e))), "{f}");
    }
}

#[test]
fn a_directory_that_is_not_the_procfs_root_is_rejected_for_that_reason() {
    // A scratch directory is inspected successfully and rejected as not procfs; `/proc/self` is procfs but not its root.
    let s = Scratch::new();
    assert_eq!(
        check_procfs_root(&s.root()),
        Err("/proc is not a procfs filesystem".to_string())
    );
    let self_dir = rustix::fs::open(
        "/proc/self",
        OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .expect("/proc/self");
    assert_eq!(
        check_procfs_root(&self_dir),
        Err("/proc is not the root directory of a procfs filesystem".to_string())
    );
    let proc = rustix::fs::open(
        "/proc",
        OFlags::PATH | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .expect("/proc");
    assert_eq!(check_procfs_root(&proc), Ok(()));
    assert_eq!(
        check_on_procfs(&s.root()),
        Err("/proc/self/fd is not on procfs".to_string())
    );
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
    assert_eq!(check_on_procfs(&dir), Ok(()));
    assert_eq!(reaches_own_descriptor(&dir), Ok(()));
    // A directory that is not a descriptor table cannot resolve the probe's number.
    let s = Scratch::new();
    let err = reaches_own_descriptor(&s.root()).expect_err("not a descriptor table");
    assert!(
        err.starts_with("/proc/self/fd does not resolve this process's descriptors ("),
        "{err}"
    );
}

#[test]
fn a_foreign_descriptor_table_holding_the_same_object_is_rejected() {
    // A child process holds the `/proc` directory object under every descriptor number from 3 to 255. A probe that
    // compares a shared object (the earlier design probed with this process's own `/proc` descriptor) would find the
    // same object under its number in the child's table and accept it as ours. The anonymous-file probe must not.
    let proc = rustix::fs::open(
        "/proc",
        OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .expect("proc");
    let n = proc.as_raw_fd();
    assert!(
        (3..=255).contains(&n),
        "this test needs a small descriptor number, got {n}"
    );
    let script: String = (3..=255)
        .map(|k| format!("exec {k}</proc; "))
        .collect::<String>()
        + "exec sleep 30";
    let mut child = std::process::Command::new("bash")
        .args(["-c", &script])
        .spawn()
        .expect("spawn bash");
    let foreign = format!("{}/fd", child.id());
    let num = n.to_string();
    let ours = rustix::fs::fstat(&proc).expect("proc");
    // Ready only once the child's number `n` holds the `/proc` object: before its `exec n</proc` runs, the shell may
    // hold another file under that number.
    let mut child_dir = None;
    for _ in 0..500 {
        if let Ok(d) = rustix::fs::openat2(
            &proc,
            foreign.as_str(),
            OFlags::PATH | OFlags::DIRECTORY | OFlags::CLOEXEC,
            Mode::empty(),
            ResolveFlags::BENEATH | ResolveFlags::NO_MAGICLINKS | ResolveFlags::NO_XDEV,
        ) {
            let same = rustix::fs::openat(
                &d,
                num.as_str(),
                OFlags::PATH | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .and_then(|fd| rustix::fs::fstat(&fd))
            .is_ok_and(|st| (st.st_dev, st.st_ino) == (ours.st_dev, ours.st_ino));
            if same {
                child_dir = Some(d);
                break;
            }
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    let child_dir = child_dir.expect("the child's descriptor table holds number n");
    // The weakness: through number `n`, the child's table reaches the same object as ours.
    let shared = rustix::fs::openat(
        &child_dir,
        num.as_str(),
        OFlags::PATH | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .and_then(|fd| rustix::fs::fstat(&fd))
    .expect("child fd n");
    assert_eq!((shared.st_dev, shared.st_ino), (ours.st_dev, ours.st_ino));
    // The probe rejects the foreign table and accepts our own.
    let foreign_accepted = reaches_own_descriptor(&child_dir).is_ok();
    let own_accepted = reaches_own_descriptor(&fd_dir()).is_ok();
    let _ = child.kill();
    let _ = child.wait();
    assert!(
        !foreign_accepted,
        "a foreign descriptor table was accepted as this process's own"
    );
    assert!(own_accepted);
}

#[test]
fn the_returned_buffer_capacity_never_exceeds_the_bound() {
    // The requested capacity of the returned buffer is at most min(bound + 1, 2 * length): what Rust asked the allocator
    // for (`Vec::capacity`), not the allocator's own block size, which is allocator-dependent.
    let s = Scratch::new();
    let dir = fd_dir();
    let root = s.root();
    for (len, bound) in [
        (0usize, 0u64),
        (0, 100),
        (1, 1),
        (8191, 1 << 20),
        (8193, 1 << 20),
        (100_000, 100_000),
        (100_000, 1_000_000),
        (300_001, 1 << 22),
        (5, 4),
    ] {
        fs::write(s.0.join("b.pr"), vec![b'x'; len]).expect("write");
        let agg = Cell::new(0);
        let mut a = Attempts::new(&agg);
        let (validated, st) = open_validated(&root, Path::new("b.pr"), &mut a).expect("validated");
        let file = reopen_validated(&dir, &validated, &st, &mut a).expect("reopen");
        match read_bounded(file, &st, bound, &mut a) {
            Ok(v) => {
                assert_eq!(v.len(), len);
                let cap = usize::try_from(bound + 1).expect("cap");
                let limit = cap.min(2 * len);
                assert!(
                    v.capacity() <= limit,
                    "length {len}, bound {bound}: capacity {} > min(bound + 1, 2 * length) = {limit}",
                    v.capacity()
                );
            }
            Err(e) => assert!(len as u64 > bound && e == SourceError::TooLarge, "{e:?}"),
        }
    }
}

#[test]
fn buffer_growth_never_exceeds_the_bound_and_always_fits_the_bytes() {
    // Every combination around the boundaries: empty, one, the bound, the bound - 1, and large capacities.
    for cap in [1usize, 2, 8192, 8193, 16 * 1024 * 1024 + 1, usize::MAX] {
        for capacity in [0usize, 1, cap / 2, cap.saturating_sub(1), cap] {
            for needed in [
                1usize,
                capacity.saturating_add(1),
                cap / 2 + 1,
                cap.saturating_sub(1),
                cap,
            ] {
                if needed > cap || needed == 0 {
                    continue;
                }
                let g = grown_capacity(capacity, needed, cap);
                assert!(
                    g <= cap,
                    "grew past the bound: capacity {capacity} needed {needed} cap {cap} -> {g}"
                );
                assert!(
                    g >= needed,
                    "too small: capacity {capacity} needed {needed} cap {cap} -> {g}"
                );
            }
        }
    }
    // Amortized growth: below the bound, the capacity at least doubles.
    assert_eq!(grown_capacity(100, 101, 1_000), 200);
    assert_eq!(grown_capacity(600, 601, 1_000), 1_000);
}
