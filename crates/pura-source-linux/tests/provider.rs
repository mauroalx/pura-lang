//! Provider behavior on real directory trees: confinement, non-regular objects, races, bounds and entry parity.
//! Every tree lives in a fresh directory under the system temporary directory. No device node is ever created.
#![cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::Duration;

use pura_modules::{EntrySource, PackageSource, SourceError};
use pura_source_linux::{AcquireError, LinuxSources};

static SEQ: AtomicU32 = AtomicU32::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        let base = fs::canonicalize(std::env::temp_dir()).expect("temp dir");
        let p = base.join(format!(
            "pura-src-it-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&p).expect("create scratch");
        assert!(fs::canonicalize(&p).expect("canonical").starts_with(&base));
        Scratch(p)
    }
    fn path(&self, rel: &str) -> PathBuf {
        self.0.join(rel)
    }
    fn write(&self, rel: &str, text: &str) {
        let p = self.path(rel);
        fs::create_dir_all(p.parent().expect("parent")).expect("dirs");
        fs::write(p, text).expect("write");
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn seg(dotted: &str) -> Vec<String> {
    dotted.split('.').map(str::to_string).collect()
}

fn package(s: &Scratch, root: &str) -> (LinuxSources, pura_source_linux::LinuxPackage) {
    let src = LinuxSources::acquire().expect("the test host supports the provider");
    let r = src.root(&s.path(root)).expect("root");
    let p = src.package(&r);
    (src, p)
}

fn rejected(reason: &'static str) -> Result<Vec<u8>, SourceError> {
    Err(SourceError::Rejected { reason })
}

/// Runs `f` on another thread and fails the test if it does not finish in time (a blocking open would hang).
fn within<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let _ = tx.send(f());
    });
    rx.recv_timeout(Duration::from_secs(10))
        .expect("the operation must not block")
}

fn mkfifo(p: &Path) {
    rustix::fs::mknodat(
        rustix::fs::CWD,
        p,
        rustix::fs::FileType::Fifo,
        rustix::fs::Mode::RUSR | rustix::fs::Mode::WUSR,
        0,
    )
    .expect("mkfifo");
}

#[test]
fn reads_a_module_beneath_its_root() {
    let s = Scratch::new();
    s.write("pkg/geo/shapes.pr", "pub fn f() {}\n");
    let (_src, p) = package(&s, "pkg");
    assert_eq!(
        p.read(&seg("geo.shapes"), 1 << 20).expect("read"),
        b"pub fn f() {}\n"
    );
    assert_eq!(
        p.read(&seg("geo.missing"), 1 << 20),
        Err(SourceError::NotFound)
    );
}

#[test]
fn the_per_file_bound_is_exact() {
    let s = Scratch::new();
    s.write("pkg/a.pr", "0123456789");
    s.write("pkg/empty.pr", "");
    let (_src, p) = package(&s, "pkg");
    assert!(p.read(&seg("a"), 10).is_ok());
    assert_eq!(p.read(&seg("a"), 9), Err(SourceError::TooLarge));
    assert_eq!(p.read(&seg("a"), 0), Err(SourceError::TooLarge));
    assert_eq!(p.read(&seg("empty"), 0).expect("empty"), b"");
}

#[test]
fn invalid_logical_paths_are_refused_without_resolution() {
    let s = Scratch::new();
    s.write("pkg/a.pr", "x");
    let (_src, p) = package(&s, "pkg");
    for bad in [
        vec![],
        vec!["..".to_string()],
        vec!["A".to_string()],
        vec!["a/b".to_string()],
    ] {
        assert_eq!(
            p.read(&bad, 10),
            rejected("invalid logical path"),
            "{bad:?}"
        );
    }
}

#[test]
fn static_symlinks_are_rejected_in_every_position() {
    let s = Scratch::new();
    s.write("outside/secret.pr", "SENTINEL");
    s.write("pkg/real/m.pr", "ok");
    symlink(s.path("outside/secret.pr"), s.path("pkg/abs.pr")).expect("abs");
    symlink("real/m.pr", s.path("pkg/rel.pr")).expect("rel");
    symlink("../outside", s.path("pkg/esc")).expect("escape dir");
    symlink("real", s.path("pkg/dirlink")).expect("dir link");
    symlink("nowhere.pr", s.path("pkg/broken.pr")).expect("broken");
    symlink("loop.pr", s.path("pkg/loop.pr")).expect("loop");
    let (_src, p) = package(&s, "pkg");
    // Trailing links reach the type check through an O_PATH descriptor to the link itself.
    assert_eq!(p.read(&seg("abs"), 100), rejected("symbolic link"));
    assert_eq!(p.read(&seg("rel"), 100), rejected("symbolic link"));
    assert_eq!(p.read(&seg("broken"), 100), rejected("symbolic link"));
    assert_eq!(p.read(&seg("loop"), 100), rejected("symbolic link"));
    // Intermediate links are refused by the kernel during resolution.
    assert_eq!(
        p.read(&seg("esc.secret"), 100),
        rejected("symbolic link in path")
    );
    assert_eq!(
        p.read(&seg("dirlink.m"), 100),
        rejected("symbolic link in path")
    );
    assert_eq!(p.read(&seg("real.m"), 100).expect("plain"), b"ok");
}

#[test]
fn non_regular_objects_are_rejected_without_blocking() {
    let s = Scratch::new();
    fs::create_dir_all(s.path("pkg/d.pr")).expect("dir named like a module");
    mkfifo(&s.path("pkg/f.pr"));
    let _sock = std::os::unix::net::UnixListener::bind(s.path("pkg/sock.pr")).expect("socket");
    s.write("pkg/file", "x");
    let root = s.0.clone();
    let got = within(move || {
        let src = LinuxSources::acquire().expect("provider");
        let p = src.package(&src.root(&root.join("pkg")).expect("root"));
        (
            p.read(&seg("d"), 10),
            p.read(&seg("f"), 10),
            p.read(&seg("sock"), 10),
            p.read(&seg("file.x"), 10),
        )
    });
    assert_eq!(got.0, rejected("directory"));
    assert_eq!(got.1, rejected("fifo"), "a FIFO is inspected, never opened");
    assert_eq!(got.2, rejected("socket"));
    assert_eq!(got.3, rejected("a path component is not a directory"));
}

#[test]
fn hard_links_inside_the_root_are_permitted() {
    let s = Scratch::new();
    s.write("pkg/a.pr", "shared");
    fs::hard_link(s.path("pkg/a.pr"), s.path("pkg/b.pr")).expect("hard link");
    let (_src, p) = package(&s, "pkg");
    assert_eq!(p.read(&seg("b"), 100).expect("hard link"), b"shared");
}

#[test]
fn replacing_the_root_pathname_after_acquisition_has_no_effect() {
    let s = Scratch::new();
    s.write("pkg/m.pr", "original");
    s.write("other/m.pr", "SENTINEL");
    let (_src, p) = package(&s, "pkg");
    fs::rename(s.path("pkg"), s.path("pkg_moved")).expect("move root");
    symlink(s.path("other"), s.path("pkg")).expect("replace root with a link");
    assert_eq!(p.read(&seg("m"), 100).expect("read"), b"original");
    fs::remove_file(s.path("pkg")).expect("unlink");
    fs::create_dir(s.path("pkg")).expect("new root");
    fs::write(s.path("pkg/m.pr"), "SENTINEL").expect("write");
    assert_eq!(p.read(&seg("m"), 100).expect("read"), b"original");
}

#[test]
fn a_mount_crossing_is_rejected_where_the_host_offers_one() {
    // /dev/shm is a separate tmpfs mount on most Linux hosts. If it is not a distinct mount here, the case cannot be
    // exercised safely and is reported as skipped (the EXDEV mapping is unit-tested).
    use std::os::unix::fs::MetadataExt;
    let (Ok(dev), Ok(shm)) = (fs::metadata("/dev"), fs::metadata("/dev/shm")) else {
        eprintln!("SKIPPED: /dev or /dev/shm unavailable");
        return;
    };
    if dev.dev() == shm.dev() {
        eprintln!("SKIPPED: /dev/shm is not a separate mount");
        return;
    }
    let name = format!("pura_xdev_{}", std::process::id());
    let file = Path::new("/dev/shm").join(format!("{name}.pr"));
    if fs::write(&file, "x").is_err() {
        eprintln!("SKIPPED: /dev/shm not writable");
        return;
    }
    let src = LinuxSources::acquire().expect("provider");
    let p = src.package(&src.root(Path::new("/dev")).expect("root"));
    let r = p.read(&["shm".to_string(), name], 10);
    let _ = fs::remove_file(&file);
    assert_eq!(r, rejected("path leaves the root or crosses a mount"));
}

/// A racing thread keeps swapping an intermediate directory with a symbolic link to an outside directory holding a
/// sentinel. The provider must never return the sentinel. This is probabilistic evidence; the guarantee itself comes
/// from the kernel's atomic confined resolution.
#[test]
fn concurrent_intermediate_substitution_never_escapes() {
    let s = Scratch::new();
    s.write("pkg/d/m.pr", "inside");
    s.write("outside/m.pr", "SENTINEL");
    symlink(s.path("outside"), s.path("pkg/evil")).expect("link");
    let stop = Arc::new(AtomicBool::new(false));
    let (a, b, c) = (s.path("pkg/d"), s.path("pkg/evil"), s.path("pkg/tmp"));
    let st = Arc::clone(&stop);
    let racer = thread::spawn(move || {
        let mut swaps = 0u64;
        while !st.load(Ordering::Relaxed) {
            // d <-> evil, through tmp.
            if fs::rename(&a, &c).is_ok()
                && fs::rename(&b, &a).is_ok()
                && fs::rename(&c, &b).is_ok()
            {
                swaps += 1;
            }
        }
        swaps
    });
    let (_src, p) = package(&s, "pkg");
    let (mut inside, mut rejected_link, mut other) = (0u32, 0u32, 0u32);
    for _ in 0..20_000 {
        match p.read(&seg("d.m"), 100) {
            Ok(b) => {
                assert_ne!(b, b"SENTINEL", "the provider escaped its root");
                inside += 1;
            }
            Err(SourceError::Rejected {
                reason: "symbolic link in path" | "symbolic link",
            }) => rejected_link += 1,
            // Between two renames the directory is briefly absent.
            Err(SourceError::NotFound) => other += 1,
            Err(e) => panic!("unexpected failure during the race: {e:?}"),
        }
    }
    stop.store(true, Ordering::Relaxed);
    let swaps = racer.join().expect("racer");
    eprintln!("intermediate race: swaps {swaps}, inside {inside}, rejected as link {rejected_link}, absent {other}");
    assert!(
        swaps > 0 && inside > 0 && rejected_link > 0,
        "the race must actually interleave"
    );
}

/// The final component is swapped among a regular file, a symbolic link to an outside sentinel and a FIFO. Reads
/// return the inside content or a rejection; they never block and never return the sentinel.
#[test]
fn concurrent_final_component_replacement_never_escapes_or_blocks() {
    let s = Scratch::new();
    s.write("outside/secret.pr", "SENTINEL");
    s.write("pkg/m.pr", "inside");
    s.write("pkg/spare_file", "inside");
    symlink(s.path("outside/secret.pr"), s.path("pkg/spare_link")).expect("link");
    mkfifo(&s.path("pkg/spare_fifo"));
    let stop = Arc::new(AtomicBool::new(false));
    let dir = s.path("pkg");
    let st = Arc::clone(&stop);
    let racer = thread::spawn(move || {
        let kinds = ["spare_link", "spare_fifo", "spare_file"];
        let mut i = 0usize;
        let mut swaps = 0u64;
        while !st.load(Ordering::Relaxed) {
            let k = kinds[i % 3];
            // Put the spare in place of m.pr, then move it back.
            if fs::rename(dir.join("m.pr"), dir.join("held")).is_ok() {
                let _ = fs::rename(dir.join(k), dir.join("m.pr"));
                let _ = fs::rename(dir.join("m.pr"), dir.join(k));
                let _ = fs::rename(dir.join("held"), dir.join("m.pr"));
                swaps += 1;
            }
            i += 1;
        }
        swaps
    });
    let root = s.0.clone();
    let counts = within(move || {
        let src = LinuxSources::acquire().expect("provider");
        let p = src.package(&src.root(&root.join("pkg")).expect("root"));
        let (mut ok, mut rej) = (0u32, 0u32);
        for _ in 0..20_000 {
            match p.read(&seg("m"), 100) {
                Ok(b) => {
                    assert_eq!(b, b"inside", "only the inside content may be read");
                    ok += 1;
                }
                Err(
                    SourceError::NotFound
                    | SourceError::Rejected {
                        reason: "symbolic link" | "fifo",
                    },
                ) => rej += 1,
                Err(e) => panic!("unexpected failure during the race: {e:?}"),
            }
        }
        (ok, rej)
    });
    stop.store(true, Ordering::Relaxed);
    let swaps = racer.join().expect("racer");
    eprintln!(
        "final-component race: swaps {swaps}, read {}, rejected {}",
        counts.0, counts.1
    );
    assert!(
        swaps > 0 && counts.0 > 0 && counts.1 > 0,
        "the race must actually interleave"
    );
}

#[test]
fn the_entry_source_has_the_same_guarantees() {
    let s = Scratch::new();
    s.write("app/sub/Teste.pr", "fn main() {}\n");
    s.write("app/hello-world.pr", "fn main() {}\n");
    s.write("outside/x.pr", "SENTINEL");
    symlink(s.path("outside/x.pr"), s.path("app/link.pr")).expect("link");
    mkfifo(&s.path("app/fifo.pr"));
    let root_path = s.path("app");
    let r = within(move || {
        let src = LinuxSources::acquire().expect("provider");
        let root = src.root(&root_path).expect("root");
        let read = |rel: &str, max| src.entry(&root, Path::new(rel)).expect("entry").read(max);
        (
            read("sub/Teste.pr", 100),
            read("hello-world.pr", 100),
            read("link.pr", 100),
            read("fifo.pr", 100),
            read("hello-world.pr", 5),
            src.entry(&root, Path::new("../outside/x.pr")).err(),
            src.entry(&root, Path::new("")).err(),
            src.entry(&root, Path::new("/etc/passwd")).err(),
        )
    });
    assert_eq!(
        r.0.expect("legacy name in a subdirectory"),
        b"fn main() {}\n"
    );
    assert_eq!(r.1.expect("legacy name with a hyphen"), b"fn main() {}\n");
    assert_eq!(r.2, rejected("symbolic link"));
    assert_eq!(r.3, rejected("fifo"));
    assert_eq!(r.4, Err(SourceError::TooLarge));
    assert!(matches!(r.5, Some(AcquireError::EntryPath(_))));
    assert!(matches!(r.6, Some(AcquireError::EntryPath(_))));
    assert!(matches!(r.7, Some(AcquireError::EntryPath(_))));
}

#[test]
fn a_root_that_is_not_a_directory_is_refused_at_acquisition() {
    let s = Scratch::new();
    s.write("file", "x");
    let src = LinuxSources::acquire().expect("provider");
    assert!(matches!(
        src.root(&s.path("file")),
        Err(AcquireError::Root(_))
    ));
    assert!(matches!(
        src.root(&s.path("missing")),
        Err(AcquireError::Root(_))
    ));
}

#[test]
fn normal_operation_uses_no_retries() {
    let s = Scratch::new();
    s.write("pkg/a.pr", "x");
    let (src, p) = package(&s, "pkg");
    for _ in 0..100 {
        p.read(&seg("a"), 10).expect("read");
    }
    assert_eq!(src.retries_used(), 0);
}

mod resolver {
    //! The provider behind the real resolver: diagnostics, UTF-8 validation and the aggregate byte bound.
    use super::*;
    use pura_modules::{
        resolve, EntryInput, PackageId, PackageRecord, ResolutionLimits, ResolvedProgramInput,
    };

    fn run(s: &Scratch, limits: ResolutionLimits) -> Vec<String> {
        let src = LinuxSources::acquire().expect("provider");
        let root = src.root(&s.path("app")).expect("root");
        let input = ResolvedProgramInput {
            entry: EntryInput {
                display: "main.pr".to_string(),
                dir: vec![],
                stem: "main".to_string(),
                source: Box::new(src.entry(&root, Path::new("main.pr")).expect("entry")),
            },
            packages: vec![PackageRecord {
                id: PackageId::Application,
                display_root: "app".to_string(),
                source: Box::new(src.package(&root)),
            }],
            aliases: vec![],
        };
        let g = resolve(input, limits, 100);
        g.diagnostics
            .items()
            .iter()
            .map(|d| format!("{}:{}", d.code, d.message))
            .collect()
    }

    #[test]
    fn source_rejections_and_encoding_errors_reach_the_resolver_diagnostics() {
        let s = Scratch::new();
        s.write(
            "app/main.pr",
            "import a\nimport b\nimport c\nfn main() {}\n",
        );
        s.write("app/a.pr", "pub fn f() {}\n");
        fs::write(s.path("app/b.pr"), [0xffu8, 0xfe]).expect("bytes");
        symlink(s.path("app/a.pr"), s.path("app/c.pr")).expect("link");
        let d = run(&s, ResolutionLimits::DEFAULT);
        assert!(d.iter().any(|x| x.starts_with("M0006")), "{d:?}");
        assert!(
            d.iter()
                .any(|x| x.starts_with("M0005") && x.contains("symbolic link")),
            "{d:?}"
        );
        assert!(!d.iter().any(|x| x.starts_with("M0001")), "{d:?}");
    }

    #[test]
    fn the_remaining_aggregate_bound_is_passed_to_the_provider() {
        let s = Scratch::new();
        s.write("app/main.pr", "import a\nfn main() {}\n");
        s.write("app/a.pr", "pub fn f() {}\n");
        let total =
            u64::try_from(fs::read(s.path("app/main.pr")).expect("r").len() + 14).expect("len");
        let mut limits = ResolutionLimits::DEFAULT;
        limits.max_total_source_bytes = total;
        assert!(run(&s, limits).is_empty());
        limits.max_total_source_bytes = total - 1;
        let d = run(&s, limits);
        assert!(d.iter().any(|x| x.starts_with("M0008")), "{d:?}");
    }
}
