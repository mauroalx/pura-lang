//! Descriptor lifetime: successful and failing acquisitions release every descriptor they open. This test has its own
//! binary, so no concurrent test changes the process's descriptor count while it runs.
#![cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

use std::fs;
use std::path::Path;

use pura_modules::{EntrySource, PackageSource};
use pura_source_linux::LinuxSources;

fn open_descriptors() -> usize {
    fs::read_dir("/proc/self/fd").expect("fd dir").count()
}

#[test]
fn acquisitions_release_every_descriptor() {
    let base = fs::canonicalize(std::env::temp_dir()).expect("temp");
    let dir = base.join(format!("pura-src-fd-{}", std::process::id()));
    fs::create_dir(&dir).expect("scratch");
    assert!(fs::canonicalize(&dir)
        .expect("canonical")
        .starts_with(&base));
    fs::write(dir.join("ok.pr"), "x").expect("write");
    fs::write(dir.join("big.pr"), "0123456789").expect("write");
    std::os::unix::fs::symlink("ok.pr", dir.join("link.pr")).expect("link");
    fs::create_dir(dir.join("d.pr")).expect("dir");

    let src = LinuxSources::acquire().expect("provider");
    let root = src.root(&dir).expect("root");
    let pkg = src.package(&root);
    let entry = src.entry(&root, Path::new("ok.pr")).expect("entry");
    let seg = |s: &str| vec![s.to_string()];
    // Warm up once so lazily opened runtime descriptors are not counted.
    let _ = pkg.read(&seg("ok"), 10);
    let before = open_descriptors();
    for _ in 0..500 {
        assert!(pkg.read(&seg("ok"), 10).is_ok());
        assert!(pkg.read(&seg("big"), 3).is_err());
        assert!(pkg.read(&seg("link"), 10).is_err());
        assert!(pkg.read(&seg("d"), 10).is_err());
        assert!(pkg.read(&seg("missing"), 10).is_err());
        assert!(entry.read(10).is_ok());
    }
    let after = open_descriptors();
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(before, after, "descriptors leaked");
}
