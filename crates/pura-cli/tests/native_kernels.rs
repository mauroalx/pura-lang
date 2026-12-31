//! A native implemented outside the VM, end to end through the driver: the conformance catalog's `test_kernel_upper` is
//! a kernel of the `pura-std-kernels` crate, which the driver injects when it builds its native host. The program is
//! analysed, compiled and verified against the catalog like any other native call, and the kernel builds its result
//! through the VM's kernel interface. The language catalog that `pura run` uses has no kernel native.

use pura_cli::{run_source_with, RunOptions};
use pura_natives::{Catalog, Native};

fn conformance() -> RunOptions {
    RunOptions {
        conformance_catalog: true,
        ..RunOptions::default()
    }
}

fn run(src: &str, options: RunOptions) -> (i32, String, String) {
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run_source_with("t.pr", src, &mut out, &mut err, options);
    (
        code,
        String::from_utf8(out).expect("utf-8"),
        String::from_utf8(err).expect("utf-8"),
    )
}

#[test]
fn a_kernel_native_runs_through_the_driver() {
    let src = "fn main() {\n let s = test_kernel_upper(\"Hello, kernel 1\")\n print(s)\n print(s == \"HELLO, KERNEL 1\")\n print(test_kernel_upper(\"\"))\n}\n";
    let (code, out, err) = run(src, conformance());
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, "HELLO, KERNEL 1\ntrue\n\n");
}

#[test]
fn the_language_catalog_has_no_kernel_native() {
    assert!(!Catalog::language(false).needs_kernels());
    assert_eq!(
        Catalog::language(false).index_of(Native::TestKernelUpper),
        None
    );
    let (code, out, _) = run(
        "fn main() {\n print(test_kernel_upper(\"a\"))\n}\n",
        RunOptions::default(),
    );
    assert_eq!(code, 2, "an unknown function is a compile error");
    assert_eq!(out, "");
    // The driver's host of either catalog builds: its kernels provide every kernel native.
    assert!(pura_cli::native_host(false).is_ok());
    assert!(pura_cli::native_host(true).is_ok());
}

/// The kernel's result is admitted before it is built: under a heap limit too small for it, the run stops with the
/// byte limit (a resource-limit error), not with an unaccounted allocation.
#[test]
fn a_kernel_result_beyond_the_heap_limit_is_refused() {
    let text = "a".repeat(40_000);
    let src = format!("fn main() {{\n print(\"start\")\n let s = test_kernel_upper(\"{text}\")\n print(s == \"\")\n}}\n");
    let mut options = conformance();
    options.resources.max_heap_bytes = 100_000;
    let (code, out, err) = run(&src, options);
    assert_eq!(code, 1, "{err}");
    assert_eq!(out, "start\n");
    assert!(err.contains("heap"), "{err}");
}
