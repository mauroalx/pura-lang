//! The kernel interface: injection at host construction, and the contract a kernel cannot escape (its result is
//! installed by typed construction against the declared type, exactly once).

#![cfg(test)]

use pura_bytecode::verify;
use pura_natives::{Catalog, Native};

use crate::kernel::test_kernels::{conformance_host, upper, TEST_KERNELS};
use crate::kernel::{
    HostError, HostServices, KernelCtx, KernelError, KernelFn, KernelValue, StdKernels,
};
use crate::{Limits, NativeHost, TerminationClass, Value, VmError};

/// A kernel set that provides nothing.
struct Empty;
impl StdKernels for Empty {
    fn kernel(&self, _: Native) -> Option<KernelFn> {
        None
    }
}

/// A kernel set that provides `test_kernel_upper` as `k`.
struct One(KernelFn);
impl StdKernels for One {
    fn kernel(&self, n: Native) -> Option<KernelFn> {
        (n == Native::TestKernelUpper).then_some(self.0)
    }
}

/// A host of a catalog with kernel natives is refused when it is built without kernels, or with a kernel set that
/// lacks one of them: before any module is verified or run. A catalog without kernel natives needs none.
#[test]
fn a_host_missing_a_required_kernel_is_refused_when_it_is_built() {
    let cat = Catalog::language(true);
    assert_eq!(
        NativeHost::with_services(cat, HostServices::default()).map(|_| ()),
        Err(HostError::NoKernels {
            native: "test_kernel_upper"
        })
    );
    assert_eq!(
        NativeHost::with_services(
            cat,
            HostServices {
                kernels: Some(&Empty),
                platform: None
            }
        )
        .map(|_| ()),
        Err(HostError::KernelMissing {
            native: "test_kernel_upper"
        })
    );
    // The kernel-less constructor refuses the catalog with the same controlled error (no panic, no host).
    assert_eq!(
        NativeHost::of_catalog(cat).map(|_| ()),
        Err(HostError::NoKernels {
            native: "test_kernel_upper"
        })
    );
    assert!(NativeHost::of_catalog(Catalog::language(false)).is_ok());
    // The same catalog with the kernels, and the language catalog without any, build.
    assert!(NativeHost::with_services(
        cat,
        HostServices {
            kernels: Some(&TEST_KERNELS),
            platform: None
        }
    )
    .is_ok());
    assert!(NativeHost::with_services(Catalog::language(false), HostServices::default()).is_ok());
    // Extending a kernel host with the collection natives keeps its kernels.
    let h = NativeHost::with_services(
        Catalog::CONFORMANCE_WITH_KERNELS,
        HostServices {
            kernels: Some(&TEST_KERNELS),
            platform: None,
        },
    )
    .expect("kernels provided")
    .with_collections();
    assert_eq!(h.catalog(), Catalog::language(true));
}

fn compile(src: &str) -> pura_bytecode::BytecodeModule {
    let (_, parsed) = pura_parser::parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors());
    let a = pura_sema::analyze_with_options(
        &parsed.program,
        usize::MAX,
        pura_sema::AnalysisOptions {
            conformance_catalog: true,
        },
    );
    assert!(
        !a.diagnostics.has_errors(),
        "{:?}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("model");
    let consts = pura_compile::evaluate_consts(&parsed.program, &model);
    pura_compile::lower_module(&parsed.program, &model, &consts, "t.pr").module
}

const SRC: &str = "fn main() {\n print(\"start\")\n print(test_kernel_upper(\"abc\"))\n}\n";

fn run_with_kernel(k: KernelFn) -> (Result<Value, VmError>, String) {
    let host = NativeHost::with_services(
        Catalog::language(true),
        HostServices {
            kernels: Some(&One(k)),
            platform: None,
        },
    )
    .expect("provided");
    let m = compile(SRC);
    let v = verify(&m, host.registry_ref()).expect("verifies");
    let mut out = Vec::new();
    let r = crate::run(&v, &host, &mut out, &Limits::default());
    (r, String::from_utf8(out).expect("utf-8"))
}

#[test]
fn a_kernel_runs_end_to_end_without_leaks() {
    let (r, out) = run_with_kernel(upper);
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "start\nABC\n");
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
    let host = conformance_host();
    assert!(host.has_registry(
        &NativeHost::with_services(
            Catalog::language(true),
            HostServices {
                kernels: Some(&TEST_KERNELS),
                platform: None
            }
        )
        .expect("provided")
        .registry()
    ));
}

thread_local! {
    static STASH: std::cell::RefCell<Option<KernelValue>> = const { std::cell::RefCell::new(None) };
}

/// Installs a result, keeps the proof for later and fails.
fn stash_then_fail(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    let mut b = cx.admit_str(1, 0)?;
    b.push_str("a")?;
    let proof = b.finish()?;
    STASH.with(|s| *s.borrow_mut() = Some(proof));
    cx.arg_int(0).map(|_| unreachable!())
}

/// Returns a proof kept from an earlier call without installing a result.
fn return_stashed(_: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    Ok(STASH
        .with(|s| s.borrow_mut().take())
        .expect("a stashed proof"))
}

fn wrong_type(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    cx.ret_int(1)
}

fn twice(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    let mut b = cx.admit_str(1, 0)?;
    b.push_str("a")?;
    b.finish()?;
    cx.ret_unit()
}

fn builds_then_fails(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    let mut b = cx.admit_str(4, 0)?;
    b.push_str("abcd")?;
    b.finish()?;
    // A later failure: the installed result is released by the VM.
    cx.arg_int(0).map(|_| unreachable!())
}

fn over_capacity(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    let mut b = cx.admit_str(2, 0)?;
    b.push_str("abc")?;
    b.finish()
}

/// A kernel that installs a result of another type than declared, installs two results, fails after installing, or
/// writes past its admission is refused, and nothing it built survives.
#[test]
fn a_kernel_cannot_escape_its_result_contract() {
    for (k, label) in [
        (wrong_type as KernelFn, "wrong type"),
        (twice, "two results"),
        (builds_then_fails, "fails after installing"),
        (over_capacity, "past its admission"),
    ] {
        let (r, out) = run_with_kernel(k);
        let e = r.expect_err(label);
        assert_eq!(e.class(), TerminationClass::Integrity, "{label}: {e:?}");
        if label == "fails after installing" {
            assert!(
                matches!(e, VmError::NativeArgumentContract { .. }),
                "{label}: {e:?}"
            );
        }
        assert_eq!(out, "start\n", "{label}");
        assert_eq!(crate::exec::test_hooks::last_live(), 0, "{label}: no leak");
    }
}

/// A proof of installation kept from an earlier call does not install anything: a kernel returning one without having
/// installed its result in this call is refused (`NativeReturnContract`), and nothing leaks.
#[test]
fn a_proof_from_another_call_installs_nothing() {
    let (r, _) = run_with_kernel(stash_then_fail);
    assert!(
        matches!(r, Err(VmError::NativeArgumentContract { .. })),
        "{r:?}"
    );
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
    let (r, out) = run_with_kernel(return_stashed);
    let e = r.expect_err("refused");
    assert!(matches!(e, VmError::NativeReturnContract { .. }), "{e:?}");
    assert_eq!(out, "start\n");
    assert_eq!(crate::exec::test_hooks::last_live(), 0, "no leak");
}
