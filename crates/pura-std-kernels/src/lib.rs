//! Native kernels implemented **outside** the virtual machine.
//!
//! The kernels of a catalog group provided by kernels are injected by the host when it builds its native host
//! (`pura_vm::NativeHost::with_services`). This crate reaches a run only through the VM's kernel interface
//! (`pura_vm::kernel`): typed arguments, and typed construction of the result under a scoped admission. It depends on
//! the VM and the native catalog; nothing in the language core depends on it.
//!
//! Today it implements one test-only kernel of the conformance suite, `test_kernel_upper` (not a standard library).
//!
//! # What a kernel cannot do
//!
//! The interface is sealed. A kernel cannot build its own context, fabricate the proof that a result was installed,
//! fabricate a failure, or reach the run's heap or a native context. Each of the following fails to compile, with the
//! stated error.
//!
//! A kernel context cannot be constructed outside the VM (private fields):
//!
//! ```compile_fail,E0451
//! let _ = pura_vm::kernel::KernelCtx { cx: todo!(), args: &[], result: None };
//! ```
//!
//! The proof of an installed result cannot be fabricated (private field):
//!
//! ```compile_fail,E0451
//! let _ = pura_vm::kernel::KernelValue { _sealed: () };
//! ```
//!
//! A kernel failure cannot be fabricated (private field of a tuple struct):
//!
//! ```compile_fail,E0603
//! let _ = pura_vm::kernel::KernelError(pura_vm::NativeFailure::HeapBytes);
//! ```
//!
//! The run's heap is not reachable (a private type):
//!
//! ```compile_fail,E0603
//! use pura_vm::value::Heap;
//! ```
//!
//! A native call context cannot be constructed (a private constructor):
//!
//! ```compile_fail,E0624
//! fn f<'a>(h: &'a mut pura_vm::resources::HandleTable) { let _ = pura_vm::native::NativeCtx::new(todo!(), todo!(), todo!(), todo!(), h, todo!(), todo!(), None, todo!()); }
//! ```
//!
//! A kernel context gives no platform service (there is no such method):
//!
//! ```compile_fail,E0599
//! fn k(cx: &mut pura_vm::kernel::KernelCtx<'_, '_>) { let _ = cx.platform(); }
//! ```
//!
//! While a result is being built, the context can do nothing else (the builder is the admission and holds the
//! context):
//!
//! ```compile_fail,E0499
//! use pura_vm::kernel::{KernelCtx, KernelError, KernelValue};
//! fn k(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
//!     let b = cx.admit_str(1, 0)?;
//!     let _ = cx.ret_int(1);
//!     b.finish()
//! }
//! ```
//!
//! The same shapes through the public interface compile (the control of the examples above):
//!
//! ```
//! use pura_vm::kernel::{KernelCtx, KernelError, KernelValue};
//! fn k(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
//!     let s = cx.arg_str(0)?;
//!     let mut b = cx.admit_str(s.len(), s.len() as u64)?;
//!     b.push_str(&s)?;
//!     b.finish()
//! }
//! let _: pura_vm::kernel::KernelFn = k;
//! ```

#![forbid(unsafe_code)]

use pura_natives::Native;
use pura_vm::kernel::{KernelCtx, KernelError, KernelFn, KernelValue, StdKernels};

/// The kernels of this crate.
#[derive(Clone, Copy, Debug, Default)]
pub struct Kernels;

/// The kernels of this crate, to inject into a native host.
pub static KERNELS: Kernels = Kernels;

impl StdKernels for Kernels {
    fn kernel(&self, native: Native) -> Option<KernelFn> {
        match native {
            Native::TestKernelUpper => Some(test_kernel_upper),
            _ => None,
        }
    }
}

/// `test_kernel_upper(s: String) -> String`: the ASCII upper case of `s` (other characters unchanged). The result has
/// exactly the length of `s`, so it is admitted at that capacity before anything is built, with the input read
/// charged as work.
fn test_kernel_upper(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    let s = cx.arg_str(0)?;
    let mut out = cx.admit_str(s.len(), s.len() as u64)?;
    for c in s.chars() {
        out.push_char(c.to_ascii_uppercase())?;
    }
    out.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_set_provides_exactly_the_kernel_natives() {
        for n in Native::ALL {
            let kernel = matches!(n.def().group.provider(), pura_natives::Provider::Kernel);
            assert_eq!(KERNELS.kernel(n).is_some(), kernel, "{n:?}");
        }
    }
}
