//! Native kernels implemented **outside** the virtual machine.
//!
//! The kernels of a catalog group provided by kernels are injected by the host when it builds its native host
//! (`pura_vm::NativeHost::with_services`). This crate reaches a run only through the VM's kernel interface
//! (`pura_vm::kernel`): typed arguments, and typed construction of the result under a scoped admission. It depends on
//! the VM and the native catalog; nothing in the language core depends on it.
//!
//! Today it implements test-only kernels of the conformance suite (not a standard library): `test_kernel_upper`
//! (`String -> String`), and two kernels over the opaque value type `TestBlob`, whose values are byte strings in a
//! binary format of this crate: `test_blob_pack` (`String -> Result<List<TestBlob>, Error>`) and `test_blob_unpack`
//! (`TestBlob -> String`). The blob kernels are in a test catalog that neither `pura run` nor the conformance language
//! catalog selects.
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
//! let _ = pura_vm::kernel::KernelCtx { cx: todo!(), args: &[], catalog: todo!(), result: None };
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
//! A list element's buffer cannot be built outside an admission (private constructor of a tuple struct):
//!
//! ```compile_fail,E0603
//! let _ = pura_vm::kernel::BytesWriter(todo!());
//! ```
//!
//! While a list result is being built, the context can do nothing else (the list builder holds the context):
//!
//! ```compile_fail,E0499
//! use pura_vm::kernel::{KernelCtx, KernelError, KernelValue};
//! fn k(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
//!     let b = cx.ok_list(pura_natives::ValueType::TestBlob, 1, 0)?;
//!     let _ = cx.ret_err("no");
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
//! fn l(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
//!     let mut b = cx.ok_list(pura_natives::ValueType::TestBlob, 1, 0)?;
//!     b.push_bytes(1, |w| w.push(&[0]))?;
//!     b.finish()
//! }
//! let _: pura_vm::kernel::KernelFn = l;
//! ```

#![forbid(unsafe_code)]

use pura_natives::{Native, ValueType};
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
            Native::TestBlobPack => Some(test_blob_pack),
            Native::TestBlobUnpack => Some(test_blob_unpack),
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

/// The binary format of a `TestBlob` (this crate's own representation; the VM stores it as opaque bytes): a magic
/// byte, the field's position (`u16`, little endian), the length of the text (`u32`, little endian), then the text's
/// UTF-8 bytes. The magic byte is not valid UTF-8, so a blob is never a text.
pub mod blob {
    /// The first byte of every blob.
    pub const MAGIC: u8 = 0xB1;
    /// The bytes before the text.
    pub const HEADER: usize = 7;

    /// The header of the blob of a text of `text_len` bytes at field position `index`.
    pub fn header(index: u16, text_len: u32) -> [u8; HEADER] {
        let i = index.to_le_bytes();
        let n = text_len.to_le_bytes();
        [MAGIC, i[0], i[1], n[0], n[1], n[2], n[3]]
    }

    /// The text a blob encodes. Total: a blob is built only by `test_blob_pack` (typed construction of the value type),
    /// so its bytes always have this format; any other input decodes to its longest valid UTF-8 text prefix after the
    /// header (never a panic, never a read beyond the bytes).
    #[must_use]
    pub fn text(bytes: &[u8]) -> &str {
        let data = bytes.get(HEADER..).unwrap_or(&[]);
        match std::str::from_utf8(data) {
            Ok(t) => t,
            Err(e) => std::str::from_utf8(&data[..e.valid_up_to()]).unwrap_or(""),
        }
    }
}

/// `test_blob_pack(text: String) -> Result<List<TestBlob>, Error>`: one blob per comma-separated field of `text`, in
/// order, or `Err` when a field is empty. The list (one element per field) is admitted before anything is built, each
/// blob before it exists; an empty field met after some blobs were built drops the builder, which releases the list,
/// every blob already built and the reserved `Ok` wrapper, and the result is the `Err`.
fn test_blob_pack(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    let text = cx.arg_str(0)?;
    let fields = text.split(',').count();
    let mut list = cx.ok_list(ValueType::TestBlob, fields, text.len() as u64)?;
    for (i, field) in text.split(',').enumerate() {
        if field.is_empty() {
            drop(list);
            return cx.ret_err("empty field");
        }
        // Positions beyond `u16` and lengths beyond `u32` saturate in the header (the text itself is never truncated).
        let index = u16::try_from(i).unwrap_or(u16::MAX);
        let len = u32::try_from(field.len()).unwrap_or(u32::MAX);
        list.push_bytes(blob::HEADER + field.len(), |w| {
            w.push(&blob::header(index, len))?;
            w.push(field.as_bytes())
        })?;
    }
    list.finish()
}

/// `test_blob_unpack(b: TestBlob) -> String`: the text blob `b` encodes, admitted at exactly its length before it is
/// copied, with the blob's bytes charged as the work read.
fn test_blob_unpack(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
    let b = cx.arg_bytes(0, ValueType::TestBlob)?;
    let t = blob::text(&b);
    let mut out = cx.admit_str(t.len(), b.len() as u64)?;
    out.push_str(t)?;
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

    #[test]
    fn the_blob_format_round_trips_and_is_not_a_text() {
        let mut b = blob::header(3, 2).to_vec();
        b.extend_from_slice("é".as_bytes());
        assert_eq!(blob::text(&b), "é");
        assert!(std::str::from_utf8(&b).is_err(), "a blob is not a text");
        assert_eq!(b[..blob::HEADER], [blob::MAGIC, 3, 0, 2, 0, 0, 0]);
        // Total on any bytes: shorter than the header, or invalid UTF-8 after it.
        assert_eq!(blob::text(&[]), "");
        assert_eq!(blob::text(&[blob::MAGIC]), "");
        let mut bad = blob::header(0, 3).to_vec();
        bad.extend_from_slice(&[b'a', 0xFF, b'b']);
        assert_eq!(blob::text(&bad), "a");
    }
}
