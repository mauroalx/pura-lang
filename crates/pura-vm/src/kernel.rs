//! The kernel interface: how a native implemented **outside** the VM reaches a run.
//!
//! A catalog group whose provider is [`Provider::Kernel`](pura_natives::Provider::Kernel) is implemented by kernels
//! that the host (the driver) injects when it builds its [`NativeHost`](crate::NativeHost): a set of kernels is a
//! value implementing [`StdKernels`], which gives the implementation of each kernel native as a plain function. The
//! host resolves every kernel native of its catalog when it is built; a catalog whose kernels are not all provided is
//! refused there, before any module is verified or run (never at the call).
//!
//! A kernel receives a [`KernelCtx`] and nothing else. The context is sealed: it has no public constructor, and it
//! exposes no heap, frame, register, value, output sink, resource table or platform service. A kernel can
//!
//! * read its arguments as typed Rust values ([`KernelCtx::arg_str`], [`KernelCtx::arg_int`], …);
//! * produce its result only by typed construction against the native's declared return type: a scalar
//!   ([`KernelCtx::ret_int`], …) or a string built under a scoped admission ([`KernelCtx::admit_str`]), which admits the
//!   result's memory and work before anything is built and installs the result when it finishes.
//!
//! A kernel's result never leaves the VM: finishing a construction installs the value in the call and hands back a
//! [`KernelValue`], a proof that the result was installed, which the kernel returns. A kernel that returns without
//! having installed a result, installs two, or installs one of another type than declared is refused as a defect
//! (`NativeReturnContract`), and whatever it built is released. The VM checks the returned value against the declared
//! type again, as for every native.
//!
//! Kernels of this interface are **leaf** natives: they run to completion inside the call, never run program code, never
//! suspend and never re-enter the VM, and they only borrow their arguments. An operation that needs a platform service
//! (files, clocks, the network) or that changes the control of the run (suspension, workers) is not a kernel of this
//! kind; platform services are a separate capability, [`PlatformServices`], that a kernel context does not give.

use std::rc::Rc;

use pura_bytecode::ValTy;
use pura_natives::Native;

use crate::native::{NativeCtx, NativeFailure, StrAdmission};
use crate::value::Value;

/// The implementation of one kernel native.
pub type KernelFn = for<'c, 'a> fn(&mut KernelCtx<'c, 'a>) -> Result<KernelValue, KernelError>;

/// A set of kernels, injected by the host when it builds its native host.
pub trait StdKernels {
    /// The implementation of kernel native `native`, or `None` when this set does not provide it. Asked once per
    /// kernel native of the host's catalog, when the host is built.
    fn kernel(&self, native: Native) -> Option<KernelFn>;
}

/// The services of the platform the program runs on (files, clocks, the network, …): a capability separate from the
/// kernel interface, provided by the host. No service is defined yet and no native of any catalog requires one; a
/// [`KernelCtx`] never gives access to it.
pub trait PlatformServices {}

/// What a host injects when it builds its native host.
#[derive(Clone, Copy, Default)]
pub struct HostServices<'s> {
    /// The kernels of the catalog's kernel groups.
    pub kernels: Option<&'s dyn StdKernels>,
    /// The platform services (none is required by any native yet; the host retains nothing of them).
    pub platform: Option<&'s dyn PlatformServices>,
}

impl std::fmt::Debug for HostServices<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HostServices")
            .field("kernels", &self.kernels.is_some())
            .field("platform", &self.platform.is_some())
            .finish()
    }
}

/// Why a native host could not be built.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostError {
    /// The catalog has kernel natives but no kernel set was injected.
    NoKernels {
        /// The first kernel native of the catalog.
        native: &'static str,
    },
    /// The injected kernel set does not provide this kernel native of the catalog.
    KernelMissing { native: &'static str },
}

impl std::fmt::Display for HostError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            HostError::NoKernels { native } => {
                write!(
                    f,
                    "the native catalog needs kernels (`{native}`), but none were provided"
                )
            }
            HostError::KernelMissing { native } => {
                write!(f, "the provided kernels do not implement `{native}`")
            }
        }
    }
}

impl std::error::Error for HostError {}

/// The context of one kernel call (see the module documentation). Sealed: built only by the VM.
pub struct KernelCtx<'c, 'a> {
    cx: &'c mut NativeCtx<'a>,
    args: &'c [Value],
    result: Option<Value>,
}

/// Proof that a kernel installed its result (see the module documentation). It carries nothing and has no public
/// constructor: it is obtained only by installing a result.
#[derive(Debug)]
pub struct KernelValue {
    _sealed: (),
}

/// A refused or failed kernel operation, to be returned by the kernel (`?`). It has no public constructor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KernelError(NativeFailure);

impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "kernel operation refused: {:?}", self.0)
    }
}

impl std::error::Error for KernelError {}

/// Wraps a failure of the VM's own operations (crate-private: a kernel cannot fabricate one).
fn ke(f: NativeFailure) -> KernelError {
    KernelError(f)
}

/// A string argument: the run's text, shared (no copy). It cannot outlive the call.
#[derive(Debug)]
pub struct KernelStr<'c> {
    text: Rc<str>,
    _call: std::marker::PhantomData<&'c ()>,
}

impl std::ops::Deref for KernelStr<'_> {
    type Target = str;
    fn deref(&self) -> &str {
        &self.text
    }
}

impl<'c> KernelCtx<'c, '_> {
    /// The number of arguments.
    #[must_use]
    pub fn arg_count(&self) -> usize {
        self.args.len()
    }

    /// Argument `i` as a string.
    ///
    /// # Errors
    /// The argument does not exist or is not a string (a verified program never does that).
    pub fn arg_str(&self, i: usize) -> Result<KernelStr<'c>, KernelError> {
        let text = self
            .args
            .get(i)
            .and_then(|v| v.as_str(self.cx.view()))
            .cloned()
            .ok_or(KernelError(NativeFailure::ArgumentContract))?;
        Ok(KernelStr {
            text,
            _call: std::marker::PhantomData,
        })
    }

    /// Argument `i` as an `Int`.
    ///
    /// # Errors
    /// As [`arg_str`](KernelCtx::arg_str).
    pub fn arg_int(&self, i: usize) -> Result<i64, KernelError> {
        self.args
            .get(i)
            .and_then(Value::as_int)
            .ok_or(KernelError(NativeFailure::ArgumentContract))
    }

    /// Argument `i` as a `Float`.
    ///
    /// # Errors
    /// As [`arg_str`](KernelCtx::arg_str).
    pub fn arg_float(&self, i: usize) -> Result<f64, KernelError> {
        self.args
            .get(i)
            .and_then(Value::as_float)
            .ok_or(KernelError(NativeFailure::ArgumentContract))
    }

    /// Argument `i` as a `Bool`.
    ///
    /// # Errors
    /// As [`arg_str`](KernelCtx::arg_str).
    pub fn arg_bool(&self, i: usize) -> Result<bool, KernelError> {
        self.args
            .get(i)
            .and_then(Value::as_bool)
            .ok_or(KernelError(NativeFailure::ArgumentContract))
    }

    /// Installs an inline result after checking that the declared return type is `ty`.
    fn install_inline(&mut self, ty: ValTy, v: Value) -> Result<KernelValue, KernelError> {
        let expected = self.cx.declared_ret();
        if expected != ty || self.result.is_some() {
            return Err(KernelError(NativeFailure::ReturnContract {
                expected,
                found: ty,
            }));
        }
        self.result = Some(v);
        Ok(KernelValue { _sealed: () })
    }

    /// Returns an `Int`.
    ///
    /// # Errors
    /// The declared return type is not `Int`, or a result was already installed.
    pub fn ret_int(&mut self, v: i64) -> Result<KernelValue, KernelError> {
        self.install_inline(ValTy::Int, Value::Int(v))
    }

    /// Returns a `Float`.
    ///
    /// # Errors
    /// As [`ret_int`](KernelCtx::ret_int).
    pub fn ret_float(&mut self, v: f64) -> Result<KernelValue, KernelError> {
        self.install_inline(ValTy::Float, Value::Float(v))
    }

    /// Returns a `Bool`.
    ///
    /// # Errors
    /// As [`ret_int`](KernelCtx::ret_int).
    pub fn ret_bool(&mut self, v: bool) -> Result<KernelValue, KernelError> {
        self.install_inline(ValTy::Bool, Value::Bool(v))
    }

    /// Returns `Unit`.
    ///
    /// # Errors
    /// As [`ret_int`](KernelCtx::ret_int).
    pub fn ret_unit(&mut self) -> Result<KernelValue, KernelError> {
        self.install_inline(ValTy::Unit, Value::Unit)
    }

    /// Opens the admission of the string result, of at most `cap` bytes, charging `work` units of input work plus
    /// `cap` units of output (64 units per step) before anything is reserved; then reserves the result object and its
    /// bytes, and only then allocates the buffer. A refusal changes nothing in the heap. While the builder lives the
    /// context can do nothing else.
    ///
    /// # Errors
    /// The declared return type is not `String` or a result was already installed (`ReturnContract`, before anything
    /// is charged); the step budget, the heap's byte or object limit, or the allocator refused.
    pub fn admit_str(&mut self, cap: usize, work: u64) -> Result<StrBuilder<'_>, KernelError> {
        let expected = self.cx.declared_ret();
        if expected != ValTy::Str || self.result.is_some() {
            return Err(KernelError(NativeFailure::ReturnContract {
                expected,
                found: ValTy::Str,
            }));
        }
        let admission = self.cx.admit_str(cap, work).map_err(ke)?;
        Ok(StrBuilder {
            admission,
            slot: &mut self.result,
        })
    }
}

/// The builder of a kernel's string result: the admission itself (see [`KernelCtx::admit_str`]). Dropping it without
/// finishing releases exactly what was admitted.
pub struct StrBuilder<'k> {
    admission: StrAdmission<'k>,
    slot: &'k mut Option<Value>,
}

impl StrBuilder<'_> {
    /// Appends `s`.
    ///
    /// # Errors
    /// More than the admitted capacity (an integrity failure; nothing appended).
    pub fn push_str(&mut self, s: &str) -> Result<(), KernelError> {
        self.admission.push_str(s).map_err(ke)
    }

    /// Appends `c`.
    ///
    /// # Errors
    /// As [`push_str`](StrBuilder::push_str).
    pub fn push_char(&mut self, c: char) -> Result<(), KernelError> {
        self.admission.push_char(c).map_err(ke)
    }

    /// Installs the string as the call's result, transferring the admitted memory to it.
    ///
    /// # Errors
    /// The heap refused the momentary copy of the text into the heap's string (byte limit), or an integrity fault;
    /// nothing is installed and the admission is released.
    pub fn finish(self) -> Result<KernelValue, KernelError> {
        let StrBuilder { admission, slot } = self;
        let v = admission.finish().map_err(ke)?;
        *slot = Some(v);
        Ok(KernelValue { _sealed: () })
    }
}

/// Calls kernel `k` for one native call and returns the result it installed (see the module documentation).
#[inline(never)]
pub(crate) fn invoke(
    k: KernelFn,
    args: &[Value],
    cx: &mut NativeCtx<'_>,
) -> Result<Value, NativeFailure> {
    let mut kc = KernelCtx {
        cx,
        args,
        result: None,
    };
    let r = k(&mut kc);
    let KernelCtx { cx, result, .. } = kc;
    match (r, result) {
        (Ok(_), Some(v)) => Ok(v),
        (Ok(_), None) => Err(NativeFailure::ReturnContract {
            expected: cx.declared_ret(),
            found: ValTy::Unit,
        }),
        (Err(KernelError(e)), result) => {
            if let Some(v) = result {
                cx.discard(v);
            }
            Err(e)
        }
    }
}

/// A kernel set for the VM's own tests (the VM cannot depend on the kernel crates): the conformance kernels written
/// against the public kernel interface, as an external kernel crate writes them.
#[cfg(test)]
pub(crate) mod test_kernels {
    use super::{HostServices, KernelCtx, KernelError, KernelFn, KernelValue, StdKernels};
    use pura_natives::{Catalog, Native};

    pub(crate) struct TestKernels;
    pub(crate) static TEST_KERNELS: TestKernels = TestKernels;

    impl StdKernels for TestKernels {
        fn kernel(&self, native: Native) -> Option<KernelFn> {
            match native {
                Native::TestKernelUpper => Some(upper),
                _ => None,
            }
        }
    }

    pub(crate) fn upper(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
        let s = cx.arg_str(0)?;
        let mut out = cx.admit_str(s.len(), s.len() as u64)?;
        for c in s.chars() {
            out.push_char(c.to_ascii_uppercase())?;
        }
        out.finish()
    }

    /// The host of the conformance language catalog with these kernels.
    pub(crate) fn conformance_host() -> crate::NativeHost {
        crate::NativeHost::with_services(
            Catalog::language(true),
            HostServices {
                kernels: Some(&TEST_KERNELS),
                platform: None,
            },
        )
        .expect("the test kernels provide every conformance kernel")
    }
}
