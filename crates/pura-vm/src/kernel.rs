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
//! * read its arguments as typed Rust values ([`KernelCtx::arg_str`], [`KernelCtx::arg_int`], …, and the bytes of an
//!   opaque value of a catalog value type with [`KernelCtx::arg_bytes`]);
//! * produce its result only by typed construction against the native's declared return type: a scalar
//!   ([`KernelCtx::ret_int`], …), a string built under a scoped admission ([`KernelCtx::admit_str`]), which admits the
//!   result's memory and work before anything is built and installs the result when it finishes, a list of opaque
//!   values installed as the `Ok` payload of a declared `Result` ([`KernelCtx::ok_list`]), each element admitted before
//!   it is built, or the `Err` of a declared `Result` ([`KernelCtx::ret_err`]).
//!
//! # Arguments are checked before the kernel runs
//!
//! Before a kernel is called, the VM checks every argument against the parameter type the native's catalog signature
//! declares (a scalar, a string, or an opaque value of exactly the declared value type of the run's catalog). An
//! argument of another type is refused (`NativeArgumentContract`) **before any kernel code runs**, so a kernel never
//! observes, and never acts on, an argument of the wrong type. The typed readers check again (defense in depth).
//!
//! # Opaque values
//!
//! A kernel names a catalog value type ([`pura_natives::ValueType`]) to read or build an opaque value, and the VM
//! resolves it against the run's catalog: a type the catalog does not have, a type other than the one the declared type
//! has at that position, or a type whose declared representation is not the one being built is refused
//! (`NativeReturnContract`) before anything is admitted. A kernel never sees or builds the VM's representation of a
//! value: it reads bytes and writes bytes into a buffer the VM admitted.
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
use pura_natives::{Catalog, Leaf, Native, Shape, ValueType};

use crate::native::{BytesSink, ListAdmission, NativeCtx, NativeFailure, Out, StrAdmission};
use crate::value::{HObj, OpaquePayload, OpaqueTy, Value};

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
    /// The host's catalog: the one the run's value-type ids are numbered in.
    catalog: Catalog,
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

/// The bytes of an opaque value argument, shared (no copy). It cannot outlive the call.
#[derive(Debug)]
pub struct KernelBytes<'c> {
    bytes: Rc<[u8]>,
    _call: std::marker::PhantomData<&'c ()>,
}

impl std::ops::Deref for KernelBytes<'_> {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.bytes
    }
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

    /// The bytes of argument `i`, an opaque value of value type `ty` (whose declared representation is a byte string).
    ///
    /// # Errors
    /// The argument does not exist or is not a value of exactly `ty` in the run's catalog (the VM checked the arguments
    /// against the declared parameter types before the kernel was called, so a kernel that names its own declared
    /// type never sees this).
    pub fn arg_bytes(&self, i: usize, ty: ValueType) -> Result<KernelBytes<'c>, KernelError> {
        let refused = KernelError(NativeFailure::ArgumentContract);
        let want = OpaqueTy::in_catalog(self.catalog, ty).ok_or(refused)?;
        let Some(Value::Obj(h)) = self.args.get(i) else {
            return Err(refused);
        };
        match self.cx.view().get(h) {
            Ok(HObj::Opaque {
                ty: t,
                payload: OpaquePayload::Bytes(b),
            }) if *t == want => Ok(KernelBytes {
                bytes: Rc::clone(b),
                _call: std::marker::PhantomData,
            }),
            _ => Err(refused),
        }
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

    /// Opens the admission of the call's result as `Ok(list)` of the declared `Result`, with a list of at most `len`
    /// opaque values of value type `ty`: charges `work` units, reserves the `Ok` wrapper, then admits the list's storage
    /// for `len` elements, before anything is built. Each element is admitted when it is pushed. A refusal changes
    /// nothing in the heap. While the builder lives the context can do nothing else; dropping it releases everything it
    /// admitted and built.
    ///
    /// # Errors
    /// The declared return type is not a `Result` whose `Ok` type is a list of exactly `ty` in the run's catalog, or a
    /// result was already installed (`ReturnContract`, before anything is admitted); the step budget, the heap's byte
    /// or object limit, the collection length cap, or the allocator refused.
    pub fn ok_list(
        &mut self,
        ty: ValueType,
        len: usize,
        work: u64,
    ) -> Result<ListBuilder<'_>, KernelError> {
        let declared = self.cx.declared_ret();
        let refused = KernelError(NativeFailure::ReturnContract {
            expected: declared,
            found: ValTy::CollKind(pura_bytecode::CollCtor::List),
        });
        if self.result.is_some() {
            return Err(refused);
        }
        let t = OpaqueTy::in_catalog(self.catalog, ty).ok_or(refused)?;
        let len = u64::try_from(len).map_err(|_| KernelError(NativeFailure::HeapBytes))?;
        let admission = self.cx.admit_ok_list(t, len, work).map_err(ke)?;
        Ok(ListBuilder {
            admission,
            slot: &mut self.result,
            ty: t,
        })
    }

    /// Returns `Err(error)` of the declared `Result`, with a new `Error` whose message is a copy of `msg` (admitted
    /// before it is made; the work is charged first).
    ///
    /// # Errors
    /// The declared return type is not a `Result` with the prelude `Error`, or a result was already installed
    /// (`ReturnContract`); the step budget, or the heap refused.
    pub fn ret_err(&mut self, msg: &str) -> Result<KernelValue, KernelError> {
        if self.result.is_some() {
            return Err(KernelError(NativeFailure::ReturnContract {
                expected: self.cx.declared_ret(),
                found: ValTy::Error,
            }));
        }
        let v = self
            .cx
            .build(Out::Err(Box::new(Out::Error(msg))))
            .map_err(ke)?;
        self.result = Some(v);
        Ok(KernelValue { _sealed: () })
    }
}

/// The builder of a kernel's `Ok(list)` result: the admission itself (see [`KernelCtx::ok_list`]). Dropping it without
/// finishing releases the list, every element already pushed and the wrapper's reservation.
pub struct ListBuilder<'k> {
    admission: ListAdmission<'k>,
    slot: &'k mut Option<Value>,
    ty: OpaqueTy,
}

/// The buffer of one opaque element being built (see [`ListBuilder::push_bytes`]): it never grows beyond what was
/// admitted for it.
pub struct BytesWriter<'s, 'p>(&'s mut BytesSink<'p>);

impl BytesWriter<'_, '_> {
    /// Appends `b`.
    ///
    /// # Errors
    /// More than the admitted capacity (an integrity failure; nothing appended).
    pub fn push(&mut self, b: &[u8]) -> Result<(), KernelError> {
        self.0.push(b).map_err(ke)
    }

    /// The number of bytes appended so far.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether nothing was appended yet.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.len() == 0
    }
}

impl ListBuilder<'_> {
    /// Admits one more element, a byte string of at most `cap` bytes (its work and memory, before it exists), builds
    /// it with `fill` and pushes it. A refusal, or a failure of `fill`, leaves the list as it was.
    ///
    /// # Errors
    /// More elements than admitted, or bytes beyond `cap` (integrity failures of the kernel); the step budget or the
    /// heap refused; whatever `fill` returned.
    pub fn push_bytes(
        &mut self,
        cap: usize,
        fill: impl FnOnce(&mut BytesWriter<'_, '_>) -> Result<(), KernelError>,
    ) -> Result<(), KernelError> {
        self.admission
            .push_opaque_bytes(self.ty, cap, |sink| {
                fill(&mut BytesWriter(sink)).map_err(|KernelError(e)| e)
            })
            .map_err(ke)
    }

    /// Installs `Ok(list)` as the call's result, transferring the admitted memory to it (the wrapper was reserved when
    /// the admission opened, so nothing can be refused here but an integrity fault).
    ///
    /// # Errors
    /// An integrity fault or the allocator refused; nothing is installed and everything is released.
    pub fn finish(self) -> Result<KernelValue, KernelError> {
        let ListBuilder {
            admission, slot, ..
        } = self;
        let v = admission.finish().map_err(ke)?;
        *slot = Some(v);
        Ok(KernelValue { _sealed: () })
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

/// The run-time check of a kernel's arguments against the parameter types its catalog signature declares, made before
/// the kernel runs (see the module documentation): a scalar or a string by its type, an opaque value by its exact type
/// (id and catalog key) in `catalog`. Any mismatch, or a parameter the kernel interface cannot read, is refused.
fn check_args(
    native: Native,
    catalog: Catalog,
    args: &[Value],
    cx: &NativeCtx<'_>,
) -> Result<(), NativeFailure> {
    let params = native.def().signature.params;
    if args.len() != params.len() {
        return Err(NativeFailure::ArgumentContract);
    }
    for (v, p) in args.iter().zip(params) {
        let ok = match p {
            Shape::Leaf(Leaf::Int) => matches!(v, Value::Int(_)),
            Shape::Leaf(Leaf::Float) => matches!(v, Value::Float(_)),
            Shape::Leaf(Leaf::Bool) => matches!(v, Value::Bool(_)),
            Shape::Leaf(Leaf::Str) => v.as_str(cx.view()).is_some(),
            Shape::Leaf(Leaf::Value(vt)) => match (OpaqueTy::in_catalog(catalog, *vt), v) {
                (Some(want), Value::Obj(h)) => {
                    matches!(cx.view().get(h), Ok(HObj::Opaque { ty, .. }) if *ty == want)
                }
                _ => false,
            },
            _ => false,
        };
        if !ok {
            return Err(NativeFailure::ArgumentContract);
        }
    }
    Ok(())
}

/// Calls kernel `k`, the implementation of `native`, for one native call and returns the result it installed (see the
/// module documentation). The arguments are checked against the declared parameter types first: a refused argument
/// means the kernel is not called at all.
#[inline(never)]
pub(crate) fn invoke(
    k: KernelFn,
    native: Native,
    catalog: Catalog,
    args: &[Value],
    cx: &mut NativeCtx<'_>,
) -> Result<Value, NativeFailure> {
    check_args(native, catalog, args, cx)?;
    let mut kc = KernelCtx {
        cx,
        args,
        catalog,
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
    use pura_natives::{Catalog, Native, ValueType};

    pub(crate) struct TestKernels;
    pub(crate) static TEST_KERNELS: TestKernels = TestKernels;

    impl StdKernels for TestKernels {
        fn kernel(&self, native: Native) -> Option<KernelFn> {
            match native {
                Native::TestKernelUpper => Some(upper),
                Native::TestBlobPack => Some(blob_pack),
                Native::TestBlobUnpack => Some(blob_unpack),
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

    thread_local! {
        /// How many times a blob kernel's body started on this thread (the argument check happens before it).
        pub(crate) static BLOB_KERNEL_RUNS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    }

    /// The bytes before a blob's text: a magic byte (not valid UTF-8), the field position (`u16` LE) and the text
    /// length (`u32` LE). The same format as the external kernel crate's.
    pub(crate) const BLOB_HEADER: usize = 7;

    pub(crate) fn blob_header(index: u16, len: u32) -> [u8; BLOB_HEADER] {
        let i = index.to_le_bytes();
        let n = len.to_le_bytes();
        [0xB1, i[0], i[1], n[0], n[1], n[2], n[3]]
    }

    /// `test_blob_pack`: one blob per comma-separated field, or `Err` at the first empty field.
    pub(crate) fn blob_pack(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
        BLOB_KERNEL_RUNS.with(|c| c.set(c.get() + 1));
        let text = cx.arg_str(0)?;
        let fields = text.split(',').count();
        let mut list = cx.ok_list(ValueType::TestBlob, fields, text.len() as u64)?;
        for (i, field) in text.split(',').enumerate() {
            if field.is_empty() {
                drop(list);
                return cx.ret_err("empty field");
            }
            let index = u16::try_from(i).unwrap_or(u16::MAX);
            let len = u32::try_from(field.len()).unwrap_or(u32::MAX);
            list.push_bytes(BLOB_HEADER + field.len(), |w| {
                w.push(&blob_header(index, len))?;
                w.push(field.as_bytes())
            })?;
        }
        list.finish()
    }

    /// `test_blob_unpack`: the text a blob encodes (its longest valid UTF-8 prefix after the header).
    pub(crate) fn blob_unpack(cx: &mut KernelCtx<'_, '_>) -> Result<KernelValue, KernelError> {
        BLOB_KERNEL_RUNS.with(|c| c.set(c.get() + 1));
        let b = cx.arg_bytes(0, ValueType::TestBlob)?;
        let data = b.get(BLOB_HEADER..).unwrap_or(&[]);
        let t = match std::str::from_utf8(data) {
            Ok(t) => t,
            Err(e) => std::str::from_utf8(&data[..e.valid_up_to()]).unwrap_or(""),
        };
        let mut out = cx.admit_str(t.len(), b.len() as u64)?;
        out.push_str(t)?;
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
