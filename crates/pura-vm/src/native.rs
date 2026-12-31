//! Native-function integration (M0.4 Batch 3, step 7).
//!
//! A **reusable foundation** for native functions (RFC-0019): the dispatcher never changes to add a
//! native, and there is **no** dedicated opcode for `print`. A [`NativeHost`] is a table of entries,
//! each pairing a **contract** ([`NativeSig`], shared with the compiler and verifier) with its **Rust
//! implementation**. The host is a single source of truth: it can emit the [`NativeRegistry`] to
//! verify a module against (`host.registry()`), and the VM checks that this matches the registry the
//! witness was verified against — so the contract the verifier used equals the one the executed
//! implementation declares (no divergent duplication). Implementations live in the **runtime**
//! (`pura-vm`), so the VM stays frontend-independent.
//!
//! Output goes through an injected `std::io::Write` sink (Reuse First), so the VM never depends on the
//! terminal directly; tests capture into a buffer.

use std::io::Write;

use std::rc::Rc;

#[cfg(test)]
use pura_bytecode::{CapabilityBits, NativeArity, NativeRet, NativeSig};
use pura_bytecode::{ClosedArg, ClosedEntry, HandleTypeSig, NativeRegistry, TypeDef, ValTy};

use crate::resources::{ErrorObj, Handle, HandleFault};
use crate::value::{HObj, Heap, HeapError, OpaquePayload, OpaqueTy, Value};

/// Maximum nesting depth when formatting a composite value for `print` (resource limit). A value
/// nested deeper than this yields a controlled [`NativeFailure::FormatLimitExceeded`], never a stack
/// overflow or silent truncation. Generous for realistic debugging output.
const MAX_PRINT_DEPTH: u32 = 128;
/// Maximum total number of values visited while formatting one `print` argument (total-work
/// limit) — a *wide* composite graph is bounded even when it is not deep.
const MAX_PRINT_WORK: u64 = 1 << 20;
/// Maximum number of bytes of formatted text held for one `print` argument (the bound on temporary formatting storage).
/// The node-count limit `MAX_PRINT_WORK` does not bound the rendered size: a value whose fields share one large string
/// renders that string once per occurrence, so the rendered text of a small heap graph can be far larger than the graph.
/// Every append is checked against this budget before the text is produced or storage is reserved; exceeding it is the
/// controlled `FormatLimitExceeded`. A top-level `String` argument is written directly from the heap and does not use
/// this storage.
const MAX_PRINT_BYTES: u64 = 16 << 20;
/// Output bytes per execution step. Under a finite step policy the argument step charged by the `print` instruction covers
/// the first block of this many output bytes of each argument; every further started block costs one step, charged
/// before its first byte is produced (output-volume accounting). Short output is charged exactly as before, and the
/// output of a program stays bounded by its step budget (at most two blocks per step).
const PRINT_BYTES_PER_STEP: u64 = 64;

/// The output-volume steps of an argument of `len` bytes: one per started `PRINT_BYTES_PER_STEP` block after the first.
fn output_steps(len: u64) -> u64 {
    len.saturating_sub(1) / PRINT_BYTES_PER_STEP
}

/// A controlled failure from a native implementation, mapped to a [`VmError`](crate::VmError) with
/// `{func, pc}` context by the dispatcher.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NativeFailure {
    /// Writing output failed (e.g. a broken pipe). Already-written bytes are **not** rolled back.
    OutputWrite,
    /// An argument's type is not printable (only `Int`/`Float`/`Bool`/`String` and composites whose
    /// components are all printable are, §9.1 / RFC-0003 C-ALPHA-TYPE-5).
    NotPrintable {
        found: ValTy,
    },
    /// The implementation returned a value whose type violates its declared return contract.
    ReturnContract {
        expected: ValTy,
        found: ValTy,
    },
    /// Formatting a composite value exceeded the depth or total-work limit. Controlled; the
    /// partial output already written is not rolled back.
    FormatLimitExceeded,
    /// A native precharged data-dependent work (e.g. printing an `Error`) beyond the step budget (v6).
    StepBudget,
    /// An argument does not have the native's parameter type (defense in depth; a verified program never does).
    ArgumentContract,
    /// An acquisition native returning a bare handle found the handle table full (resource-limit termination, v6).
    ResourceTableExhausted,
    /// An acquisition native returning a bare handle could not acquire the resource (controlled panic, v6).
    AcquisitionFailed,
    /// An infallible native received a handle whose resource is closed (controlled panic, v6).
    ResourceStale,
    /// A heap operation was refused or failed: an object/byte limit, host storage, or an integrity fault.
    HeapObjectLimit,
    HeapBytes,
    HeapStorage,
    HeapIntegrity,
    /// A keyed collection operation exceeded the key-work limit (format v8).
    KeyWork,
    /// A list index out of range where that is an error (`remove(i)`; format v8).
    IndexOutOfBounds {
        index: i64,
        len: u64,
    },
    /// A collection would exceed the element cap (format v8).
    CollectionLength,
}

impl NativeFailure {
    pub(crate) fn from_heap(e: HeapError) -> NativeFailure {
        match e {
            HeapError::ObjectLimit => NativeFailure::HeapObjectLimit,
            HeapError::ByteLimit => NativeFailure::HeapBytes,
            HeapError::Storage | HeapError::BrandsExhausted => NativeFailure::HeapStorage,
            HeapError::Integrity | HeapError::CountOverflow => NativeFailure::HeapIntegrity,
        }
    }
}

mod collections;
mod ctx;
#[cfg(test)]
pub(crate) use ctx::take_admission_events;
#[cfg(test)]
pub(crate) use ctx::CollKind as CollKindForTest;
pub use ctx::NativeCtx;
/// The scoped-admission builders (tests only).
#[cfg(test)]
pub(crate) mod ctx_admit {
    pub(crate) use super::ctx::{ElemKind, ListAdmission, StrAdmission};
}
pub(crate) use ctx::Out;
pub(crate) use ctx::{BytesSink, ListAdmission, StrAdmission};

/// The deepest result typed construction builds (tests only).
#[cfg(test)]
pub(crate) const fn ctx_build_depth() -> u32 {
    ctx::MAX_BUILD_DEPTH
}
pub(crate) use ctx::{
    map_get_fused, map_get_int_scalar, map_remove_fused, map_remove_fused_inl, opt_payload_of,
    OptPayload, Scalar,
};
#[cfg(test)]
pub(crate) use ctx::{GET_SCALAR, GET_SCALAR_OFF};
/// Test-only: the per-get accounting tally.
#[cfg(test)]
pub(crate) fn ctx_get_tally_take() -> Vec<(bool, u64, u64, u64)> {
    ctx::get_tally_take()
}
pub(crate) use ctx::{
    member as coll_member, set_key_int as coll_set_key_int, Member as CollMember,
};

use pura_natives::{Catalog, HandleType, Native, ValueType};

/// The implementation of a native as a plain function.
type NativeFn = fn(&[Value], &mut NativeCtx<'_>) -> Result<Value, NativeFailure>;

// Structural guarantees of every native implementation (checked at compile time). A native receives its
// arguments as a SHARED borrow of values that are neither `Copy` nor `Clone`, and a context with no path to frames,
// code or the interpreter loop; so it cannot release, move or overwrite a lent argument (it can only `dup`, which counts
// the new reference), and it cannot run program code, push or pop a frame, suspend or re-enter the VM. The leaf lending
// path (`exec.rs`, `host.is_leaf`) relies on these properties; the assertions below make a change that would break them
// fail to compile instead of relying on review.
const _: () = {
    /// Ambiguous exactly when `T: Clone` (two applicable impls), so the use below does not compile if `Value` became
    /// `Clone` (or `Copy`, which implies `Clone`).
    trait ValueMustNotBeClone<A> {
        fn check() {}
    }
    impl<T> ValueMustNotBeClone<()> for T {}
    impl<T: Clone> ValueMustNotBeClone<u8> for T {}
    let _ = <Value as ValueMustNotBeClone<_>>::check;
};
/// The native implementation type is exactly "shared argument slice + context": a change to `&mut [Value]` (which would
/// let a native replace a lent register value) or to a type with interpreter access does not coerce here.
type ExpectedNativeFn = fn(&[Value], &mut NativeCtx<'_>) -> Result<Value, NativeFailure>;
const _: fn(NativeFn) -> ExpectedNativeFn = |f| f;

/// An implementation with captured state (test hosts only).
#[cfg(test)]
type BoxedFn = dyn Fn(&[Value], &mut NativeCtx<'_>) -> Result<Value, NativeFailure>;

/// What runs when a native is called.
enum Impl {
    /// A plain function.
    Function(NativeFn),
    /// A collection member: the context-free implementation `ctx::member`, which the VM may also call directly
    /// (load-time specialization of the typed native call). One implementation, whoever calls it.
    Member(ctx::Member),
    /// A kernel injected by the host (`crate::kernel`), resolved when the host was built, and the native it implements
    /// (whose declared parameter types its arguments are checked against before it runs).
    Kernel(crate::kernel::KernelFn, Native),
    /// A function with captured state (test hosts only).
    #[cfg(test)]
    Boxed(Box<BoxedFn>),
}

/// A catalog native returning `Option` whose result a load-time fusion may consume without building it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum OptNative {
    /// `m.get(k)`.
    MapGet,
    /// `m.remove(k)`.
    MapRemove,
}

/// The implementation the catalog binding gives a native: a plain function, a collection member, or a kernel the host
/// injects (the natives of a group provided by kernels).
#[derive(Clone, Copy)]
enum Binding {
    Function(NativeFn),
    Leaf(leaf_entries::LeafEntry),
    Member(ctx::Member),
    Kernel,
}

/// The implementation of every native of the catalog. This `match` is the only place where a native is bound to
/// code: it is exhaustive, so a native without an implementation does not compile, and each binding is one line.
const fn implementation(native: Native) -> Binding {
    use ctx::Member as M;
    match native {
        Native::Print => Binding::Function(print_native),
        Native::Error => Binding::Leaf(leaf_entries::ERROR),
        Native::ErrorMessage => Binding::Leaf(leaf_entries::ERRORMESSAGE),
        Native::ErrorSecondaryCount => Binding::Leaf(leaf_entries::ERRORSECONDARYCOUNT),
        Native::ErrorSecondary => Binding::Leaf(leaf_entries::ERRORSECONDARY),
        Native::ErrorOmittedCount => Binding::Leaf(leaf_entries::ERROROMITTEDCOUNT),
        Native::TestOpen => Binding::Function(test_open),
        Native::TestOpenOpt => Binding::Function(test_open_opt),
        Native::TestOpenRaw => Binding::Function(test_open_raw),
        Native::TestWrite => Binding::Function(test_write),
        Native::TestClose => Binding::Function(test_close),
        Native::TestLock => Binding::Function(test_lock),
        Native::TestUnlock => Binding::Function(test_unlock),
        Native::TestLockOpt => Binding::Function(test_lock_opt),
        Native::TestTouch => Binding::Function(test_touch),
        Native::TestSplit => Binding::Leaf(leaf_entries::TESTSPLIT),
        Native::TestLookup => Binding::Leaf(leaf_entries::TESTLOOKUP),
        Native::TestHalf => Binding::Leaf(leaf_entries::TESTHALF),
        Native::TestGlob => Binding::Leaf(leaf_entries::TESTGLOB),
        Native::TestPathOf => Binding::Leaf(leaf_entries::TESTPATHOF),
        Native::TestPathText => Binding::Leaf(leaf_entries::TESTPATHTEXT),
        Native::TestTagOf => Binding::Leaf(leaf_entries::TESTTAGOF),
        Native::TestTagText => Binding::Leaf(leaf_entries::TESTTAGTEXT),
        Native::TestKernelUpper | Native::TestBlobPack | Native::TestBlobUnpack => Binding::Kernel,
        Native::ListPush => Binding::Member(M::ListPush),
        Native::ListRemove => Binding::Leaf(leaf_entries::LISTREMOVE),
        Native::ListGet => Binding::Leaf(leaf_entries::LISTGET),
        Native::ListIsEmpty => Binding::Member(M::ListIsEmpty),
        Native::ListClear => Binding::Leaf(leaf_entries::LISTCLEAR),
        Native::ListClone => Binding::Leaf(leaf_entries::LISTCLONE),
        Native::MapGet => Binding::Leaf(leaf_entries::MAPGET),
        Native::MapInsert => Binding::Leaf(leaf_entries::MAPINSERT),
        Native::MapRemove => Binding::Leaf(leaf_entries::MAPREMOVE),
        Native::MapContainsKey => Binding::Member(M::MapContainsKey),
        Native::MapIsEmpty => Binding::Member(M::MapIsEmpty),
        Native::MapClear => Binding::Leaf(leaf_entries::MAPCLEAR),
        Native::MapClone => Binding::Leaf(leaf_entries::MAPCLONE),
        Native::SetInsert => Binding::Member(M::SetInsert),
        Native::SetRemove => Binding::Member(M::SetRemove),
        Native::SetContains => Binding::Member(M::SetContains),
        Native::SetFrom => Binding::Leaf(leaf_entries::SETFROM),
        Native::SetIsEmpty => Binding::Member(M::SetIsEmpty),
        Native::SetClear => Binding::Leaf(leaf_entries::SETCLEAR),
        Native::SetClone => Binding::Leaf(leaf_entries::SETCLONE),
    }
}

// A member is bound to the native it implements and to no other: for every member `m`, the native `m.native()` is
// bound to `m`; and a native bound to a member is that member's native. So binding a native to another member (even
// one of the same signature) does not compile, and no member is bound twice.
const _: () = {
    let mut c = 0u8;
    while c < ctx::Member::COUNT {
        let Some(m) = ctx::Member::from_code(c) else {
            panic!("a member code below COUNT has no member");
        };
        match implementation(m.native()) {
            Binding::Member(bound) => assert!(bound as u8 == m as u8),
            Binding::Function(_) | Binding::Leaf(_) | Binding::Kernel => {
                panic!("a member's native is not bound to the member")
            }
        }
        c += 1;
    }
    let mut i = 0;
    while i < Native::COUNT {
        if let Binding::Member(m) = implementation(Native::ALL[i]) {
            assert!(m.native() as u16 == Native::ALL[i] as u16);
        }
        i += 1;
    }
};

// A native is classified `Leaf` in the catalog exactly when its implementation receives only the leaf
// capability (`Binding::Leaf`) or is a context-free member. Checked at compile time over the whole catalog, so a
// reclassification without the matching binding, or a leaf bound to the general context, does not compile.
const _: () = {
    let mut i = 0;
    while i < Native::COUNT {
        let leaf_class = matches!(Native::ALL[i].class(), pura_natives::Class::Leaf);
        let leaf_binding = matches!(
            implementation(Native::ALL[i]),
            Binding::Leaf(_) | Binding::Member(_) | Binding::Kernel
        );
        assert!(
            leaf_class == leaf_binding,
            "catalog class Leaf <=> leaf-capability binding"
        );
        // A native is bound to an injected kernel exactly when its group is provided by kernels.
        let kernel_group = matches!(
            Native::ALL[i].def().group.provider(),
            pura_natives::Provider::Kernel
        );
        assert!(
            kernel_group == matches!(implementation(Native::ALL[i]), Binding::Kernel),
            "kernel provider <=> kernel binding"
        );
        i += 1;
    }
};

/// One native of a host: its name (for diagnostics only — never used for dispatch) and its implementation. Its
/// contract is the host registry's entry of the same index.
struct NativeEntry {
    name: &'static str,
    func: Impl,
    /// The catalog native whose `Option` result a load-time fusion may consume without building it (`None` for every
    /// other native and for every entry not bound by the catalog).
    opt: Option<OptNative>,
    /// What the native may do while it runs (from the catalog; a native added outside a catalog is unclassified).
    class: pura_natives::Class,
}

/// The runtime table of native implementations, indexed by `NativeIdx` exactly like the verifier's
/// [`NativeRegistry`].
///
/// A host is built from a native [`Catalog`] and from nothing else: its entries are the catalog's natives in index
/// order, each bound by [`implementation`], and its registry is the catalog's. The registry is built once, when the
/// host is built, and is the one a module run on this host must have been verified against.
pub struct NativeHost {
    catalog: Catalog,
    entries: Vec<NativeEntry>,
    /// The contracts of `entries`, by index, and the handle types: built once with the host.
    registry: NativeRegistry,
}

impl Default for NativeHost {
    fn default() -> Self {
        Self::kernel_free(KernelFree::EMPTY)
    }
}

/// A catalog that needs no kernels, proven when the program is compiled: the catalogs of the fixed hosts below.
#[derive(Clone, Copy)]
struct KernelFree(Catalog);

impl KernelFree {
    /// `catalog`, which must need no kernels (a constant assertion when used in a constant).
    const fn new(catalog: Catalog) -> KernelFree {
        assert!(
            !catalog.needs_kernels(),
            "a fixed host's catalog needs no kernels"
        );
        KernelFree(catalog)
    }
    const EMPTY: KernelFree = KernelFree::new(Catalog::EMPTY);
    const PRINT: KernelFree = KernelFree::new(Catalog::PRINT);
    const STANDARD: KernelFree = KernelFree::new(Catalog::STANDARD);
    const CONFORMANCE: KernelFree = KernelFree::new(Catalog::CONFORMANCE);
}

impl std::fmt::Debug for NativeHost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NativeHost")
            .field(
                "natives",
                &self.entries.iter().map(|e| e.name).collect::<Vec<_>>(),
            )
            .finish()
    }
}

impl NativeHost {
    /// The host of `catalog`: one entry per native of the catalog, at the native's index, bound to its
    /// implementation; the registry is the catalog's. A catalog with kernel natives needs injected kernels: see
    /// [`with_services`](NativeHost::with_services).
    ///
    /// # Errors
    /// [`HostError::NoKernels`](crate::kernel::HostError::NoKernels) when the catalog has natives provided by kernels
    /// ([`Catalog::needs_kernels`]); no host is built.
    pub fn of_catalog(catalog: Catalog) -> Result<Self, crate::kernel::HostError> {
        Self::build(catalog, None)
    }

    /// The host of a catalog proven to need no kernels.
    fn kernel_free(catalog: KernelFree) -> Self {
        match Self::build(catalog.0, None) {
            Ok(h) => h,
            // Unreachable: `build` refuses only a kernel native of the catalog, and `KernelFree` has none (asserted
            // when the constant was evaluated).
            Err(e) => unreachable!("{e}"),
        }
    }

    /// The host of `catalog` with the services the host injects: each kernel native of the catalog is bound to the
    /// implementation the injected kernel set gives for it. Every kernel native is resolved here, once.
    ///
    /// # Errors
    /// The catalog has kernel natives and no kernel set was injected, or the set does not provide one of them: the
    /// host is refused, before any module is verified or run.
    pub fn with_services(
        catalog: Catalog,
        services: crate::kernel::HostServices<'_>,
    ) -> Result<Self, crate::kernel::HostError> {
        match services.kernels {
            Some(k) => Self::build(catalog, Some(&|n| k.kernel(n))),
            None => Self::build(catalog, None),
        }
    }

    /// The host of `catalog`, kernel natives bound by `kernel` (`None`: no kernel set was injected).
    fn build(
        catalog: Catalog,
        kernel: Option<&dyn Fn(Native) -> Option<crate::kernel::KernelFn>>,
    ) -> Result<Self, crate::kernel::HostError> {
        let mut entries = Vec::with_capacity(catalog.len());
        for native in catalog.natives() {
            let func = match implementation(native) {
                Binding::Function(f) => Impl::Function(f),
                Binding::Leaf(f) => Impl::Function(f.entry()),
                Binding::Member(m) => Impl::Member(m),
                Binding::Kernel => match kernel.map(|k| k(native)) {
                    Some(Some(k)) => Impl::Kernel(k, native),
                    Some(None) => {
                        return Err(crate::kernel::HostError::KernelMissing {
                            native: native.name(),
                        })
                    }
                    None => {
                        return Err(crate::kernel::HostError::NoKernels {
                            native: native.name(),
                        })
                    }
                },
            };
            entries.push(NativeEntry {
                name: native.name(),
                func,
                opt: match native {
                    Native::MapGet => Some(OptNative::MapGet),
                    Native::MapRemove => Some(OptNative::MapRemove),
                    _ => None,
                },
                class: native.class(),
            });
        }
        Ok(NativeHost {
            catalog,
            entries,
            registry: NativeRegistry::of_catalog(catalog),
        })
    }

    /// An empty host (for modules that call no natives).
    #[must_use]
    pub fn new() -> Self {
        Self::kernel_free(KernelFree::EMPTY)
    }

    /// The M0 host: `print` at index 0 only.
    #[must_use]
    pub fn with_print() -> Self {
        Self::kernel_free(KernelFree::PRINT)
    }

    /// The standard host of the language (v6): `print`, then the `Error` natives.
    #[must_use]
    pub fn standard() -> Self {
        Self::kernel_free(KernelFree::STANDARD)
    }

    /// The conformance host (v6): the standard host plus the **test-only** resource catalog used by the conformance
    /// suite to exercise cleanup and handles — handle type 0 `TestFile` (fallible disposer `test_close`) and handle
    /// type 1 `TestLock` (infallible disposer `test_unlock`). It is not reachable from `pura run`; it is not a standard
    /// library. Resource behavior is scripted by the resource name: a name containing `fail-open`, `fail-write` or
    /// `fail-close` makes that operation fail. Every effective operation writes one line to the output.
    #[must_use]
    pub fn conformance() -> Self {
        Self::kernel_free(KernelFree::CONFORMANCE)
    }

    /// The host of this host's catalog followed by the generic collection natives (format v8): the members of
    /// `List`, `Map` and `Set` that are not instructions. They follow the catalog's other natives, so existing native
    /// indices are unchanged. A host that already has them is returned as it is.
    ///
    /// # Panics
    /// In a test host that was extended beyond its catalog (the extension would not survive).
    #[must_use]
    pub fn with_collections(self) -> Self {
        assert!(
            self.entries.len() == self.catalog.len(),
            "a host extended beyond its catalog cannot change catalog"
        );
        if self.catalog == self.catalog.with_collections() {
            return self;
        }
        // The kernels this host was built with stay bound to the same natives.
        let kernels: Vec<(Native, crate::kernel::KernelFn)> = self
            .catalog
            .natives()
            .zip(&self.entries)
            .filter_map(|(n, e)| match e.func {
                Impl::Kernel(k, _) => Some((n, k)),
                _ => None,
            })
            .collect();
        let lookup = |n: Native| kernels.iter().find(|(m, _)| *m == n).map(|(_, k)| *k);
        match Self::build(self.catalog.with_collections(), Some(&lookup)) {
            Ok(h) => h,
            // Unreachable: every kernel native of the extended catalog is one of this host's.
            Err(e) => panic!("{e}"),
        }
    }

    /// The catalog this host was built from.
    #[must_use]
    pub fn catalog(&self) -> Catalog {
        self.catalog
    }

    /// Appends a native (contract + implementation) after the catalog's natives: test hosts only.
    #[cfg(test)]
    pub(crate) fn push(
        &mut self,
        name: &'static str,
        sig: NativeSig,
        func: impl Fn(&[Value], &mut NativeCtx<'_>) -> Result<Value, NativeFailure> + 'static,
    ) -> usize {
        self.entries.push(NativeEntry {
            name,
            func: Impl::Boxed(Box::new(func)),
            opt: None,
            class: pura_natives::Class::Unclassified,
        });
        let i = self
            .registry
            .push_named(pura_bytecode::ContractId::new(name, 1), sig);
        assert_eq!(i, self.entries.len() - 1);
        i
    }

    /// Replaces the implementation of native `idx`, keeping its contract and identity (so a module verified against
    /// the catalog still runs on this host): test hosts only, to exercise what the VM does with a native that does not
    /// conform to its contract.
    #[cfg(test)]
    pub(crate) fn replace_impl(
        &mut self,
        idx: usize,
        func: impl Fn(&[Value], &mut NativeCtx<'_>) -> Result<Value, NativeFailure> + 'static,
    ) {
        let e = self.entries.get_mut(idx).expect("a native of the host");
        e.func = Impl::Boxed(Box::new(func));
        // A replaced implementation is not the catalog's leaf: it receives the general context.
        e.class = pura_natives::Class::Unclassified;
    }

    /// Appends a generic native with a parametric signature after the catalog's natives: test hosts only.
    #[cfg(test)]
    pub(crate) fn push_param(
        &mut self,
        name: &'static str,
        param_sig: pura_bytecode::ParamSig,
        func: impl Fn(&[Value], &mut NativeCtx<'_>) -> Result<Value, NativeFailure> + 'static,
    ) -> usize {
        self.entries.push(NativeEntry {
            name,
            func: Impl::Boxed(Box::new(func)),
            opt: None,
            class: pura_natives::Class::Unclassified,
        });
        let i = self
            .registry
            .push_generic_named(pura_bytecode::ContractId::new(name, 1), param_sig);
        assert_eq!(i, self.entries.len() - 1);
        i
    }

    /// Declares the fixed parameter types of the natives named in `table`: test hosts only.
    ///
    /// # Panics
    /// If a name is not a native of the host.
    #[cfg(test)]
    pub(crate) fn declare_params(&mut self, table: &[(&str, &[ValTy])]) {
        for (name, ps) in table {
            let i = self
                .entries
                .iter()
                .position(|e| e.name == *name)
                .unwrap_or_else(|| panic!("no native named {name}"));
            assert!(self.registry.set_param_types(i, ps.to_vec()));
        }
    }

    /// Makes native `disposer` the disposer of handle type `id`: test hosts only.
    #[cfg(test)]
    pub(crate) fn set_disposer(&mut self, id: u16, disposer: usize) {
        let disposer = u32::try_from(disposer).expect("a native index");
        assert!(self.registry.set_handle_disposer(id, disposer));
    }

    /// The catalog's handle-type contract `id` (its disposer native and fallibility), if declared.
    #[must_use]
    pub fn handle_type(&self, id: u16) -> Option<HandleTypeSig> {
        self.registry.handle_type(id).copied()
    }

    /// Whether native `idx` is the disposer of some handle type (the VM then releases the handle's slot itself before
    /// calling it).
    #[must_use]
    pub fn is_disposer(&self, idx: u32) -> bool {
        self.registry
            .handle_types()
            .iter()
            .any(|h| h.disposer == idx)
    }

    /// The name of native `idx` (diagnostics only).
    #[must_use]
    pub fn name(&self, idx: usize) -> Option<&'static str> {
        self.entries.get(idx).map(|e| e.name)
    }

    /// A copy of the [`NativeRegistry`] (contracts) to verify a module against. See
    /// [`registry_ref`](NativeHost::registry_ref), which does not copy.
    #[must_use]
    pub fn registry(&self) -> NativeRegistry {
        self.registry.clone()
    }

    /// The [`NativeRegistry`] (contracts) to verify a module against — the single source shared with the verifier, so
    /// the executed implementation and the verified contract cannot diverge. Built once with the host.
    #[must_use]
    pub fn registry_ref(&self) -> &NativeRegistry {
        &self.registry
    }

    /// Whether `verified` is the registry a module must have been verified against to run on this host: this
    /// host's own registry (the same object), or one equal to it identity by identity and contract by contract (a host
    /// whose natives are other operations with the same signatures does not have the registry).
    #[must_use]
    pub fn has_registry(&self, verified: &NativeRegistry) -> bool {
        std::ptr::eq(&self.registry, verified) || self.registry == *verified
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Whether native `idx` is a leaf by contract: it runs to completion inside its call, never runs program code,
    /// never pushes or pops a frame, never suspends and never re-enters the VM. Only such a native may be handed
    /// values moved out of the caller's registers; an unknown index is not a leaf.
    pub(crate) fn is_leaf(&self, idx: u32) -> bool {
        self.entries
            .get(idx as usize)
            .is_some_and(|e| e.class == pura_natives::Class::Leaf)
    }

    /// Declares the test native `idx` (added with `push`/`push_param`) a leaf.
    #[cfg(test)]
    pub(crate) fn declare_leaf_for_test(&mut self, idx: usize) {
        self.entries[idx].class = pura_natives::Class::Leaf;
    }

    /// The catalog native `idx` is, when it is one whose `Option` result the load-time match fusion may consume
    /// without building it (`exec::opt_match`), bound to its catalog implementation.
    pub(crate) fn opt_native(&self, idx: u32) -> Option<OptNative> {
        let e = self.entries.get(idx as usize)?;
        match e.func {
            Impl::Function(_) => e.opt,
            _ => None,
        }
    }

    /// The collection member native `idx` implements, if it is one the VM may call directly.
    pub(crate) fn member_of(&self, idx: u32) -> Option<ctx::Member> {
        match self.entries.get(idx as usize)?.func {
            Impl::Member(m) => Some(m),
            _ => None,
        }
    }

    /// Dispatches a native by index, **enforcing its return contract**: the value the Rust
    /// implementation returns must have the type declared in its `NativeSig`, otherwise a controlled
    /// `ReturnContract` failure — registry equality alone does not prove the implementation conforms.
    /// `None` if the index has no implementation (the caller turns this into a controlled error —
    /// never a silent success).
    pub(crate) fn call(
        &self,
        idx: usize,
        args: &[Value],
        ctx: &mut NativeCtx<'_>,
    ) -> Option<Result<Value, NativeFailure>> {
        self.entries.get(idx).map(|e| {
            // The expected return type is the context's private declared type: a native cannot change what it is
            // checked against (the context's fields that wrap and this check depend on are private).
            let expected = ctx.declared_ret();
            let v = match &e.func {
                Impl::Function(f) => f(args, ctx)?,
                Impl::Member(m) => call_member(*m, args, ctx)?,
                Impl::Kernel(k, n) => crate::kernel::invoke(*k, *n, self.catalog, args, ctx)?,
                #[cfg(test)]
                Impl::Boxed(f) => f(args, ctx)?,
            };
            // The return contract is the native's declared return type resolved for this module (v6); every heap
            // object a native returns was built by a typed constructor, so its type identity is frozen (O(1) check).
            match v.ty(ctx.view()) {
                Ok(t) if ctx.conforms(t, expected) => Ok(v),
                Ok(found) => {
                    ctx.discard(v);
                    Err(NativeFailure::ReturnContract { expected, found })
                }
                Err(_) => {
                    ctx.discard(v);
                    Err(NativeFailure::HeapIntegrity)
                }
            }
        })
    }
}

/// The general call of collection member `m`: its receiver, and its second argument when it has one.
fn call_member(m: ctx::Member, a: &[Value], c: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    let recv = a.first().ok_or(NativeFailure::ArgumentContract)?;
    let unit = Value::Unit;
    let second = if m.arity() == 2 {
        a.get(1).ok_or(NativeFailure::ArgumentContract)?
    } else {
        &unit
    };
    c.member(m, recv, second)
}

/// The id of a handle type in the conformance catalog (the catalog that has the resource natives below).
const fn conformance_handle_id(h: HandleType) -> u16 {
    match Catalog::CONFORMANCE.handle_id(h) {
        Some(id) => id,
        None => panic!("the conformance catalog has the handle types of its resource natives"),
    }
}
const TEST_FILE: u16 = conformance_handle_id(HandleType::TestFile);
const TEST_LOCK: u16 = conformance_handle_id(HandleType::TestLock);

/// `print` with output accounting. Under a finite step policy every argument charges its output volume beyond the first
/// `PRINT_BYTES_PER_STEP` bytes (see [`output_steps`]) and the weight of each `Error` it contains, each charge made
/// before the corresponding text is produced, so the total output of a program is bounded by its step budget. Under ordinary
/// execution nothing is charged: the formatted text of each argument is bounded by `MAX_PRINT_WORK` (values visited),
/// `MAX_PRINT_DEPTH` and `MAX_PRINT_BYTES` (rendered bytes), and the total output of a program is an unbounded stream.
fn print_native(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    // The weight of every `Error` met, top-level or nested, is charged as steps before its argument is written.
    let (type_defs, instances, out, mut steps, heap) = ctx.print_parts();
    print_args(args, heap, type_defs, instances, out, |w| steps.charge(w))
}

fn arg_str(args: &[Value], i: usize, heap: &Heap) -> Result<Rc<str>, NativeFailure> {
    args.get(i)
        .and_then(|v| v.as_str(heap))
        .cloned()
        .ok_or(NativeFailure::ArgumentContract)
}

fn arg_error(args: &[Value], i: usize, heap: &Heap) -> Result<Rc<ErrorObj>, NativeFailure> {
    match args.get(i) {
        Some(Value::Obj(h)) => match heap.get(h) {
            Ok(HObj::Error(e)) => Ok(Rc::clone(e)),
            _ => Err(NativeFailure::ArgumentContract),
        },
        _ => Err(NativeFailure::ArgumentContract),
    }
}

fn arg_handle(args: &[Value], i: usize, ty: u16) -> Result<Handle, NativeFailure> {
    match args.get(i) {
        Some(Value::Handle(h)) if h.ty == ty => Ok(*h),
        _ => Err(NativeFailure::ArgumentContract),
    }
}

fn int_of(n: u64) -> Value {
    Value::Int(i64::try_from(n).unwrap_or(i64::MAX))
}

/// `error(message: String) -> Error`.
fn error_new(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    let msg = arg_str(args, 0, ctx.view())?;
    ctx.new_error_obj(Rc::new(ErrorObj::new(msg)))
}

// ---- test-only natives of composite signatures (conformance catalog; not a standard library) ----------------------

/// The number of parts of `s` split at `sep` (one more than the separators).
fn part_count(s: &str, sep: char) -> u64 {
    1 + s.matches(sep).count() as u64
}

/// `test_split(s: String) -> List<String>`: the comma-separated parts of `s`. The result's size follows the input, so
/// it is built through a list admission against the declared `List<String>`: the list (one element per part, counted
/// first and charged as work) is admitted before any part exists, and each part is admitted before it is copied.
fn test_split(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    let s = arg_str(args, 0, ctx.view())?;
    let want = ctx.declared_ret();
    let mut list = ctx.admit_list(want, None, part_count(&s, ','), s.len() as u64)?;
    for part in s.split(',') {
        list.push_str(part)?;
    }
    list.finish()
}

/// `test_lookup(text: String, key: String) -> Result<Option<String>, Error>`: in a `k=v;k=v` text, `Ok(Some(v))` for
/// the first entry of `key`, `Ok(None)` when there is none, and `Err(error)` when the text contains `fail` (an expected
/// failure), built by typed construction against the declared nested type.
fn test_lookup(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    use ctx::Out;
    let text = arg_str(args, 0, ctx.view())?;
    let key = arg_str(args, 1, ctx.view())?;
    let out = if text.contains("fail") {
        Out::Err(Box::new(Out::Error("lookup failed")))
    } else {
        let found = text
            .split(';')
            .filter_map(|e| e.split_once('='))
            .find(|(k, _)| *k == &*key)
            .map(|(_, v)| Out::Some(Box::new(Out::Str(v))));
        Out::Ok(Box::new(found.unwrap_or(Out::None)))
    };
    ctx.build(out)
}

/// The id of a value type in the conformance catalog (the catalog that has the shape natives below). Every catalog that
/// has these natives numbers the type the same way; a mismatch would be refused by the return check, never accepted.
const fn conformance_value_type(v: ValueType) -> OpaqueTy {
    match OpaqueTy::in_catalog(Catalog::CONFORMANCE, v) {
        Some(t) => t,
        None => panic!("the conformance catalog has the value types of its shape natives"),
    }
}
const TEST_PATH: OpaqueTy = conformance_value_type(ValueType::TestPath);
const TEST_TAG: OpaqueTy = conformance_value_type(ValueType::TestTag);

/// The text of an opaque value argument of value type `ty` (any other value is an argument-contract failure).
fn arg_opaque_text(
    args: &[Value],
    i: usize,
    ty: OpaqueTy,
    heap: &Heap,
) -> Result<Rc<str>, NativeFailure> {
    match args.get(i) {
        Some(Value::Obj(h)) => match heap.get(h) {
            Ok(HObj::Opaque {
                ty: t,
                payload: OpaquePayload::Text(s),
            }) if *t == ty => Ok(Rc::clone(s)),
            _ => Err(NativeFailure::ArgumentContract),
        },
        _ => Err(NativeFailure::ArgumentContract),
    }
}

/// `test_glob(text: String) -> Result<List<TestPath>, Error>`: the comma-separated paths of `text` as opaque
/// `TestPath` values, or `Err(error)` when `text` is empty. The list follows the input, so it is built through a list
/// admission against the declared `Ok` payload type (each path admitted before it is copied), then wrapped in `Ok`.
fn test_glob(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    use ctx::Out;
    let text = arg_str(args, 0, ctx.view())?;
    if text.is_empty() {
        return ctx.build(Out::Err(Box::new(Out::Error("empty glob"))));
    }
    let Some(want) = ctx.declared_payload(pura_bytecode::Intrinsic::Result, 0) else {
        return Err(NativeFailure::ReturnContract {
            expected: ctx.declared_ret(),
            found: ValTy::CollKind(pura_bytecode::CollCtor::List),
        });
    };
    let mut list = ctx.admit_list(
        want,
        Some(TEST_PATH),
        part_count(&text, ','),
        text.len() as u64,
    )?;
    for part in text.split(',') {
        list.push_opaque_text(TEST_PATH, part)?;
    }
    let paths = list.finish()?;
    ctx.wrap(0, Some(paths))
}

/// `test_path(text: String) -> TestPath`: an opaque value through the ordinary native call.
fn test_path_of(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    let text = arg_str(args, 0, ctx.view())?;
    ctx.new_opaque(TEST_PATH, OpaquePayload::Text(text))
}

/// `test_path_text(p: TestPath) -> String`: the text of a path.
fn test_path_text(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    let text = arg_opaque_text(args, 0, TEST_PATH, ctx.view())?;
    ctx.new_str(text)
}

/// `test_tag(text: String) -> TestTag`: a value of an opaque type without capabilities.
fn test_tag_of(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    let text = arg_str(args, 0, ctx.view())?;
    ctx.new_opaque(TEST_TAG, OpaquePayload::Text(text))
}

/// `TestTag.text(t: TestTag) -> String`: a member of an opaque value type (in the member table; not reachable from
/// source).
fn test_tag_text(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    let text = arg_opaque_text(args, 0, TEST_TAG, ctx.view())?;
    ctx.new_str(text)
}

/// `test_half(x: Float) -> Float`: a `Float` leaf through the ordinary native call.
fn test_half(args: &[Value], _ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    match args.first() {
        Some(Value::Float(x)) => Ok(Value::Float(x / 2.0)),
        _ => Err(NativeFailure::ArgumentContract),
    }
}

/// `error_message(e: Error) -> String`.
fn error_message(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    let m = Rc::clone(arg_error(args, 0, ctx.view())?.message());
    ctx.new_str(m)
}

/// `error_secondary_count(e: Error) -> Int` (stored secondaries).
fn error_secondary_count(
    args: &[Value],
    ctx: &mut ctx::LeafCtx<'_, '_>,
) -> Result<Value, NativeFailure> {
    Ok(int_of(
        arg_error(args, 0, ctx.view())?.secondaries().len() as u64
    ))
}

/// `error_omitted_count(e: Error) -> Int` (secondaries not stored because of a limit, at this node).
fn error_omitted_count(
    args: &[Value],
    ctx: &mut ctx::LeafCtx<'_, '_>,
) -> Result<Value, NativeFailure> {
    Ok(int_of(u64::from(arg_error(args, 0, ctx.view())?.omitted())))
}

/// `error_secondary(e: Error, i: Int) -> Option<Error>`: `Some` of the `i`-th stored secondary, `None` out of range.
fn error_secondary(args: &[Value], ctx: &mut ctx::LeafCtx<'_, '_>) -> Result<Value, NativeFailure> {
    let e = arg_error(args, 0, ctx.view())?;
    let Some(Value::Int(i)) = args.get(1) else {
        return Err(NativeFailure::ArgumentContract);
    };
    match usize::try_from(*i)
        .ok()
        .and_then(|i| e.secondaries().get(i))
    {
        Some(s) => {
            let v = ctx.new_error_obj(Rc::clone(s))?;
            ctx.wrap(1, Some(v))
        }
        None => ctx.wrap(0, None),
    }
}

/// The host state of a conformance test resource: its name (for the scripted behavior and the output lines).
struct TestResource {
    name: Rc<str>,
}

fn write_line(ctx: &mut NativeCtx<'_>, line: &str) -> Result<(), NativeFailure> {
    let out = ctx.out();
    out.write_all(line.as_bytes())
        .and_then(|()| out.write_all(b"\n"))
        .map_err(|_| NativeFailure::OutputWrite)
}

/// The shared acquisition protocol: reserve a slot first (no host effect); then acquire; on failure roll the
/// reservation back; on success occupy the slot and issue the handle. `Err(None)` = table exhausted; `Err(Some(m))` =
/// acquisition failed with message `m`.
fn acquire(
    ctx: &mut NativeCtx<'_>,
    ty: u16,
    name: &Rc<str>,
    verb: &str,
) -> Result<Result<Handle, Option<String>>, NativeFailure> {
    let r = match ctx.handle_reserve() {
        Ok(r) => r,
        Err(_) => return Ok(Err(None)),
    };
    if name.contains("fail-open") {
        ctx.handle_rollback(r);
        return Ok(Err(Some(format!("cannot open {name}"))));
    }
    // The acquisition's observable effect (its output line) happens before the slot is occupied: a failed write
    // rolls the reservation back, so no slot is ever occupied without its handle being issued.
    if let Err(e) = write_line(ctx, &format!("{verb} {name}")) {
        ctx.handle_rollback(r);
        return Err(e);
    }
    let h = ctx.handle_occupy(
        r,
        ty,
        Box::new(TestResource {
            name: Rc::clone(name),
        }),
    );
    Ok(Ok(h))
}

/// `test_open(name: String) -> Result<TestFile, Error>`.
fn test_open(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    let name = arg_str(args, 0, ctx.view())?;
    match acquire(ctx, TEST_FILE, &name, "open")? {
        Ok(h) => ctx.wrap(0, Some(Value::Handle(h))),
        Err(None) => {
            let e = ctx.new_error("resource table is full")?;
            ctx.wrap(1, Some(e))
        }
        Err(Some(m)) => {
            let e = ctx.new_error(&m)?;
            ctx.wrap(1, Some(e))
        }
    }
}

/// `test_open_opt(name: String) -> Option<TestFile>`.
fn test_open_opt(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    let name = arg_str(args, 0, ctx.view())?;
    match acquire(ctx, TEST_FILE, &name, "open")? {
        Ok(h) => ctx.wrap(1, Some(Value::Handle(h))),
        Err(_) => ctx.wrap(0, None),
    }
}

/// `test_open_raw(name: String) -> TestFile`: exhaustion is a resource-limit termination, failure a controlled panic.
fn test_open_raw(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    let name = arg_str(args, 0, ctx.view())?;
    match acquire(ctx, TEST_FILE, &name, "open")? {
        Ok(h) => Ok(Value::Handle(h)),
        Err(None) => Err(NativeFailure::ResourceTableExhausted),
        Err(Some(_)) => Err(NativeFailure::AcquisitionFailed),
    }
}

/// `test_write(f: TestFile, text: String) -> Result<Unit, Error>`: a stale handle is `Err("resource is closed")`.
fn test_write(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    let h = arg_handle(args, 0, TEST_FILE)?;
    let text = arg_str(args, 1, ctx.view())?;
    let name = match ctx.handle_state(h) {
        Ok(state) => match state.downcast_ref::<TestResource>() {
            Some(r) => Rc::clone(&r.name),
            None => return Err(NativeFailure::ArgumentContract),
        },
        Err(HandleFault::Stale | HandleFault::Exhausted) => {
            let e = ctx.new_error("resource is closed")?;
            return ctx.wrap(1, Some(e));
        }
    };
    if name.contains("fail-write") {
        let e = ctx.new_error(&format!("write failed: {name}"))?;
        return ctx.wrap(1, Some(e));
    }
    write_line(ctx, &format!("write {name}: {text}"))?;
    ctx.wrap(0, Some(Value::Unit))
}

/// `test_close(f: TestFile) -> Result<Unit, Error>` — the fallible disposer. The slot is invalidated before the host
/// release; a stale handle is `Ok(())` and does nothing (at-most-once effective disposal).
fn test_close(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    arg_handle(args, 0, TEST_FILE)?;
    let Some(state) = ctx.take_disposing() else {
        return ctx.wrap(0, Some(Value::Unit));
    };
    let name = state
        .downcast_ref::<TestResource>()
        .map(|r| Rc::clone(&r.name))
        .ok_or(NativeFailure::ArgumentContract)?;
    write_line(ctx, &format!("close {name}"))?;
    if name.contains("fail-close") {
        let e = ctx.new_error(&format!("close failed: {name}"))?;
        return ctx.wrap(1, Some(e));
    }
    ctx.wrap(0, Some(Value::Unit))
}

/// `test_lock(name: String) -> TestLock`.
fn test_lock(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    let name = arg_str(args, 0, ctx.view())?;
    match acquire(ctx, TEST_LOCK, &name, "lock")? {
        Ok(h) => Ok(Value::Handle(h)),
        Err(None) => Err(NativeFailure::ResourceTableExhausted),
        Err(Some(_)) => Err(NativeFailure::AcquisitionFailed),
    }
}

/// `test_lock_opt(name: String) -> Option<TestLock>`: `None` when the table is full or the acquisition fails.
fn test_lock_opt(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    let name = arg_str(args, 0, ctx.view())?;
    match acquire(ctx, TEST_LOCK, &name, "lock")? {
        Ok(h) => ctx.wrap(1, Some(Value::Handle(h))),
        Err(_) => ctx.wrap(0, None),
    }
}

/// `test_touch(l: TestLock) -> Unit`: an infallible use of a resource; a stale handle is a controlled panic
/// (`ResourceStale`).
fn test_touch(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    let h = arg_handle(args, 0, TEST_LOCK)?;
    let name = match ctx.handle_state(h) {
        Ok(state) => state
            .downcast_ref::<TestResource>()
            .map(|r| Rc::clone(&r.name))
            .ok_or(NativeFailure::ArgumentContract)?,
        Err(_) => return Err(NativeFailure::ResourceStale),
    };
    write_line(ctx, &format!("touch {name}"))?;
    Ok(Value::Unit)
}

/// `test_unlock(l: TestLock) -> Unit` — the infallible disposer; a stale handle does nothing.
fn test_unlock(args: &[Value], ctx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
    arg_handle(args, 0, TEST_LOCK)?;
    if let Some(state) = ctx.take_disposing() {
        if let Some(r) = state.downcast_ref::<TestResource>() {
            let name = Rc::clone(&r.name);
            write_line(ctx, &format!("unlock {name}"))?;
        }
    }
    Ok(Value::Unit)
}

/// `print(...)` per MILESTONE_0 §9.1: zero or more printable arguments (`Int`/`Float`/`Bool`/
/// `String`), separated by a single space, terminated by a newline; `print()` writes an empty line.
/// Deterministic, locale-independent formatting; returns `Unit`. A write failure is a controlled
/// `NativeFailure::OutputWrite` (no uncontrolled Rust panic); bytes already written are not rolled
/// back.
#[cfg(test)]
fn print_impl(
    args: &[Value],
    heap: &Heap,
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
    out: &mut dyn Write,
) -> Result<Value, NativeFailure> {
    print_args(args, heap, type_defs, instances, out, |_| Ok(()))
}

/// Canonical, locale-independent textual form of a **top-level** printable value (§9.1 / RFC-0003
/// C-ALPHA-TYPE-5). `Float` uses Rust's shortest round-trippable `Display` (`NaN`, `inf`, `-inf`, `-0`
/// exactly as required). A top-level `String` is rendered **unquoted** (M0 behavior); `String`s
/// **nested inside** a composite are quoted and escaped. A composite renders structurally via its
/// module-local type definition. Bare `Unit` is not printable at top level (M0).
#[cfg(test)]
fn format_printable(
    v: &Value,
    heap: &Heap,
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
) -> Result<String, NativeFailure> {
    if let Value::Obj(h) = v {
        if let HObj::Str(s) = heap.get(h).map_err(|_| NativeFailure::HeapIntegrity)? {
            return Ok(s.to_string());
        }
    }
    let mut charge = |_: u64| Ok(());
    let mut buf = FmtBuf::new(&mut charge);
    format_top(v, heap, type_defs, instances, &mut buf)?;
    Ok(buf.into_text())
}

/// Formats one top-level argument that is not a `String` into `buf` (a top-level `String` is written directly by
/// [`print_args`]). The work, depth, byte and step limits are enforced by `buf` and `work` before each piece of text is
/// produced; on any failure the caller discards `buf`, so nothing of this argument is written.
fn format_top(
    v: &Value,
    heap: &Heap,
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
    buf: &mut FmtBuf<'_>,
) -> Result<(), NativeFailure> {
    let mut work = PrintWork::default();
    match v {
        Value::Unit => Err(NativeFailure::NotPrintable { found: ValTy::Unit }),
        Value::Obj(h) => match heap.get(h).map_err(|_| NativeFailure::HeapIntegrity)? {
            HObj::Str(s) => buf.put(s), // top-level string: unquoted (M0)
            // A top-level opaque value of a type that declares `Printable` renders its text unquoted, like a top-level
            // string; one that does not is refused (a value whose static type was not proven reaches print through a
            // merge; the declaration, never the value, decides).
            HObj::Opaque { ty, payload } => put_opaque(*ty, payload, false, buf),
            // A top-level `Error`: its message and secondaries (v6), precharged against the print work budget and,
            // under a finite step policy, its weight in steps, before it is rendered.
            HObj::Error(e) => {
                buf.precharge_error(e, &mut work)?;
                render_error(e, 0, buf)
            }
            _ => format_nested(v, heap, type_defs, instances, 0, &mut work, buf),
        },
        _ => format_nested(v, heap, type_defs, instances, 0, &mut work, buf),
    }
}

/// Renders an opaque value: its text, quoted when nested (like a string), when its type declares `Printable`; refused
/// otherwise (the declaration, never the payload, decides). Kept out of line so the recursive formatter's frame does not
/// grow with this rarely used case (the deepest accepted shapes must still run on the minimum supported stack).
#[inline(never)]
fn put_opaque(
    ty: OpaqueTy,
    payload: &OpaquePayload,
    quoted: bool,
    buf: &mut FmtBuf<'_>,
) -> Result<(), NativeFailure> {
    if !ty.declares(pura_natives::Caps::PRINT) {
        return Err(NativeFailure::NotPrintable {
            found: ValTy::Opaque(ty.id()),
        });
    }
    // A type that declares `Printable` is a text (a catalog invariant); any other payload is refused, never rendered.
    let OpaquePayload::Text(s) = payload else {
        return Err(NativeFailure::NotPrintable {
            found: ValTy::Opaque(ty.id()),
        });
    };
    if quoted {
        buf.put_quoted(s)
    } else {
        buf.put(s)
    }
}

/// The per-argument print work: rendered units (bounded by `MAX_PRINT_WORK`) and the weight of the `Error` values met.
#[derive(Default)]
struct PrintWork {
    units: u64,
    error_weight: u64,
}

/// A destination for rendered text. `String` accepts everything (the panic-report path, which has its own budget);
/// [`FmtBuf`] enforces the `print` byte budget and output accounting.
trait TextSink {
    /// Appends `s`, or fails without appending anything.
    fn put(&mut self, s: &str) -> Result<(), NativeFailure>;
    /// Appends one character.
    fn put_char(&mut self, c: char) -> Result<(), NativeFailure> {
        let mut b = [0u8; 4];
        self.put(c.encode_utf8(&mut b))
    }
}

impl TextSink for String {
    fn put(&mut self, s: &str) -> Result<(), NativeFailure> {
        self.push_str(s);
        Ok(())
    }
}

/// The formatted text of one `print` argument, with its limits. Before any append it checks, in this order: the byte
/// budget `MAX_PRINT_BYTES` (`FormatLimitExceeded`), the output-volume step charge of the bytes about to be produced
/// (`StepBudget` under a finite policy), and the storage reservation (fallible; a refusal is `HeapStorage`). Storage
/// grows geometrically but its requested capacity never exceeds `MAX_PRINT_BYTES`, so the temporary storage of one
/// argument is bounded, and only one argument is held at a time.
struct FmtBuf<'c> {
    text: String,
    charge: &'c mut dyn FnMut(u64) -> Result<(), NativeFailure>,
    /// Output steps already charged for this argument.
    steps_charged: u64,
    /// The text length up to which an append needs no further admission: the minimum of the reserved capacity, the
    /// last byte covered by the steps already charged, and `MAX_PRINT_BYTES`. Recomputed by every admission.
    fast_limit: usize,
}

impl<'c> FmtBuf<'c> {
    fn new(charge: &'c mut dyn FnMut(u64) -> Result<(), NativeFailure>) -> Self {
        FmtBuf {
            text: String::new(),
            charge,
            steps_charged: 0,
            fast_limit: 0,
        }
    }

    #[cfg(test)]
    fn into_text(self) -> String {
        self.text
    }

    /// Admits `n` more bytes: byte budget, then output steps, then storage. Nothing is appended here.
    fn admit(&mut self, n: usize) -> Result<(), NativeFailure> {
        let len = self.text.len() as u64;
        let new_len = u64::try_from(n)
            .ok()
            .and_then(|n| len.checked_add(n))
            .filter(|&l| l <= MAX_PRINT_BYTES)
            .ok_or(NativeFailure::FormatLimitExceeded)?;
        let steps = output_steps(new_len);
        if steps > self.steps_charged {
            (self.charge)(steps - self.steps_charged)?;
            self.steps_charged = steps;
        }
        // `new_len <= MAX_PRINT_BYTES` (16 MiB) fits in `usize` on every supported target.
        let new_len = new_len as usize;
        if self.text.capacity() < new_len {
            #[cfg(test)]
            if FORCE_FMT_RESERVE_FAILURE.with(std::cell::Cell::get) {
                return Err(NativeFailure::HeapStorage);
            }
            let target = new_len
                .max(self.text.capacity().saturating_mul(2))
                .max(MIN_FMT_CAPACITY)
                .min(MAX_PRINT_BYTES as usize);
            self.text
                .try_reserve_exact(target - self.text.len())
                .map_err(|_| NativeFailure::HeapStorage)?;
        }
        let covered = (self.steps_charged + 1).saturating_mul(PRINT_BYTES_PER_STEP);
        self.fast_limit = (self.text.capacity() as u64)
            .min(covered)
            .min(MAX_PRINT_BYTES) as usize;
        Ok(())
    }

    /// Charges the print work of an `Error` and, under a finite step policy, its weight in steps — both before it is
    /// rendered.
    fn precharge_error(&mut self, e: &ErrorObj, work: &mut PrintWork) -> Result<(), NativeFailure> {
        let before = work.error_weight;
        precharge_error(e, work)?;
        (self.charge)(work.error_weight - before)
    }

    /// Appends `s` quoted and escaped. The quoted form is at least `s.len() + 2` bytes, and that minimum is admitted
    /// first — byte budget, then its output steps, then storage — so the escape scan of `s` (linear in `s.len()`) runs
    /// only after the steps of the bytes it scans are paid. The escaped surplus is then admitted (charging only the
    /// steps of the additional bytes) before anything is appended; a refusal at either point appends nothing.
    fn put_quoted(&mut self, s: &str) -> Result<(), NativeFailure> {
        let floor = s.len().saturating_add(2);
        if floor > self.fast_limit.saturating_sub(self.text.len()) {
            self.admit(floor)?;
        }
        #[cfg(test)]
        SCANNED_BYTES.with(|c| c.set(c.get() + s.len() as u64));
        let extra: usize = s.bytes().map(escape_extra).sum();
        let total = floor + extra;
        if total > self.fast_limit.saturating_sub(self.text.len()) {
            self.admit(total)?;
        }
        self.text.push('"');
        if extra == 0 {
            self.text.push_str(s);
        } else {
            let mut run = 0;
            for (i, b) in s.bytes().enumerate() {
                let esc: &str = match b {
                    b'"' => "\\\"",
                    b'\\' => "\\\\",
                    b'\n' => "\\n",
                    b'\r' => "\\r",
                    b'\t' => "\\t",
                    b if b < 0x20 => {
                        self.text.push_str(&s[run..i]);
                        use std::fmt::Write as _;
                        // Infallible on `String`; the capacity was reserved by the admission above.
                        let _ = write!(self.text, "\\u{{{b:x}}}");
                        run = i + 1;
                        continue;
                    }
                    _ => continue,
                };
                self.text.push_str(&s[run..i]);
                self.text.push_str(esc);
                run = i + 1;
            }
            self.text.push_str(&s[run..]);
        }
        self.text.push('"');
        Ok(())
    }
}

/// Minimum capacity of the formatting storage once any text is admitted (avoids repeated tiny reallocations).
const MIN_FMT_CAPACITY: usize = 64;

impl TextSink for FmtBuf<'_> {
    /// Fast path: an append that stays within `fast_limit` needs no admission (the byte budget, the steps already
    /// charged and the reserved capacity all cover it); otherwise the full admission runs first.
    #[inline]
    fn put(&mut self, s: &str) -> Result<(), NativeFailure> {
        if s.len() > self.fast_limit.saturating_sub(self.text.len()) {
            self.admit(s.len())?;
        }
        self.text.push_str(s);
        Ok(())
    }
}

/// The extra bytes the quoted form written by [`FmtBuf::put_quoted`] uses for one byte of the string: escapes apply
/// only to ASCII bytes, and a byte of a multi-byte character is never one of them.
fn escape_extra(b: u8) -> usize {
    match b {
        b'"' | b'\\' | b'\n' | b'\r' | b'\t' => 1,
        b if b < 0x10 => 4,
        b if b < 0x20 => 5,
        _ => 0,
    }
}

/// The length of one character in the quoted form written by [`FmtBuf::put_quoted`].
#[cfg(test)]
fn escaped_len(c: char) -> usize {
    let mut b = [0u8; 4];
    let e = c.encode_utf8(&mut b);
    e.len() + e.bytes().map(escape_extra).sum::<usize>()
}

#[cfg(test)]
thread_local! {
    /// Test seam: makes the next formatting-storage reservation fail (allocation-failure path).
    static FORCE_FMT_RESERVE_FAILURE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test counter: bytes of nested strings scanned for escapes (the preliminary work of `put_quoted`).
    static SCANNED_BYTES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Writes the arguments separated by one space and a final newline, one argument at a time. A top-level `String` is
/// written directly from the heap after its output volume is charged. Any other argument is formatted into a bounded
/// buffer ([`FmtBuf`]) whose limits and charges are applied before each piece of text is produced; it is written only
/// once fully formatted, so a formatting or resource failure writes nothing of that argument (earlier arguments stay
/// written). Only one argument's text is held at a time.
fn print_args(
    args: &[Value],
    heap: &Heap,
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
    out: &mut dyn Write,
    mut charge: impl FnMut(u64) -> Result<(), NativeFailure>,
) -> Result<Value, NativeFailure> {
    for (i, a) in args.iter().enumerate() {
        let direct = match a {
            Value::Obj(h) => match heap.get(h).map_err(|_| NativeFailure::HeapIntegrity)? {
                HObj::Str(s) => Some(s),
                _ => None,
            },
            _ => None,
        };
        if let Some(s) = direct {
            charge(output_steps(s.len() as u64))?;
            if i > 0 {
                out.write_all(b" ")
                    .map_err(|_| NativeFailure::OutputWrite)?;
            }
            out.write_all(s.as_bytes())
                .map_err(|_| NativeFailure::OutputWrite)?;
            continue;
        }
        let mut buf = FmtBuf::new(&mut charge);
        format_top(a, heap, type_defs, instances, &mut buf)?;
        if i > 0 {
            out.write_all(b" ")
                .map_err(|_| NativeFailure::OutputWrite)?;
        }
        out.write_all(buf.text.as_bytes())
            .map_err(|_| NativeFailure::OutputWrite)?;
    }
    out.write_all(b"\n")
        .map_err(|_| NativeFailure::OutputWrite)?;
    Ok(Value::Unit)
}

/// Append the **nested** textual form of a value (recursive). Strings are quoted+escaped; composites
/// render as `TypeName { f: v, … }` (record) or `TypeName::Variant(…)` (enum), fields/payloads in
/// declaration order. Enforces the depth and total-work limits → controlled error on exceed.
fn format_nested(
    v: &Value,
    heap: &Heap,
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
    depth: u32,
    work: &mut PrintWork,
    buf: &mut FmtBuf<'_>,
) -> Result<(), NativeFailure> {
    if depth > MAX_PRINT_DEPTH {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    work.units += 1;
    if work.units > MAX_PRINT_WORK {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    match v {
        Value::Int(i) => buf.put(&i.to_string())?,
        Value::Float(x) => buf.put(&format!("{x}"))?,
        Value::Bool(b) => buf.put(if *b { "true" } else { "false" })?,
        Value::Unit => buf.put("()")?,
        // A weak reference prints opaquely and is never upgraded by printing.
        Value::Weak(_) => buf.put("<weak>")?,
        // A handle is not printable (verified); defensively, a controlled failure.
        Value::Handle(h) => {
            return Err(NativeFailure::NotPrintable {
                found: ValTy::Handle(h.ty),
            })
        }
        Value::Obj(h) => match heap.get(h).map_err(|_| NativeFailure::HeapIntegrity)? {
            HObj::Str(s) => buf.put_quoted(s)?,
            // A nested opaque value of a type that declares `Printable` renders like a nested string (quoted and
            // escaped); one that does not is refused.
            HObj::Opaque { ty, payload } => put_opaque(*ty, payload, true, buf)?,
            // A cell is never printed (verified); defensively, a controlled failure.
            HObj::Cell(_) | HObj::OpenCell(_) => {
                return Err(NativeFailure::NotPrintable { found: ValTy::Cell })
            }
            // Collections: `[e1, e2]`, `[k: v]` / `[:]`, `Set::of(e1)` / `Set::of()`, in insertion order.
            // The format follows the object's kind; elements are values that render themselves, so no element type
            // is needed. Each element is one more visited value (work) one level deeper (depth).
            HObj::List { items, .. } => {
                buf.put_char('[')?;
                for (i, x) in items.as_slice().iter().enumerate() {
                    if i > 0 {
                        buf.put(", ")?;
                    }
                    format_nested(x, heap, type_defs, instances, depth + 1, work, buf)?;
                }
                buf.put_char(']')?;
            }
            HObj::Map(body) => {
                let t = body.first().ok_or(NativeFailure::HeapIntegrity)?;
                if t.live() == 0 {
                    buf.put("[:]")?;
                } else {
                    buf.put_char('[')?;
                    let mut pos = t.next_live(0);
                    let mut first = true;
                    while let Some(p) = pos {
                        let e = t.entry(p).ok_or(NativeFailure::HeapIntegrity)?;
                        if !first {
                            buf.put(", ")?;
                        }
                        first = false;
                        format_nested(&e.key, heap, type_defs, instances, depth + 1, work, buf)?;
                        buf.put(": ")?;
                        format_nested(&e.value, heap, type_defs, instances, depth + 1, work, buf)?;
                        pos = t.next_live(p + 1);
                    }
                    buf.put_char(']')?;
                }
            }
            HObj::Set(body) => {
                let t = body.first().ok_or(NativeFailure::HeapIntegrity)?;
                buf.put("Set::of(")?;
                let mut pos = t.next_live(0);
                let mut first = true;
                while let Some(p) = pos {
                    let e = t.entry(p).ok_or(NativeFailure::HeapIntegrity)?;
                    if !first {
                        buf.put(", ")?;
                    }
                    first = false;
                    format_nested(e, heap, type_defs, instances, depth + 1, work, buf)?;
                    pos = t.next_live(p + 1);
                }
                buf.put_char(')')?;
            }
            // A nested `Error` renders as `Error(…)`, precharged against the same per-call work.
            HObj::Error(e) => {
                buf.precharge_error(e, work)?;
                buf.put("Error(")?;
                render_error(e, depth + 1, buf)?;
                buf.put_char(')')?;
            }
            HObj::Closure { sig, .. } => {
                buf.put_char('<')?;
                render_func_type(*sig, type_defs, instances, 0, work, buf)?;
                buf.put_char('>')?;
            }
            HObj::Comp {
                type_idx,
                variant,
                fields,
            } => {
                format_composite(
                    *type_idx, *variant, fields, heap, type_defs, instances, depth, work, buf,
                )?;
            }
        },
        Value::Func(fv) => {
            // An opaque rendering from the static type only: `<fn(P…) -> R>`. No address, captured state,
            // function name or instance distinction is shown.
            buf.put_char('<')?;
            render_func_type(fv.sig, type_defs, instances, 0, work, buf)?;
            buf.put_char('>')?;
        }
    }
    Ok(())
}

/// Formats a composite value (a record or enum instance) for `print` (the composite arm of `format_nested`).
#[allow(clippy::too_many_arguments)]
fn format_composite(
    type_idx: u32,
    variant: u32,
    fields: &[Value],
    heap: &Heap,
    type_defs: &[TypeDef],
    instances: &[ClosedEntry],
    depth: u32,
    work: &mut PrintWork,
    buf: &mut FmtBuf<'_>,
) -> Result<(), NativeFailure> {
    // v4: a composite's `type_idx` is its canonical `TypeInstanceId`. Map it through the module
    // instance table to the backing type definition; an out-of-range id is a corrupted value,
    // reported as a controlled not-printable (never a panic).
    let base = instances
        .get(type_idx as usize)
        .and_then(ClosedEntry::as_instance)
        .ok_or(NativeFailure::NotPrintable {
            found: ValTy::Composite(type_idx),
        })?
        .base as usize;
    let def = type_defs.get(base).ok_or(NativeFailure::NotPrintable {
        found: ValTy::Composite(type_idx),
    })?;
    match def {
        TypeDef::Record {
            name,
            fields: fdefs,
            visibility,
            ..
        } => {
            buf.put(name)?;
            buf.put(" { ")?;
            // Every field public: `Name { a: 1, b: 2 }`. Some field private: the public fields, then `..`
            // (`Name { a: 1, .. }`, `Name { .. }`). Only the shown positions are walked, so a private field costs
            // neither print work nor a visit of its value. One loop serves both forms, which keeps this frame (on the
            // recursion path of nested values) as small as the all-public rendering needs.
            let public = visibility.public_positions();
            let shown = public.map_or(fdefs.len(), <[usize]>::len);
            for j in 0..shown {
                // `j < shown`, so the position exists; an absent one would fail the field lookup below.
                let i = public.map_or(j, |p| p.get(j).copied().unwrap_or(usize::MAX));
                if j > 0 {
                    buf.put(", ")?;
                }
                let (Some((fname, _)), Some(fv)) = (fdefs.get(i), fields.get(i)) else {
                    return Err(NativeFailure::NotPrintable {
                        found: ValTy::Composite(type_idx),
                    });
                };
                buf.put(fname)?;
                buf.put(": ")?;
                format_nested(fv, heap, type_defs, instances, depth + 1, work, buf)?;
            }
            buf.put(match public {
                None => " }",
                Some(_) if shown == 0 => ".. }",
                Some(_) => ", .. }",
            })?;
        }
        TypeDef::Enum { name, variants, .. } => {
            let var = variants
                .get(variant as usize)
                .ok_or(NativeFailure::NotPrintable {
                    found: ValTy::Composite(type_idx),
                })?;
            buf.put(name)?;
            buf.put("::")?;
            buf.put(&var.name)?;
            if !var.payloads.is_empty() {
                buf.put_char('(')?;
                for (i, _) in var.payloads.iter().enumerate() {
                    if i > 0 {
                        buf.put(", ")?;
                    }
                    let pv = fields.get(i).ok_or(NativeFailure::NotPrintable {
                        found: ValTy::Composite(type_idx),
                    })?;
                    format_nested(pv, heap, type_defs, instances, depth + 1, work, buf)?;
                }
                buf.put_char(')')?;
            }
        }
    }
    Ok(())
}

/// Append the rendering of the closed function type `id` (`fn(P…) -> R`). One print-work unit per rendered
/// type node, charged before it is rendered; nesting is bounded by the verified closed-table depth (and by
/// `MAX_PRINT_DEPTH`). A shared subterm is rendered at each occurrence, so its cost is the expanded size,
/// which the per-operation work limit bounds.
fn render_func_type(
    id: u32,
    type_defs: &[TypeDef],
    entries: &[ClosedEntry],
    depth: u32,
    work: &mut PrintWork,
    buf: &mut FmtBuf<'_>,
) -> Result<(), NativeFailure> {
    let f = entries
        .get(id as usize)
        .and_then(ClosedEntry::as_func)
        .ok_or(NativeFailure::NotPrintable {
            found: ValTy::Func(id),
        })?;
    buf.put("fn(")?;
    for (i, a) in f.params.iter().enumerate() {
        if i > 0 {
            buf.put(", ")?;
        }
        render_closed_arg(a, type_defs, entries, depth + 1, work, buf)?;
    }
    buf.put(") -> ")?;
    render_closed_arg(&f.ret, type_defs, entries, depth + 1, work, buf)
}

/// Append the rendering of one closed type argument: a primitive name, an instance (`Name` or
/// `Name<A, …>`), or a function type.
fn render_closed_arg(
    a: &ClosedArg,
    type_defs: &[TypeDef],
    entries: &[ClosedEntry],
    depth: u32,
    work: &mut PrintWork,
    buf: &mut FmtBuf<'_>,
) -> Result<(), NativeFailure> {
    if depth > MAX_PRINT_DEPTH {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    work.units += 1;
    if work.units > MAX_PRINT_WORK {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    match a {
        ClosedArg::Prim(p) => buf.put(p.name())?,
        ClosedArg::Ref(j) => match entries.get(*j as usize) {
            Some(ClosedEntry::Func(_)) => {
                render_func_type(*j, type_defs, entries, depth, work, buf)?;
            }
            Some(ClosedEntry::Instance(inst)) => {
                let def = type_defs
                    .get(inst.base as usize)
                    .ok_or(NativeFailure::NotPrintable {
                        found: ValTy::Composite(*j),
                    })?;
                buf.put(def.name())?;
                if !inst.args.is_empty() {
                    buf.put_char('<')?;
                    for (i, x) in inst.args.iter().enumerate() {
                        if i > 0 {
                            buf.put(", ")?;
                        }
                        render_closed_arg(x, type_defs, entries, depth + 1, work, buf)?;
                    }
                    buf.put_char('>')?;
                }
            }
            // A collection type renders as `List<E>`, `Map<K, V>`, `Set<T>`, `Weak<T>`.
            Some(ClosedEntry::Coll(c)) => {
                buf.put(match c.ctor {
                    pura_bytecode::CollCtor::List => "List",
                    pura_bytecode::CollCtor::Map => "Map",
                    pura_bytecode::CollCtor::Set => "Set",
                    pura_bytecode::CollCtor::Weak => "Weak",
                })?;
                buf.put_char('<')?;
                for (i, x) in c.args.iter().enumerate() {
                    if i > 0 {
                        buf.put(", ")?;
                    }
                    render_closed_arg(x, type_defs, entries, depth + 1, work, buf)?;
                }
                buf.put_char('>')?;
            }
            None => {
                return Err(NativeFailure::NotPrintable {
                    found: ValTy::Composite(*j),
                })
            }
        },
    }
    Ok(())
}

/// Precharges the rendering of an `Error` against the per-call print work **before** anything is formatted (v6):
/// `weight + text_bytes + 16 × weight` — its nodes with multiplicity, its message bytes with multiplicity, and sixteen
/// units per node for the separators and the omitted marker. Exceeding `MAX_PRINT_WORK` is the controlled
/// `FormatLimitExceeded` with no partial rendering of that value. The sum saturates instead of wrapping: a saturated
/// operand (a `text_bytes` that reached `u64::MAX`) makes the sum `u64::MAX`, which exceeds the limit, so saturation
/// always fails closed. The formula is a **work** budget, not an exact bound on the bytes written: a node's separators
/// and omitted marker can take more than sixteen bytes (at most `9 + 2 + 22 = 33`), so the rendered text of an accepted
/// `Error` is at most `text_bytes + 33 × weight` bytes, not `MAX_PRINT_WORK`.
fn precharge_error(e: &ErrorObj, work: &mut PrintWork) -> Result<(), NativeFailure> {
    work.units = work.units.saturating_add(error_charge(e));
    work.error_weight = work.error_weight.saturating_add(e.weight());
    if work.units > MAX_PRINT_WORK {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    Ok(())
}

/// The presentation work charge of an `Error` — `weight + text bytes + 16 × weight`, saturating (a saturated charge
/// exceeds every budget) — the single definition used by the `print` precharge and by panic-report admission.
fn error_charge(e: &ErrorObj) -> u64 {
    e.weight()
        .saturating_add(e.text_bytes())
        .saturating_add(e.weight().saturating_mul(16))
}

/// Renders an `Error` at nesting depth `depth`: its message, then ` (also: s1; s2)` for its stored secondaries and
/// ` (and N more)` for omitted ones. The secondaries are rendered in order, each the same way, by an explicit walk
/// instead of recursion: `path` holds one frame per open `Error` (the node and the index of its next secondary).
/// A secondary deeper than `MAX_PRINT_DEPTH` is `FormatLimitExceeded` before it is entered, so `path` never holds
/// more than `MAX_PRINT_DEPTH + 1 - depth` frames; it is allocated once with at most that capacity (129 frames of
/// two words), a fixed temporary independent of the value's size. The rendering work was precharged (one frame per
/// node met, at most `weight`). On failure `buf` holds a partial rendering that the callers discard.
fn render_error<S: TextSink>(e: &ErrorObj, depth: u32, buf: &mut S) -> Result<(), NativeFailure> {
    if depth > MAX_PRINT_DEPTH {
        return Err(NativeFailure::FormatLimitExceeded);
    }
    let max_frames = (MAX_PRINT_DEPTH - depth) as usize + 1;
    let cap = usize::try_from(e.weight()).map_or(max_frames, |w| w.min(max_frames));
    let mut path: Vec<(&ErrorObj, usize)> = Vec::with_capacity(cap);
    buf.put(e.message())?;
    path.push((e, 0));
    while let Some(top) = path.last_mut() {
        let (node, next) = *top;
        if let Some(child) = node.secondaries().get(next) {
            top.1 = next + 1;
            // The open frames are the child's ancestors: it is at depth `depth + path.len()`.
            if path.len() >= max_frames {
                return Err(NativeFailure::FormatLimitExceeded);
            }
            buf.put(if next == 0 { " (also: " } else { "; " })?;
            buf.put(child.message())?;
            path.push((child, 0));
        } else {
            if !node.secondaries().is_empty() {
                buf.put_char(')')?;
            }
            if node.omitted() > 0 {
                buf.put(" (and ")?;
                buf.put(&node.omitted().to_string())?;
                buf.put(" more)")?;
            }
            path.pop();
        }
    }
    Ok(())
}

/// Length in bytes of the fallback's message prefix: the first `REPORT_MESSAGE_PREFIX` bytes of the message, cut back
/// to a character boundary so the prefix stays valid UTF-8.
const REPORT_MESSAGE_PREFIX: usize = 256;

/// The aggregate presentation budget of one panic report (v6): `MAX_PRINT_WORK` work units shared by every `Error` the
/// report expands in full, in report order. It is a host-side diagnostic budget, separate from the execution step
/// budget, and it is never reset during a report. An `Error` whose charge does not fit the remaining budget is shown in
/// the bounded fallback form, which does not draw on it.
#[derive(Debug)]
pub struct ReportBudget {
    remaining: u64,
}

impl ReportBudget {
    /// A fresh budget for one report: `MAX_PRINT_WORK` units.
    #[must_use]
    pub fn new() -> Self {
        ReportBudget {
            remaining: MAX_PRINT_WORK,
        }
    }

    /// The units left.
    #[must_use]
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
}

impl Default for ReportBudget {
    fn default() -> Self {
        Self::new()
    }
}

/// Renders an `Error` for a panic report (v6), deterministically and within `budget`. The full rendering is admitted
/// only if its charge — the print charge `weight + text bytes + 16 × weight`, with saturating arithmetic, so a saturated
/// charge never fits — is at most what `budget` has left; the charge is deducted before the rendering. Otherwise, or
/// when the `Error` is nested deeper than the print depth limit, the fallback is shown: the first 256 bytes of its
/// message, cut back to a character boundary, with its weight and its byte total (a saturated total as "at least").
/// The fallback is bounded on its own (at most 256 message bytes and two decimal numbers) and does not use the budget.
/// This rendering has no recoverable failure path; an admitted rendering is at most `charge + 16 × weight` bytes.
#[must_use]
pub fn render_error_for_report(e: &ErrorObj, budget: &mut ReportBudget) -> String {
    let charge = error_charge(e);
    if charge <= budget.remaining {
        budget.remaining -= charge;
        let mut buf = String::new();
        if render_error(e, 0, &mut buf).is_ok() {
            return buf;
        }
    }
    let msg: &str = e.message();
    let mut cut = msg.len().min(REPORT_MESSAGE_PREFIX);
    while !msg.is_char_boundary(cut) {
        cut -= 1;
    }
    let bytes = e.text_bytes();
    let qualifier = if bytes == u64::MAX { "at least " } else { "" };
    format!(
        "{}… (error too large to render: weight {}, {qualifier}{bytes} bytes)",
        &msg[..cut],
        e.weight(),
    )
}

#[cfg(test)]
impl NativeHost {
    /// Test-only: binds native `idx` to collection member `m`, whatever its signature (a binding the catalog never
    /// produces), to exercise the checks that compare a member with the call site.
    pub(crate) fn rebind_member_for_test(&mut self, idx: usize, m: ctx::Member) {
        self.entries[idx].func = Impl::Member(m);
        self.entries[idx].opt = None;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::limits::Limits;
    use crate::resources::HandleTable;
    use crate::value::alloc_or_release;
    use pura_bytecode::{ClosedEntry, InstanceEntry, PrimTy, TypeExpr};
    use std::cell::RefCell;
    use std::rc::Rc;

    // Test scaffolding: values are built in a thread-local test heap; the test-only lenient scope lets scaffolding
    // values be dropped at the end of a test without the debug loss check (runs are always checked).
    thread_local! {
        static TH: RefCell<Heap> = RefCell::new(crate::value::new_heap(u32::MAX, u64::MAX).unwrap());
        static LEN: crate::rheap::LenientScope = crate::rheap::lenient_scope();
    }
    fn with_heap<R>(f: impl FnOnce(&mut Heap) -> R) -> R {
        LEN.with(|_| ());
        TH.with(|h| f(&mut h.borrow_mut()))
    }
    fn vstr(s: &str) -> Value {
        with_heap(|h| alloc_or_release(h, HObj::Str(Rc::from(s))).unwrap())
    }
    fn verr(e: Rc<ErrorObj>) -> Value {
        with_heap(|h| alloc_or_release(h, HObj::Error(e)).unwrap())
    }
    fn vcomp(type_idx: u32, variant: u32, fields: Vec<Value>) -> Value {
        with_heap(|h| {
            alloc_or_release(
                h,
                HObj::Comp {
                    type_idx,
                    variant,
                    fields,
                },
            )
            .unwrap()
        })
    }
    fn err_of(v: &Value) -> Rc<ErrorObj> {
        with_heap(|h| v.as_error(h).unwrap())
    }
    fn print_impl(
        args: &[Value],
        type_defs: &[TypeDef],
        instances: &[ClosedEntry],
        out: &mut dyn Write,
    ) -> Result<Value, NativeFailure> {
        with_heap(|h| super::print_impl(args, h, type_defs, instances, out))
    }
    fn format_printable(
        v: &Value,
        type_defs: &[TypeDef],
        instances: &[ClosedEntry],
    ) -> Result<String, NativeFailure> {
        with_heap(|h| super::format_printable(v, h, type_defs, instances))
    }

    fn print_to_string(args: &[Value]) -> Result<String, NativeFailure> {
        let mut buf: Vec<u8> = Vec::new();
        print_impl(args, &[], &[], &mut buf)?;
        Ok(String::from_utf8(buf).unwrap())
    }

    /// An error whose message has `len` bytes.
    fn error_of_len(len: usize) -> Value {
        verr(Rc::new(ErrorObj::new(Rc::from("m".repeat(len).as_str()))))
    }

    #[test]
    fn error_print_precharge_is_exact_at_the_work_limit() {
        // A single error costs `weight + text_bytes + 16 × weight` = 17 + len work units, charged before anything is
        // written: exactly `MAX_PRINT_WORK` prints; one more unit fails with no output at all.
        let at = (MAX_PRINT_WORK - 17) as usize;
        let mut buf = Vec::new();
        print_impl(&[error_of_len(at - 1)], &[], &[], &mut buf).unwrap();
        assert_eq!(buf.len(), at); // the message and the newline
        buf.clear();
        print_impl(&[error_of_len(at)], &[], &[], &mut buf).unwrap();
        assert_eq!(buf.len(), at + 1);
        buf.clear();
        assert_eq!(
            print_impl(&[error_of_len(at + 1)], &[], &[], &mut buf),
            Err(NativeFailure::FormatLimitExceeded)
        );
        assert!(buf.is_empty(), "no partial output for the value");
    }

    /// Measurements of the `Error` representation (run explicitly: `cargo test -p pura-vm --release -- --ignored
    /// error_measurements --nocapture`). Prints sizes and timings; asserts nothing about time.
    #[test]
    #[ignore = "measurement, run on demand"]
    fn error_measurements() {
        use std::time::Instant;
        println!(
            "size_of::<ErrorObj>() = {}",
            std::mem::size_of::<ErrorObj>()
        );
        println!(
            "per node (Rc header + ErrorObj, excluding message bytes and secondary vectors) = {}",
            2 * std::mem::size_of::<usize>() + std::mem::size_of::<ErrorObj>()
        );
        let leaf = Rc::new(ErrorObj::new(Rc::from("s")));
        for (s, limit) in [
            (0usize, 64u32),
            (63, 64),
            (64, 64),
            (4095, 4096),
            (4096, 4096),
        ] {
            let mut p = Rc::new(ErrorObj::new(Rc::from("p")));
            for _ in 0..s {
                p = Rc::new(ErrorObj::append(&p, &leaf, 4096, 1 << 20));
            }
            let n = 1000;
            let t = Instant::now();
            for _ in 0..n {
                std::hint::black_box(ErrorObj::append(&p, &leaf, limit, 1 << 20));
            }
            println!(
                "append at s = {s} (limit {limit}): {:.3} us",
                t.elapsed().as_secs_f64() * 1e6 / f64::from(n)
            );
        }
        let mut dag = Rc::new(ErrorObj::new(Rc::from("x".repeat(1 << 20).as_str())));
        for _ in 0..20 {
            dag = Rc::new(ErrorObj::append(&dag, &dag, 64, 1 << 20));
        }
        let mut chain = Rc::new(ErrorObj::new(Rc::from("leaf")));
        for _ in 1..(1u64 << 20) {
            chain = Rc::new(ErrorObj::append(
                &Rc::new(ErrorObj::new(Rc::from("n"))),
                &chain,
                1,
                1 << 20,
            ));
        }
        for (what, e) in [
            ("maximal-weight DAG (1 MiB message)", &dag),
            ("maximal chain", &chain),
        ] {
            let v = verr(Rc::clone(e));
            let t = Instant::now();
            for _ in 0..1000 {
                let mut buf = Vec::new();
                let _ =
                    std::hint::black_box(print_impl(std::slice::from_ref(&v), &[], &[], &mut buf));
            }
            println!(
                "print of {what}, 1000 attempts: {:.3} ms total",
                t.elapsed().as_secs_f64() * 1e3
            );
        }
        // The largest single error the print work limit accepts (17 + len = MAX_PRINT_WORK), rendered 100 times.
        let near = verr(Rc::new(ErrorObj::new(Rc::from(
            "m".repeat((MAX_PRINT_WORK - 17) as usize).as_str(),
        ))));
        let t = Instant::now();
        for _ in 0..100 {
            let mut buf = Vec::new();
            print_impl(std::slice::from_ref(&near), &[], &[], &mut buf).expect("accepted");
            std::hint::black_box(buf);
        }
        println!(
            "print of the largest accepted error (1 MiB - 17 bytes), 100 renderings: {:.3} ms total",
            t.elapsed().as_secs_f64() * 1e3
        );
        let t = Instant::now();
        drop(chain);
        println!(
            "drop of the maximal chain: {:.3} ms",
            t.elapsed().as_secs_f64() * 1e3
        );
    }

    #[test]
    fn a_maximal_dag_sharing_a_long_message_is_rejected_before_rendering() {
        // 2^20-weight DAG built by repeated self-appends of one error with a 1 MiB message: its precharge exceeds the
        // work limit at once, so every print attempt (here 1000) fails in constant time, writing nothing.
        let big = Rc::new(ErrorObj::new(Rc::from("x".repeat(1 << 20).as_str())));
        let mut d = Rc::clone(&big);
        for _ in 0..20 {
            d = Rc::new(ErrorObj::append(&d, &d, 64, 1 << 20));
        }
        assert_eq!(d.weight(), 1 << 20);
        assert_eq!(d.text_bytes(), 1u64 << 40);
        let v = verr(d);
        for _ in 0..1000 {
            let mut buf = Vec::new();
            assert_eq!(
                print_impl(std::slice::from_ref(&v), &[], &[], &mut buf),
                Err(NativeFailure::FormatLimitExceeded)
            );
            assert!(buf.is_empty());
        }
        // The report rendering of the same value is bounded: the first 256 bytes of the message and the sizes.
        let e = &err_of(&v);
        let r = render_error_for_report(e, &mut ReportBudget::new());
        assert!(r.len() < 400, "{}", r.len());
        assert!(r.contains("1048576"), "{r}");
    }

    /// The recursive definition of the `Error` rendering (test oracle for the iterative renderer): `None` past the
    /// depth limit.
    fn reference_render(e: &ErrorObj, depth: u32) -> Option<String> {
        if depth > MAX_PRINT_DEPTH {
            return None;
        }
        let mut s = e.message().to_string();
        if !e.secondaries().is_empty() {
            s.push_str(" (also: ");
            for (i, c) in e.secondaries().iter().enumerate() {
                if i > 0 {
                    s.push_str("; ");
                }
                s.push_str(&reference_render(c, depth + 1)?);
            }
            s.push(')');
        }
        if e.omitted() > 0 {
            s.push_str(&format!(" (and {} more)", e.omitted()));
        }
        Some(s)
    }

    fn err(msg: &str) -> Rc<ErrorObj> {
        Rc::new(ErrorObj::new(Rc::from(msg)))
    }

    fn append(p: &Rc<ErrorObj>, s: &Rc<ErrorObj>, max_secondaries: u32) -> Rc<ErrorObj> {
        Rc::new(ErrorObj::append(p, s, max_secondaries, 1 << 20))
    }

    /// A chain of `levels` errors (`levels - 1` nesting steps): `e0 (also: e1 (also: …))`.
    fn chain(levels: u32) -> Rc<ErrorObj> {
        let mut c = err(&format!("e{}", levels - 1));
        for i in (0..levels - 1).rev() {
            c = append(&err(&format!("e{i}")), &c, 64);
        }
        c
    }

    fn render(e: &ErrorObj, depth: u32) -> Result<String, NativeFailure> {
        let mut buf = String::new();
        render_error(e, depth, &mut buf).map(|()| buf)
    }

    #[test]
    fn the_iterative_rendering_matches_the_recursive_definition() {
        // Order of secondaries, separators, omitted markers (with and without stored secondaries), shared subterms
        // rendered at each occurrence, empty messages and non-ASCII text.
        let a = err("a");
        let b = append(&err("b"), &err("b1"), 64);
        let b = append(&b, &err("b2"), 64);
        let full = append(&err("q"), &err("x"), 1);
        let full = append(&full, &err("y"), 1); // omitted: stores nothing new
        let full = append(&full, &err("z"), 1);
        let only_omitted = append(&err("o"), &a, 0);
        let mut p = append(&err("p€"), &a, 64);
        for s in [&b, &full, &only_omitted, &a, &err("")] {
            p = append(&p, s, 64);
        }
        let shared = append(&p, &p, 64);
        for (e, expected) in [
            (&a, "a"),
            (&full, "q (also: x) (and 2 more)"),
            (&only_omitted, "o (and 1 more)"),
            (
                &p,
                "p€ (also: a; b (also: b1; b2); q (also: x) (and 2 more); o (and 1 more); a; )",
            ),
        ] {
            assert_eq!(render(e, 0).unwrap(), expected);
        }
        for e in [&a, &b, &full, &only_omitted, &p, &shared, &chain(129)] {
            for depth in [0, 1, 64, 127, 128, 129] {
                assert_eq!(
                    render(e, depth).ok(),
                    reference_render(e, depth),
                    "depth {depth}"
                );
            }
        }
        // A large omitted count is written in full.
        let many = Rc::new(ErrorObj::from_parts_for_test(
            Rc::from("m"),
            vec![],
            u32::MAX,
            1,
            1,
        ));
        assert_eq!(render(&many, 0).unwrap(), "m (and 4294967295 more)");
    }

    #[test]
    fn error_nesting_depth_boundaries_are_exact() {
        // A top-level error is at depth 0 and each secondary one deeper: 129 levels (depths 0..=128) render, 130 do
        // not — for `print` (no output) and for the report (which falls back to the bounded form).
        let at = chain(MAX_PRINT_DEPTH + 1);
        let over = chain(MAX_PRINT_DEPTH + 2);
        let printed = print_to_string(&[verr(Rc::clone(&at))]).unwrap();
        assert!(printed.starts_with("e0 (also: e1 (also: "), "{printed}");
        assert!(printed.ends_with(&format!("e128{})\n", ")".repeat(127))));
        let mut buf = Vec::new();
        assert_eq!(
            print_impl(&[verr(Rc::clone(&over))], &[], &[], &mut buf),
            Err(NativeFailure::FormatLimitExceeded)
        );
        assert!(buf.is_empty(), "no partial output");
        assert_eq!(
            render_error_for_report(&at, &mut ReportBudget::new()),
            printed.trim_end()
        );
        assert_eq!(
            render_error_for_report(&over, &mut ReportBudget::new()),
            format!(
                "e0… (error too large to render: weight 130, {} bytes)",
                over.text_bytes()
            )
        );
        // A rendering that starts deeper (an `Error` nested in a composite starts one below the composite) has
        // correspondingly fewer levels.
        assert!(render(&chain(2), MAX_PRINT_DEPTH - 1).is_ok());
        assert_eq!(
            render(&chain(2), MAX_PRINT_DEPTH),
            Err(NativeFailure::FormatLimitExceeded)
        );
        assert!(render(&chain(1), MAX_PRINT_DEPTH).is_ok());
        assert_eq!(
            render(&chain(1), MAX_PRINT_DEPTH + 1),
            Err(NativeFailure::FormatLimitExceeded)
        );
    }

    /// `Status::On(Status::On(… Error …))`: an `Error` under `levels` composite layers.
    fn nested_in_composites(
        levels: u32,
        e: &Rc<ErrorObj>,
    ) -> (Value, Vec<TypeDef>, Vec<ClosedEntry>) {
        use pura_bytecode::EnumVariant;
        let defs = vec![TypeDef::Enum {
            name: "W".to_string(),
            params: vec![],
            variants: vec![EnumVariant {
                name: "On".to_string(),
                payloads: vec![TypeExpr::Prim(PrimTy::Error)],
            }],
            intrinsic: None,
        }];
        let instances = vec![ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![],
        })];
        let mut v = verr(Rc::clone(e));
        for _ in 0..levels {
            v = vcomp(0, 0, vec![v]);
        }
        (v, defs, instances)
    }

    #[test]
    fn errors_nested_in_composites_share_the_depth_limit() {
        // Under `k` composite layers an `Error` starts at depth `k + 1`: with `k = 126` a two-level chain reaches
        // depth 128 (accepted); one more layer, or one more level, is rejected with no output.
        for (layers, levels, accepted) in [
            (126, 2, true),
            (127, 2, false),
            (126, 3, false),
            (127, 1, true),
        ] {
            let (v, defs, inst) = nested_in_composites(layers, &chain(levels));
            let mut buf = Vec::new();
            let r = print_impl(std::slice::from_ref(&v), &defs, &inst, &mut buf);
            if accepted {
                assert_eq!(r, Ok(Value::Unit), "{layers}/{levels}");
                let s = String::from_utf8(buf).unwrap();
                assert!(s.starts_with("W::On(W::On("), "{s}");
                assert!(s.contains("Error(e0"), "{s}");
            } else {
                assert_eq!(
                    r,
                    Err(NativeFailure::FormatLimitExceeded),
                    "{layers}/{levels}"
                );
                assert!(buf.is_empty());
            }
        }
    }

    /// The number of bytes the rendering of `e` produces, computed from its structure.
    fn rendered_len(e: &ErrorObj) -> u64 {
        let mut n = e.message().len() as u64;
        if !e.secondaries().is_empty() {
            n += 9 + 2 * (e.secondaries().len() as u64 - 1);
            n += e.secondaries().iter().map(|c| rendered_len(c)).sum::<u64>();
        }
        if e.omitted() > 0 {
            n += 12 + e.omitted().to_string().len() as u64;
        }
        n
    }

    #[test]
    fn the_largest_accepted_shared_dag_renders_in_full() {
        // A DAG of weight 2^k built from one shared leaf: cost = 17 × 2^k + 2^k × len. With k = 12 (weight 4096) and a
        // leaf message of len bytes, the cost is exactly MAX_PRINT_WORK when 4096 × (17 + len) = 2^20, i.e. len = 239.
        let build = |len: usize| {
            let mut d = err(&"m".repeat(len));
            for _ in 0..12 {
                d = append(&d, &d, 64);
            }
            d
        };
        let at = build(239);
        assert_eq!(at.weight(), 4096);
        assert_eq!(17 * at.weight() + at.text_bytes(), MAX_PRINT_WORK);
        let mut buf = Vec::new();
        print_impl(&[verr(Rc::clone(&at))], &[], &[], &mut buf).unwrap();
        // The expanded rendering is written in full: text bytes plus at most 33 bytes of separators and markers per
        // node.
        assert_eq!(buf.len() as u64, rendered_len(&at) + 1);
        assert!(rendered_len(&at) <= at.text_bytes() + 33 * at.weight());
        assert_eq!(
            render_error_for_report(&at, &mut ReportBudget::new()).len() as u64,
            rendered_len(&at)
        );
        // One more message byte per node exceeds the budget: no output, and the report falls back.
        let over = build(240);
        buf.clear();
        assert_eq!(
            print_impl(&[verr(Rc::clone(&over))], &[], &[], &mut buf),
            Err(NativeFailure::FormatLimitExceeded)
        );
        assert!(buf.is_empty());
        assert!(render_error_for_report(&over, &mut ReportBudget::new())
            .contains("error too large to render: weight 4096, 983040 bytes"));
    }

    #[test]
    fn separators_and_omitted_markers_can_exceed_sixteen_bytes_per_node() {
        // Each node of a chain stores one secondary and has omitted ones: 9 + 22 bytes of markup per node with a
        // ten-digit omitted count, all charged as 17 units. Rendered bytes stay within text + 33 × weight.
        let mut c = Rc::new(ErrorObj::from_parts_for_test(
            Rc::from(""),
            vec![],
            u32::MAX,
            1,
            0,
        ));
        for _ in 0..100 {
            let w = c.weight() + 1;
            c = Rc::new(ErrorObj::from_parts_for_test(
                Rc::from(""),
                vec![c],
                u32::MAX,
                w,
                0,
            ));
        }
        let s = render(&c, 0).unwrap();
        assert_eq!(s.len() as u64, rendered_len(&c));
        assert!(
            s.len() as u64 > 17 * c.weight(),
            "{} bytes for weight {}",
            s.len(),
            c.weight()
        );
        assert!(s.len() as u64 <= c.text_bytes() + 33 * c.weight());
    }

    #[test]
    fn oversized_errors_are_rejected_repeatedly_without_expansion() {
        // A shared DAG whose expansion is 2^40 message bytes: every print attempt and every report rendering is
        // rejected by the precharge (constant time), and every report rendering is the bounded fallback.
        let mut d = err(&"x".repeat(1 << 20));
        for _ in 0..20 {
            d = append(&d, &d, 64);
        }
        let v = verr(Rc::clone(&d));
        for _ in 0..1000 {
            let mut buf = Vec::new();
            assert_eq!(
                print_impl(std::slice::from_ref(&v), &[], &[], &mut buf),
                Err(NativeFailure::FormatLimitExceeded)
            );
            assert!(buf.is_empty());
            let r = render_error_for_report(&d, &mut ReportBudget::new());
            assert_eq!(
                r,
                format!(
                    "{}… (error too large to render: weight 1048576, 1099511627776 bytes)",
                    "x".repeat(256)
                )
            );
        }
    }

    #[test]
    fn the_report_fallback_cuts_the_message_on_a_character_boundary() {
        // The fallback shows at most 256 bytes of the message, cut back to a character boundary: the result is valid
        // UTF-8 (a `String`) and the prefix is the longest one that fits.
        let big = err(&"x".repeat(1 << 20)); // makes any error it is appended to too large
        let cases: [(String, usize); 7] = [
            ("a".repeat(10), 10),
            ("a".repeat(256), 256),
            ("a".repeat(257), 256),
            (format!("{}é", "a".repeat(255)), 255), // 2-byte char across the cut
            (format!("{}é", "a".repeat(254)), 256), // ends exactly at the cut
            (format!("{}€", "a".repeat(254)), 254), // 3-byte char across the cut
            (format!("{}😀", "a".repeat(253)), 253), // 4-byte char across the cut
        ];
        for (msg, prefix) in cases {
            let e = append(&err(&msg), &big, 64);
            let r = render_error_for_report(&e, &mut ReportBudget::new());
            let expected = format!(
                "{}… (error too large to render: weight 2, {} bytes)",
                &msg[..prefix],
                msg.len() + (1 << 20)
            );
            assert_eq!(r, expected, "message of {} bytes", msg.len());
        }
    }

    #[test]
    fn a_saturated_byte_total_fails_closed_and_is_reported_as_a_lower_bound() {
        let sat = Rc::new(ErrorObj::from_parts_for_test(
            Rc::from("s"),
            vec![],
            0,
            1,
            u64::MAX,
        ));
        // Appending saturates (never wraps).
        let more = append(&err("p"), &sat, 64);
        assert_eq!(more.text_bytes(), u64::MAX);
        assert_eq!(more.weight(), 2);
        // The precharge fails closed, with or without other work already charged.
        for e in [&sat, &more] {
            let mut work = PrintWork::default();
            assert_eq!(
                precharge_error(e, &mut work),
                Err(NativeFailure::FormatLimitExceeded)
            );
            assert_eq!(work.units, u64::MAX);
            let mut work = PrintWork {
                units: MAX_PRINT_WORK,
                error_weight: 0,
            };
            assert_eq!(
                precharge_error(e, &mut work),
                Err(NativeFailure::FormatLimitExceeded)
            );
        }
        // A saturated weight term fails closed too.
        let heavy = ErrorObj::from_parts_for_test(Rc::from("h"), vec![], 0, u64::MAX, 0);
        assert_eq!(
            precharge_error(&heavy, &mut PrintWork::default()),
            Err(NativeFailure::FormatLimitExceeded)
        );
        // print rejects with no output; the report shows the saturated total as a lower bound, never as exact.
        let mut buf = Vec::new();
        assert_eq!(
            print_impl(&[verr(Rc::clone(&more))], &[], &[], &mut buf),
            Err(NativeFailure::FormatLimitExceeded)
        );
        assert!(buf.is_empty());
        assert_eq!(
            render_error_for_report(&more, &mut ReportBudget::new()),
            "p… (error too large to render: weight 2, at least 18446744073709551615 bytes)"
        );
        // One below saturation is shown as exact.
        let near = ErrorObj::from_parts_for_test(Rc::from("n"), vec![], 0, 1, u64::MAX - 1);
        assert!(render_error_for_report(&near, &mut ReportBudget::new())
            .ends_with("weight 1, 18446744073709551614 bytes)"));
    }

    #[test]
    fn deepest_error_renderings_run_on_the_minimum_supported_stack() {
        // The supported minimum thread stack is 1 MiB (release) / 2 MiB (debug); run the deepest accepted shapes —
        // a 129-level chain, and a chain under 126 composite layers — on 1 MiB, for print and for the report.
        std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(|| {
                let at = chain(MAX_PRINT_DEPTH + 1);
                assert!(print_to_string(&[verr(Rc::clone(&at))]).is_ok());
                assert!(
                    !render_error_for_report(&at, &mut ReportBudget::new()).contains("too large")
                );
                let (v, defs, inst) = nested_in_composites(126, &chain(2));
                let mut buf = Vec::new();
                print_impl(std::slice::from_ref(&v), &defs, &inst, &mut buf).unwrap();
                assert!(render_error_for_report(
                    &chain(MAX_PRINT_DEPTH + 2),
                    &mut ReportBudget::new()
                )
                .contains("too large"));
            })
            .expect("spawn")
            .join()
            .expect("rendering completed on a 1 MiB stack");
    }

    /// The bound on one fallback rendering: 256 message bytes, the ellipsis and the metadata with two 20-digit numbers.
    const FALLBACK_MAX: usize = 256
        + "… (error too large to render: weight 18446744073709551615, at least 18446744073709551615 bytes)".len();

    #[test]
    fn a_report_shares_one_presentation_budget_across_its_errors() {
        // One error that fits alone (600,017 units) is expanded once; the same error again no longer fits what is
        // left, so it falls back — the budget is aggregate, never reset per error.
        let big = err(&"b".repeat(600_000));
        let mut budget = ReportBudget::new();
        let first = render_error_for_report(&big, &mut budget);
        assert_eq!(first.len(), 600_000);
        assert_eq!(budget.remaining(), MAX_PRINT_WORK - 600_017);
        for _ in 0..1000 {
            let again = render_error_for_report(&big, &mut budget);
            assert!(
                again.contains("error too large to render: weight 1, 600000 bytes"),
                "{again}"
            );
            assert!(again.len() <= FALLBACK_MAX);
        }
        assert_eq!(
            budget.remaining(),
            MAX_PRINT_WORK - 600_017,
            "fallbacks draw nothing"
        );
    }

    #[test]
    fn report_admission_is_exact_at_the_remaining_budget() {
        // e1 costs MAX_PRINT_WORK − 1000 units, e2 exactly the 1000 left: both are expanded, leaving 0; e3, the cheapest
        // possible error (an empty message: 17 units), then falls back.
        let e1 = err(&"x".repeat((MAX_PRINT_WORK - 1000 - 17) as usize));
        let e2 = err(&"y".repeat(1000 - 17));
        let e3 = err("");
        let mut budget = ReportBudget::new();
        assert!(!render_error_for_report(&e1, &mut budget).contains("too large"));
        assert_eq!(budget.remaining(), 1000);
        assert_eq!(render_error_for_report(&e2, &mut budget), "y".repeat(983));
        assert_eq!(budget.remaining(), 0);
        assert_eq!(
            render_error_for_report(&e3, &mut budget),
            "… (error too large to render: weight 1, 0 bytes)"
        );
        // One unit short: e2 then falls back.
        let mut budget = ReportBudget::new();
        let _ = render_error_for_report(
            &err(&"x".repeat((MAX_PRINT_WORK - 999 - 17) as usize)),
            &mut budget,
        );
        assert_eq!(budget.remaining(), 999);
        assert!(render_error_for_report(&e2, &mut budget).contains("too large"));
        assert_eq!(budget.remaining(), 999);
    }

    #[test]
    fn a_saturated_charge_is_never_admitted_and_costs_nothing() {
        let sat = ErrorObj::from_parts_for_test(Rc::from("s"), vec![], 0, u64::MAX, u64::MAX);
        let mut budget = ReportBudget::new();
        let r = render_error_for_report(&sat, &mut budget);
        assert_eq!(
            r,
            "s… (error too large to render: weight 18446744073709551615, at least 18446744073709551615 bytes)"
        );
        assert!(r.len() <= FALLBACK_MAX);
        assert_eq!(budget.remaining(), MAX_PRINT_WORK);
        assert_eq!(render_error_for_report(&err("small"), &mut budget), "small");
        assert_eq!(budget.remaining(), MAX_PRINT_WORK - 22);
        // Weight 1 with a saturated byte total: a wrapping sum would make the charge 16 and admit it; saturation keeps
        // the charge at `u64::MAX`, so it falls back and the budget is untouched.
        let one = ErrorObj::from_parts_for_test(Rc::from("w"), vec![], 0, 1, u64::MAX);
        let before = budget.remaining();
        assert_eq!(
            render_error_for_report(&one, &mut budget),
            "w… (error too large to render: weight 1, at least 18446744073709551615 bytes)"
        );
        assert_eq!(budget.remaining(), before);
    }

    #[test]
    fn a_too_deep_error_falls_back_after_its_charge_is_deducted() {
        // The charge is deducted before the rendering, which then finds the error deeper than the print limit.
        let deep = chain(MAX_PRINT_DEPTH + 2);
        let charge = 17 * deep.weight() + deep.text_bytes();
        let mut budget = ReportBudget::new();
        assert!(render_error_for_report(&deep, &mut budget)
            .starts_with("e0… (error too large to render: weight 130"));
        assert_eq!(budget.remaining(), MAX_PRINT_WORK - charge);
    }

    #[test]
    fn print_and_report_use_the_same_error_charge() {
        // For errors across the range — small, at the print limit, over it, saturated — the print precharge adds exactly
        // the charge, and a report admits an error exactly when that charge fits and deducts exactly it.
        let errors = vec![
            err(""),
            err("abc"),
            chain(5),
            err(&"m".repeat((MAX_PRINT_WORK - 17) as usize)),
            err(&"m".repeat((MAX_PRINT_WORK - 16) as usize)),
            Rc::new(ErrorObj::from_parts_for_test(
                Rc::from("s"),
                vec![],
                0,
                1,
                u64::MAX,
            )),
            Rc::new(ErrorObj::from_parts_for_test(
                Rc::from("w"),
                vec![],
                0,
                u64::MAX,
                0,
            )),
        ];
        for e in &errors {
            let c = error_charge(e);
            assert_eq!(
                c,
                e.weight()
                    .saturating_add(e.text_bytes())
                    .saturating_add(e.weight().saturating_mul(16))
            );
            let mut work = PrintWork::default();
            let _ = precharge_error(e, &mut work);
            assert_eq!(work.units, c);
            let mut budget = ReportBudget::new();
            let r = render_error_for_report(e, &mut budget);
            if c <= MAX_PRINT_WORK {
                assert_eq!(budget.remaining(), MAX_PRINT_WORK - c);
                assert!(!r.contains("too large"));
            } else {
                assert_eq!(budget.remaining(), MAX_PRINT_WORK);
                assert!(r.contains("too large"));
            }
        }
    }

    #[test]
    fn composite_printable_structural_form() {
        use pura_bytecode::{EnumVariant, TypeDef};
        let type_defs = vec![
            TypeDef::Record {
                name: "Router".to_string(),
                params: vec![],
                fields: vec![
                    ("hostname".to_string(), TypeExpr::Prim(PrimTy::Str)),
                    ("asn".to_string(), TypeExpr::Prim(PrimTy::Int)),
                ],
                visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
            },
            TypeDef::Enum {
                name: "Status".to_string(),
                params: vec![],
                variants: vec![
                    EnumVariant {
                        name: "Off".to_string(),
                        payloads: vec![],
                    },
                    EnumVariant {
                        name: "On".to_string(),
                        payloads: vec![TypeExpr::Prim(PrimTy::Int)],
                    },
                ],
                intrinsic: None,
            },
        ];
        // v4: a composite's type_idx is its TypeInstanceId; map each via the module instance table
        // (one App(i, []) per type def, so instance id == type-def index).
        let instances = vec![
            ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![],
            }),
            ClosedEntry::Instance(InstanceEntry {
                base: 1,
                args: vec![],
            }),
        ];
        // Record: fields in declaration order; nested String is quoted+escaped.
        let rec = vcomp(0, 0, vec![vstr("CORE-01"), Value::Int(65001)]);
        assert_eq!(
            format_printable(&rec, &type_defs, &instances).unwrap(),
            "Router { hostname: \"CORE-01\", asn: 65001 }"
        );
        // Enum with payload / without payload.
        let on = vcomp(1, 1, vec![Value::Int(7)]);
        assert_eq!(
            format_printable(&on, &type_defs, &instances).unwrap(),
            "Status::On(7)"
        );
        let off = vcomp(1, 0, vec![]);
        assert_eq!(
            format_printable(&off, &type_defs, &instances).unwrap(),
            "Status::Off"
        );
        // A top-level String stays unquoted (M0), while nested is quoted (above).
        assert_eq!(
            format_printable(&vstr("x\"y"), &type_defs, &instances).unwrap(),
            "x\"y"
        );
    }

    /// A record definition with the given `(name, private)` fields, all of type `Int`.
    fn record_def(name: &str, fields: &[(&str, bool)]) -> TypeDef {
        TypeDef::Record {
            name: name.to_string(),
            params: vec![],
            fields: fields
                .iter()
                .map(|(f, _)| ((*f).to_string(), TypeExpr::Prim(PrimTy::Int)))
                .collect(),
            visibility: pura_bytecode::FieldVisibility::from_private_flags(
                fields.iter().map(|(_, p)| *p),
            ),
        }
    }

    /// One instance per type definition (instance id == type-definition index).
    fn identity_instances(n: u32) -> Vec<ClosedEntry> {
        (0..n)
            .map(|base| ClosedEntry::Instance(InstanceEntry { base, args: vec![] }))
            .collect()
    }

    #[test]
    fn private_fields_print_as_an_ellipsis_after_the_public_fields() {
        let defs = vec![
            record_def("Mixed", &[("a", false), ("secret", true), ("b", false)]),
            record_def("Hidden", &[("x", true), ("y", true)]),
            record_def("Open", &[("p", false), ("q", false)]),
            record_def("Tail", &[("secret", true), ("z", false)]),
        ];
        let inst = identity_instances(4);
        let mixed = vcomp(0, 0, vec![Value::Int(1), Value::Int(2), Value::Int(3)]);
        assert_eq!(
            format_printable(&mixed, &defs, &inst).unwrap(),
            "Mixed { a: 1, b: 3, .. }"
        );
        let hidden = vcomp(1, 0, vec![Value::Int(1), Value::Int(2)]);
        assert_eq!(
            format_printable(&hidden, &defs, &inst).unwrap(),
            "Hidden { .. }"
        );
        // No private field: unchanged rendering.
        let open = vcomp(2, 0, vec![Value::Int(1), Value::Int(2)]);
        assert_eq!(
            format_printable(&open, &defs, &inst).unwrap(),
            "Open { p: 1, q: 2 }"
        );
        // A private field before a public one.
        let tail = vcomp(3, 0, vec![Value::Int(9), Value::Int(4)]);
        assert_eq!(
            format_printable(&tail, &defs, &inst).unwrap(),
            "Tail { z: 4, .. }"
        );
    }

    #[test]
    fn a_private_field_value_is_never_visited() {
        // The private field holds a value that cannot be printed (a cell, refused when visited): printing the record
        // succeeds only because the value is not visited.
        let defs = vec![record_def("Guarded", &[("shown", false), ("cell", true)])];
        let inst = identity_instances(1);
        let cell = with_heap(|h| alloc_or_release(h, HObj::Cell(Value::Int(5))).unwrap());
        let g = vcomp(0, 0, vec![Value::Int(7), cell]);
        assert_eq!(
            format_printable(&g, &defs, &inst).unwrap(),
            "Guarded { shown: 7, .. }"
        );
        // The same layout with the field public visits the cell and is refused.
        let open = vec![record_def("Guarded", &[("shown", false), ("cell", false)])];
        let cell = with_heap(|h| alloc_or_release(h, HObj::Cell(Value::Int(5))).unwrap());
        let g = vcomp(0, 0, vec![Value::Int(7), cell]);
        assert_eq!(
            format_printable(&g, &open, &inst),
            Err(NativeFailure::NotPrintable { found: ValTy::Cell })
        );
    }

    #[test]
    fn private_fields_cost_no_print_work_at_the_limit() {
        // `P { a, b, priv c }` with `a`, `b` and `c` all sharing the level below: a level costs 1 + 2 × (level below)
        // units when `c` is skipped, so level 19 costs 2^20 − 1 units. Wrapped in `W { x }` it is exactly
        // `MAX_PRINT_WORK` (accepted); in `W2 { x, y }` one unit more (refused). Visiting `c`, or charging it even one
        // unit, would exceed the limit at both sizes.
        let defs = vec![
            record_def("P", &[("a", false), ("b", false), ("c", true)]),
            record_def("W", &[("x", false)]),
            record_def("W2", &[("x", false), ("y", false)]),
        ];
        let inst = identity_instances(3);
        let mut v = Value::Int(1);
        for _ in 0..19 {
            let (b, c) = (dup(&v), dup(&v));
            v = vcomp(0, 0, vec![v, b, c]);
        }
        let at = vcomp(1, 0, vec![dup(&v)]);
        let text = format_printable(&at, &defs, &inst).expect("exactly at the work limit");
        assert!(text.starts_with("W { x: P { a: P { a: "));
        assert!(text.ends_with(", .. }, .. } }"));
        // 2^19 leaves `1` and 2^19 − 1 records `P { a: _, b: _, .. }` (18 bytes each), inside `W { x: _ }`.
        assert_eq!(text.len(), (1 << 19) + 18 * ((1 << 19) - 1) + 9);
        let over = vcomp(2, 0, vec![v, Value::Int(0)]);
        assert_eq!(
            format_printable(&over, &defs, &inst),
            Err(NativeFailure::FormatLimitExceeded)
        );
    }

    // ---- output-byte accounting (shared subtrees, byte budget, output steps, atomicity, storage failure) ----------

    /// One record definition `P { a, b }` and its instance (instance id 0), for shared-subtree values.
    fn pair_type() -> (Vec<TypeDef>, Vec<ClosedEntry>) {
        let defs = vec![TypeDef::Record {
            name: "P".to_string(),
            params: vec![],
            fields: vec![
                ("a".to_string(), TypeExpr::Prim(PrimTy::Str)),
                ("b".to_string(), TypeExpr::Prim(PrimTy::Str)),
            ],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        }];
        let inst = vec![ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![],
        })];
        (defs, inst)
    }

    fn dup(v: &Value) -> Value {
        with_heap(|h| v.dup(h).unwrap())
    }

    /// `levels` nested `P { a: x, b: x }` sharing one subtree per level: `levels + 1` heap objects whose rendering
    /// repeats the leaf string `2^levels` times.
    fn shared_dag(leaf: &str, levels: u32) -> Value {
        let mut v = vstr(leaf);
        for _ in 0..levels {
            let w = dup(&v);
            v = vcomp(0, 0, vec![v, w]);
        }
        v
    }

    /// The quoted form of `s` as rendered for a nested string (reference definition for the tests).
    fn quoted(s: &str) -> String {
        let mut q = String::from("\"");
        for c in s.chars() {
            match c {
                '"' => q.push_str("\\\""),
                '\\' => q.push_str("\\\\"),
                '\n' => q.push_str("\\n"),
                '\r' => q.push_str("\\r"),
                '\t' => q.push_str("\\t"),
                c if (c as u32) < 0x20 => q.push_str(&format!("\\u{{{:x}}}", c as u32)),
                c => q.push(c),
            }
        }
        q.push('"');
        q
    }

    /// Prints `args` with a counting step charger; returns the result, the output and the steps charged.
    fn print_counted(
        args: &[Value],
        defs: &[TypeDef],
        inst: &[ClosedEntry],
        limit: Option<u64>,
    ) -> (Result<Value, NativeFailure>, String, u64) {
        let mut out: Vec<u8> = Vec::new();
        let mut steps = 0u64;
        let res = with_heap(|h| {
            print_args(args, h, defs, inst, &mut out, |n| {
                let next = steps.checked_add(n).ok_or(NativeFailure::StepBudget)?;
                if limit.is_some_and(|l| next > l) {
                    return Err(NativeFailure::StepBudget);
                }
                steps = next;
                Ok(())
            })
        });
        (res, String::from_utf8(out).unwrap(), steps)
    }

    #[test]
    fn a_shared_subtree_graph_is_refused_by_rendered_bytes_not_by_node_count() {
        // 16 levels sharing one 1 KiB string: 17 heap objects and 2^17 - 1 visited values (within MAX_PRINT_WORK),
        // but 2^16 renderings of the leaf (more than 64 MiB): refused before the budget is exceeded, nothing written.
        let (defs, inst) = pair_type();
        let leaf = "x".repeat(1024);
        let v = shared_dag(&leaf, 16);
        let (res, out, _) = print_counted(&[v], &defs, &inst, None);
        assert_eq!(res.unwrap_err(), NativeFailure::FormatLimitExceeded);
        assert_eq!(out, "", "a refused argument writes nothing");
        // A small shared graph still renders every occurrence, exactly as before.
        let v = shared_dag("s", 2);
        assert_eq!(
            format_printable(&v, &defs, &inst).unwrap(),
            "P { a: P { a: \"s\", b: \"s\" }, b: P { a: \"s\", b: \"s\" } }"
        );
    }

    #[test]
    fn the_byte_budget_is_exact_at_its_limit() {
        // A record `P { a: "…", b: "" }` renders as `P { a: ` + quoted + `, b: "" }`: 17 bytes plus the string.
        let (defs, inst) = pair_type();
        let fixed = "P { a: \"\", b: \"\" }".len() as u64;
        let fits = (MAX_PRINT_BYTES - fixed) as usize;
        for (len, ok) in [(fits, true), (fits + 1, false)] {
            let v = vcomp(0, 0, vec![vstr(&"y".repeat(len)), vstr("")]);
            let r = format_printable(&v, &defs, &inst);
            if ok {
                assert_eq!(r.unwrap().len() as u64, MAX_PRINT_BYTES);
            } else {
                assert_eq!(r.unwrap_err(), NativeFailure::FormatLimitExceeded);
            }
        }
    }

    #[test]
    fn escaped_strings_are_charged_at_their_escaped_length() {
        let (defs, inst) = pair_type();
        // Every kind of escape, rendered exactly as the reference definition.
        let mixed = "a\"b\\c\nd\re\tf\u{1}g\u{1f}h é 日";
        let v = vcomp(0, 0, vec![vstr(mixed), vstr("")]);
        assert_eq!(
            format_printable(&v, &defs, &inst).unwrap(),
            format!("P {{ a: {}, b: \"\" }}", quoted(mixed))
        );
        for c in mixed.chars() {
            assert_eq!(escaped_len(c), quoted(&c.to_string()).len() - 2, "{c:?}");
        }
        // A string of `\u{1}` (1 byte, 5 escaped bytes) at the exact limit, and one character over it.
        let fixed = "P { a: \"\", b: \"\" }".len() as u64;
        let n = ((MAX_PRINT_BYTES - fixed) / 5) as usize;
        let slack = (MAX_PRINT_BYTES - fixed - 5 * n as u64) as usize;
        let at = "\u{1}".repeat(n) + &"z".repeat(slack);
        let v = vcomp(0, 0, vec![vstr(&at), vstr("")]);
        assert_eq!(
            format_printable(&v, &defs, &inst).unwrap().len() as u64,
            MAX_PRINT_BYTES
        );
        let over = "\u{1}".repeat(n) + &"z".repeat(slack + 1);
        let v = vcomp(0, 0, vec![vstr(&over), vstr("")]);
        assert_eq!(
            format_printable(&v, &defs, &inst).unwrap_err(),
            NativeFailure::FormatLimitExceeded
        );
    }

    #[test]
    fn output_volume_is_charged_per_started_block_before_the_write() {
        // Top-level strings (written directly): the first 64-byte block is covered by the instruction's argument step;
        // each further started block costs one step: 0..=64 bytes → 0, 65..=128 → 1, 129 → 2.
        for (len, want) in [(0usize, 0u64), (1, 0), (64, 0), (65, 1), (128, 1), (129, 2)] {
            let (res, out, steps) = print_counted(&[vstr(&"q".repeat(len))], &[], &[], None);
            assert!(res.is_ok());
            assert_eq!(out.len(), len + 1);
            assert_eq!(steps, want, "len {len}");
        }
        // Formatted arguments: the same rule on the rendered bytes (`P { a: "…", b: "" }`: `fixed` bytes plus the
        // string), at the block boundaries 64/65 and 128/129.
        let (defs, inst) = pair_type();
        let fixed = "P { a: \"\", b: \"\" }".len();
        // Larger totals check that the count follows the output, not the storage growth (64, 128, 256, … bytes).
        for (total, want) in [
            (64usize, 0u64),
            (65, 1),
            (128, 1),
            (129, 2),
            (1000, 15),
            (4096, 63),
        ] {
            let len = total - fixed;
            let v = vcomp(0, 0, vec![vstr(&"w".repeat(len)), vstr("")]);
            let (res, out, steps) = print_counted(&[v], &defs, &inst, None);
            assert!(res.is_ok());
            assert_eq!(out.len(), total + 1);
            assert_eq!(steps, want, "total {total}");
        }
        // One step short: the charge fails before anything is written (top-level string and formatted value).
        let (res, out, _) = print_counted(&[vstr(&"q".repeat(129))], &[], &[], Some(1));
        assert_eq!(res.unwrap_err(), NativeFailure::StepBudget);
        assert_eq!(out, "");
        let v = vcomp(0, 0, vec![vstr(&"w".repeat(112)), vstr("")]);
        let (res, out, steps) = print_counted(&[v], &defs, &inst, Some(1));
        assert_eq!(res.unwrap_err(), NativeFailure::StepBudget);
        assert_eq!(out, "");
        assert_eq!(
            steps, 1,
            "only the blocks admitted before the refusal were charged"
        );
    }

    /// Runs `f` and returns its result with the number of string bytes scanned for escapes meanwhile.
    fn scanned<T>(f: impl FnOnce() -> T) -> (T, u64) {
        SCANNED_BYTES.with(|c| c.set(0));
        let r = f();
        (r, SCANNED_BYTES.with(std::cell::Cell::get))
    }

    #[test]
    fn an_oversized_nested_string_is_refused_before_it_is_scanned() {
        // A nested string whose raw length alone exceeds the byte budget: refused with no escape scan at all.
        let (defs, inst) = pair_type();
        let v = vcomp(
            0,
            0,
            vec![vstr(&"\"".repeat(MAX_PRINT_BYTES as usize)), vstr("")],
        );
        let ((res, out, _), n) = scanned(|| print_counted(&[v], &defs, &inst, None));
        assert_eq!(res.unwrap_err(), NativeFailure::FormatLimitExceeded);
        assert_eq!(out, "");
        assert_eq!(n, 0, "no byte of an oversized string is scanned");
        // Control: a string that fits is scanned exactly once.
        let v = vcomp(0, 0, vec![vstr("ab\"c"), vstr("")]);
        let ((res, _, _), n) = scanned(|| print_counted(&[v], &defs, &inst, None));
        assert!(res.is_ok());
        assert_eq!(n, 4);
    }

    #[test]
    fn a_nested_string_is_not_scanned_before_its_output_steps_are_paid() {
        // A 1 MiB nested string under a budget of 100 output steps: the steps of its minimum length (about 16 Ki)
        // cannot be paid, so it is refused before the scan; with an exact budget it is scanned and written.
        let (defs, inst) = pair_type();
        let s = "e".repeat(1 << 20);
        let v = vcomp(0, 0, vec![vstr(&s), vstr("")]);
        let ((res, out, steps), n) = scanned(|| print_counted(&[dup(&v)], &defs, &inst, Some(100)));
        assert_eq!(res.unwrap_err(), NativeFailure::StepBudget);
        assert_eq!(out, "");
        assert_eq!(n, 0, "the scan never runs ahead of the paid steps");
        assert!(steps <= 100);
        // The exact budget for the whole argument (`P { a: "…", b: "" }`: 18 bytes plus the string) succeeds; one less
        // fails, still before writing anything.
        let need = output_steps((s.len() + 18) as u64);
        let ((res, _, steps), _) = scanned(|| print_counted(&[dup(&v)], &defs, &inst, Some(need)));
        assert!(res.is_ok());
        assert_eq!(steps, need);
        let ((res, out, _), _) = scanned(|| print_counted(&[v], &defs, &inst, Some(need - 1)));
        assert_eq!(res.unwrap_err(), NativeFailure::StepBudget);
        assert_eq!(out, "");
    }

    #[test]
    fn escaped_surplus_is_charged_once_on_top_of_the_minimum() {
        // A nested string of 100 quotes renders as 200 escaped bytes: the minimum (102) and then the surplus (98) are
        // admitted separately, and the steps match the final length exactly (no double charge).
        let (defs, inst) = pair_type();
        let v = vcomp(0, 0, vec![vstr(&"\"".repeat(100)), vstr("")]);
        let (res, out, steps) = print_counted(&[v], &defs, &inst, None);
        assert!(res.is_ok());
        let len = (out.len() - 1) as u64;
        assert_eq!(len, 100 * 2 + 18);
        assert_eq!(steps, output_steps(len));
    }

    #[test]
    fn small_appends_are_charged_per_output_block_not_per_storage_growth() {
        // 600 appends of 2 bytes: the storage grows at 64, 128, 256, 512 and 1024 bytes, but the output steps follow
        // the bytes produced (output_steps(1200) = 18), each charged before the block's first byte.
        let mut steps = 0u64;
        let mut charge = |n: u64| {
            steps += n;
            Ok(())
        };
        let mut buf = FmtBuf::new(&mut charge);
        for i in 1..=600u64 {
            buf.put("ab").unwrap();
            assert_eq!(buf.steps_charged, output_steps(2 * i), "after {i} appends");
        }
        drop(buf);
        assert_eq!(steps, 18);
    }

    #[test]
    fn a_refused_argument_writes_nothing_and_earlier_arguments_stay_written() {
        let (defs, inst) = pair_type();
        let big = shared_dag(&"x".repeat(1024), 16);
        let (res, out, _) = print_counted(&[vstr("first"), Value::Int(2), big], &defs, &inst, None);
        assert_eq!(res.unwrap_err(), NativeFailure::FormatLimitExceeded);
        assert_eq!(
            out, "first 2",
            "no separator, no partial text and no newline for the refused argument"
        );
    }

    #[test]
    fn a_refused_formatting_reservation_is_a_controlled_failure() {
        let (defs, inst) = pair_type();
        let v = vcomp(0, 0, vec![vstr("a"), vstr("b")]);
        FORCE_FMT_RESERVE_FAILURE.with(|f| f.set(true));
        let (res, out, _) = print_counted(&[vstr("ok"), v], &defs, &inst, None);
        FORCE_FMT_RESERVE_FAILURE.with(|f| f.set(false));
        assert_eq!(res.unwrap_err(), NativeFailure::HeapStorage);
        assert_eq!(
            out, "ok",
            "the top-level string needs no formatting storage"
        );
    }

    #[test]
    fn formatting_storage_never_requests_more_than_the_byte_budget() {
        // 3 MiB appends: geometric growth would request 3, 6, 12 then 24 MiB; every request is clamped to the budget.
        let mut charge = |_: u64| Ok(());
        let mut buf = FmtBuf::new(&mut charge);
        let chunk = "c".repeat(3 << 20);
        for _ in 0..5 {
            buf.put(&chunk).unwrap();
            assert!(
                buf.text.capacity() as u64 <= MAX_PRINT_BYTES,
                "{}",
                buf.text.capacity()
            );
        }
        buf.put(&"c".repeat(1 << 20)).unwrap();
        assert!(buf.text.capacity() as u64 <= MAX_PRINT_BYTES);
        assert_eq!(buf.text.len() as u64, MAX_PRINT_BYTES);
        assert_eq!(
            buf.put("c").unwrap_err(),
            NativeFailure::FormatLimitExceeded
        );
        assert_eq!(
            buf.text.len() as u64,
            MAX_PRINT_BYTES,
            "a refused append leaves the text unchanged"
        );
    }

    #[test]
    fn print_formats_per_contract() {
        assert_eq!(print_to_string(&[]).unwrap(), "\n"); // empty line
        assert_eq!(print_to_string(&[Value::Int(-7)]).unwrap(), "-7\n");
        assert_eq!(
            print_to_string(&[Value::Bool(true), Value::Bool(false)]).unwrap(),
            "true false\n"
        );
        assert_eq!(
            print_to_string(&[vstr("héllo 日本")]).unwrap(),
            "héllo 日本\n"
        );
        assert_eq!(
            print_to_string(&[Value::Int(1), vstr("x"), Value::Bool(true)]).unwrap(),
            "1 x true\n"
        );
    }

    #[test]
    fn print_float_special_cases() {
        assert_eq!(print_to_string(&[Value::Float(1.0)]).unwrap(), "1\n");
        assert_eq!(print_to_string(&[Value::Float(1.5)]).unwrap(), "1.5\n");
        assert_eq!(print_to_string(&[Value::Float(-0.0)]).unwrap(), "-0\n");
        assert_eq!(print_to_string(&[Value::Float(0.0)]).unwrap(), "0\n");
        assert_eq!(print_to_string(&[Value::Float(f64::NAN)]).unwrap(), "NaN\n");
        assert_eq!(
            print_to_string(&[Value::Float(f64::INFINITY)]).unwrap(),
            "inf\n"
        );
        assert_eq!(
            print_to_string(&[Value::Float(f64::NEG_INFINITY)]).unwrap(),
            "-inf\n"
        );
    }

    #[test]
    fn print_rejects_non_printable_unit() {
        assert_eq!(
            print_to_string(&[Value::Unit]).unwrap_err(),
            NativeFailure::NotPrintable { found: ValTy::Unit }
        );
    }

    #[test]
    fn print_accepts_every_printable_type_and_rejects_only_unit_r12() {
        // §9.1 boundary, exhaustive over `Value`: each printable variant is accepted on its own, and
        // `Unit` — the sole non-printable variant — is the only one rejected. This pins the native
        // responsibility matrix: `print` formats exactly the §9.1 set at point of use, nothing
        // wider, nothing narrower.
        for v in [
            Value::Int(0),
            Value::Float(0.0),
            Value::Bool(false),
            vstr(""),
        ] {
            assert!(
                format_printable(&v, &[], &[]).is_ok(),
                "{v:?} is printable per §9.1"
            );
        }
        assert_eq!(
            format_printable(&Value::Unit, &[], &[]).unwrap_err(),
            NativeFailure::NotPrintable { found: ValTy::Unit }
        );
    }

    #[test]
    fn print_rejects_unit_in_any_argument_position_r12() {
        // The check is at point of use, per argument in order — a non-printable argument is rejected
        // wherever it sits, not only first. Leading printable arguments are formatted and written
        // before the failure (external effects are not rolled back), so the controlled
        // `NotPrintable` can follow a partial line.
        // First position: nothing written yet.
        let mut first: Vec<u8> = Vec::new();
        assert_eq!(
            print_impl(&[Value::Unit, Value::Int(1)], &[], &[], &mut first).unwrap_err(),
            NativeFailure::NotPrintable { found: ValTy::Unit }
        );
        assert!(
            first.is_empty(),
            "no printable prefix precedes the first arg"
        );

        // Middle and last positions: the printable prefix (plus its separator) is already written.
        for args in [
            vec![Value::Int(1), Value::Unit, Value::Int(2)],
            vec![Value::Int(1), Value::Int(2), Value::Unit],
        ] {
            let mut buf: Vec<u8> = Vec::new();
            assert_eq!(
                print_impl(&args, &[], &[], &mut buf).unwrap_err(),
                NativeFailure::NotPrintable { found: ValTy::Unit }
            );
            assert!(
                !buf.is_empty() && !buf.ends_with(b"\n"),
                "the printable prefix is written but the terminating newline is not: {buf:?}"
            );
        }
    }

    // ---- output correctness under adverse writers -----------------------------------

    /// A writer that accepts at most `chunk` bytes per call (simulating partial writes), optionally
    /// returning `Interrupted` every other call, and failing after `fail_after` total bytes.
    struct FlakyWriter {
        buf: Vec<u8>,
        chunk: usize,
        interrupt_toggle: bool,
        interrupt: bool,
        fail_after: Option<usize>,
        written: usize,
    }

    impl Write for FlakyWriter {
        fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
            if self.interrupt {
                self.interrupt_toggle = !self.interrupt_toggle;
                if self.interrupt_toggle {
                    return Err(std::io::Error::from(std::io::ErrorKind::Interrupted));
                }
            }
            if let Some(limit) = self.fail_after {
                if self.written >= limit {
                    return Err(std::io::Error::other("broken after partial"));
                }
            }
            let n = self.chunk.min(data.len());
            self.buf.extend_from_slice(&data[..n]);
            self.written += n;
            Ok(n)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    fn flaky(chunk: usize, interrupt: bool, fail_after: Option<usize>) -> FlakyWriter {
        FlakyWriter {
            buf: Vec::new(),
            chunk,
            interrupt_toggle: false,
            interrupt,
            fail_after,
            written: 0,
        }
    }

    #[test]
    fn partial_writes_still_produce_correct_output() {
        // One byte per call → print must still emit the complete, correct bytes (write_all loops).
        let mut w = flaky(1, false, None);
        print_impl(&[vstr("héllo"), Value::Int(42)], &[], &[], &mut w).unwrap();
        assert_eq!(String::from_utf8(w.buf.clone()).unwrap(), "héllo 42\n");
    }

    #[test]
    fn interrupted_writes_are_retried() {
        // write_all retries on ErrorKind::Interrupted → output completes correctly.
        let mut w = flaky(2, true, None);
        print_impl(&[vstr("日本")], &[], &[], &mut w).unwrap();
        assert_eq!(String::from_utf8(w.buf.clone()).unwrap(), "日本\n");
    }

    #[test]
    fn write_zero_is_a_controlled_failure() {
        // A writer that always accepts 0 bytes → write_all yields WriteZero → controlled failure
        // (never a silent success / infinite loop).
        let mut w = flaky(0, false, None);
        assert_eq!(
            print_impl(&[Value::Int(1)], &[], &[], &mut w).unwrap_err(),
            NativeFailure::OutputWrite
        );
    }

    #[test]
    fn failure_after_partial_write_is_controlled() {
        // Fails after the first 3 bytes → controlled OutputWrite; bytes already written are kept
        // (external effects are not rolled back — documented).
        let mut w = flaky(3, false, Some(3));
        let err = print_impl(&[vstr("abcdef")], &[], &[], &mut w).unwrap_err();
        assert_eq!(err, NativeFailure::OutputWrite);
        assert_eq!(
            &w.buf, b"abc",
            "the partial output that was written is not rolled back"
        );
    }

    #[test]
    fn write_failure_is_controlled() {
        // A writer that always fails → a controlled OutputWrite failure, never a panic.
        struct FailWriter;
        impl Write for FailWriter {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("boom"))
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut w = FailWriter;
        assert_eq!(
            print_impl(&[Value::Int(1)], &[], &[], &mut w).unwrap_err(),
            NativeFailure::OutputWrite
        );
    }

    #[test]
    fn missing_implementation_index_is_none_r12() {
        // An index with no entry yields None (the VM maps this to a controlled NativeNotFound — never
        // a silent success). In normal operation `host.registry() == verified.natives()` makes this
        // unreachable, but the host enforces it defensively.
        let host = NativeHost::with_print();
        let mut sink = std::io::sink();
        let mut handles = HandleTable::new(0);
        let limits = Limits::default();
        let mut steps = 0;
        let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
        let mut ctx = NativeCtx::new(
            &[],
            &[],
            &mut sink,
            ValTy::Unit,
            &mut handles,
            &limits,
            &mut steps,
            None,
            &mut heap,
        );
        assert!(host.call(0, &[], &mut ctx).is_some()); // print exists
        assert!(host.call(5, &[], &mut ctx).is_none()); // out of range → no silent success
    }

    /// The return contract is checked against the context's private declared type (no public
    /// field a native could rewrite); a mismatching result is rejected and released, never leaked.
    #[test]
    fn a_native_cannot_change_its_checked_return_type() {
        let mut host = NativeHost::with_print();
        let sig = *host.registry.get(0).expect("native 0");
        let idx = host.push("forger", sig, |_args, ctx| ctx.new_str(Rc::from("forged")));
        let mut sink = std::io::sink();
        let mut handles = HandleTable::new(0);
        let limits = Limits::default();
        let mut steps = 0;
        let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
        let mut ctx = NativeCtx::new(
            &[],
            &[],
            &mut sink,
            ValTy::Unit,
            &mut handles,
            &limits,
            &mut steps,
            None,
            &mut heap,
        );
        let r = host.call(idx, &[], &mut ctx).expect("registered");
        assert_eq!(
            r,
            Err(NativeFailure::ReturnContract {
                expected: ValTy::Unit,
                found: ValTy::Str
            })
        );
        let _ = &ctx; // last use of the context (it has no drop glue; the borrow ends here)
        assert_eq!(heap.live(), 0, "the rejected result was released");
    }

    /// `wrap` builds an intrinsic `Option`/`Result` value only for an existing variant, with a
    /// payload exactly when the variant has one, of the instantiated payload type; the authoritative declared type is
    /// private (a forged `ctx.ret` changes nothing); every rejection releases the payload (no leak).
    #[test]
    fn wrap_validates_variant_payload_presence_and_instantiated_type() {
        use pura_bytecode::{
            ClosedArg, ClosedEntry, EnumVariant, InstanceEntry, Intrinsic, PrimTy, TypeDef,
            TypeExpr,
        };
        let defs = vec![
            TypeDef::Enum {
                name: "Option".into(),
                params: vec![Default::default()],
                variants: vec![
                    EnumVariant {
                        name: "None".into(),
                        payloads: vec![],
                    },
                    EnumVariant {
                        name: "Some".into(),
                        payloads: vec![TypeExpr::Param(0)],
                    },
                ],
                intrinsic: Some(Intrinsic::Option),
            },
            TypeDef::Enum {
                name: "Result".into(),
                params: vec![Default::default(), Default::default()],
                variants: vec![
                    EnumVariant {
                        name: "Ok".into(),
                        payloads: vec![TypeExpr::Param(0)],
                    },
                    EnumVariant {
                        name: "Err".into(),
                        payloads: vec![TypeExpr::Param(1)],
                    },
                ],
                intrinsic: Some(Intrinsic::Result),
            },
        ];
        // 0: Option<Int>; 1: Result<Option<Int>, Str>; 2: Option<Str>.
        let inst = vec![
            ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![ClosedArg::Prim(PrimTy::Int)],
            }),
            ClosedEntry::Instance(InstanceEntry {
                base: 1,
                args: vec![ClosedArg::Ref(0), ClosedArg::Prim(PrimTy::Str)],
            }),
            ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![ClosedArg::Prim(PrimTy::Str)],
            }),
        ];
        let mut sink = std::io::sink();
        let mut handles = HandleTable::new(0);
        let limits = Limits::default();
        let mut steps = 0;
        let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
        let rc = |expected, found| Err(NativeFailure::ReturnContract { expected, found });
        {
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                ValTy::Composite(0),
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            let opt = ValTy::Composite(0);
            // Valid: None, Some(Int).
            let a = ctx.wrap(0, None).unwrap();
            let b = ctx.wrap(1, Some(Value::Int(7))).unwrap();
            assert_eq!(a.ty(ctx.view()), Ok(opt));
            ctx.discard(a);
            ctx.discard(b);
            // Malformed variant, missing payload, surplus payload, wrong instantiated type (Bool, then a heap string).
            assert_eq!(ctx.wrap(2, None), rc(opt, ValTy::Unit));
            assert_eq!(ctx.wrap(1, None), rc(opt, ValTy::Unit));
            assert_eq!(ctx.wrap(0, Some(Value::Int(1))), rc(opt, ValTy::Int));
            assert_eq!(ctx.wrap(1, Some(Value::Bool(true))), rc(opt, ValTy::Bool));
            let s = ctx.new_str(Rc::from("x")).unwrap();
            assert_eq!(
                ctx.wrap(1, Some(s)),
                rc(opt, ValTy::Str),
                "the rejected heap payload is released"
            );
            // The declared type and tables are private (a forged `ret` or redirected `instances` no longer compiles);
            // wrap builds and accepts only the declared type.
            let s = ctx.new_str(Rc::from("y")).unwrap();
            assert_eq!(ctx.wrap(1, Some(s)), rc(opt, ValTy::Str));
            let c = ctx.wrap(1, Some(Value::Int(3))).unwrap();
            assert_eq!(c.ty(ctx.view()), Ok(opt), "built as the declared type");
            ctx.discard(c);
        }
        {
            // Nested substitution: Result<Option<Int>, Str>.
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                ValTy::Composite(1),
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            let (mut sink2, mut handles2, mut steps2) = (std::io::sink(), HandleTable::new(0), 0);
            let some = {
                let mut inner = NativeCtx::new(
                    &defs,
                    &inst,
                    &mut sink2,
                    ValTy::Composite(0),
                    &mut handles2,
                    &limits,
                    &mut steps2,
                    None,
                    ctx.heap_for_test(),
                );
                inner.wrap(1, Some(Value::Int(5))).unwrap()
            };
            let ok = ctx.wrap(0, Some(some)).unwrap();
            assert_eq!(ok.ty(ctx.view()), Ok(ValTy::Composite(1)));
            ctx.discard(ok);
            let e = ctx.new_str(Rc::from("e")).unwrap();
            let err = ctx.wrap(1, Some(e)).unwrap();
            ctx.discard(err);
            assert_eq!(
                ctx.wrap(0, Some(Value::Int(5))),
                rc(ValTy::Composite(1), ValTy::Int),
                "Ok needs Option<Int>"
            );
        }
        // A non-intrinsic or non-composite declared type builds nothing.
        {
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                ValTy::Int,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            assert_eq!(ctx.wrap(0, None), rc(ValTy::Int, ValTy::Unit));
        }
        assert_eq!(heap.live(), 0, "no rejection leaked");
    }

    /// `wrap` failure paths — wrong handle type, object-limit allocation failure, a stale heap payload
    /// and a latched integrity fault — reject without leaking: heap payloads are released and a resource handle's slot
    /// is freed with its state dropped immediately (not left occupied until run-end teardown). The interpreter's
    /// return check frees a rejected handle result the same way.
    #[test]
    fn wrap_failures_free_handle_slots_and_release_payloads() {
        use pura_bytecode::{
            ClosedArg, ClosedEntry, EnumVariant, InstanceEntry, Intrinsic, PrimTy, TypeDef,
            TypeExpr,
        };
        use std::cell::Cell;
        struct Res(Rc<Cell<u32>>);
        impl Drop for Res {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        let defs = vec![TypeDef::Enum {
            name: "Option".into(),
            params: vec![Default::default()],
            variants: vec![
                EnumVariant {
                    name: "None".into(),
                    payloads: vec![],
                },
                EnumVariant {
                    name: "Some".into(),
                    payloads: vec![TypeExpr::Param(0)],
                },
            ],
            intrinsic: Some(Intrinsic::Option),
        }];
        // 0: Option<Handle(0)>.
        let inst = vec![ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Handle(0))],
        })];
        let opt = ValTy::Composite(0);
        let dropped = Rc::new(Cell::new(0));
        let limits = Limits::default();
        let mut sink = std::io::sink();
        let mut steps = 0;
        let mut handles = HandleTable::new(4);
        let occupy = |handles: &mut HandleTable, ty: u16| {
            let r = handles.reserve().unwrap();
            handles.occupy(r, ty, Box::new(Res(dropped.clone())))
        };
        let occupy_ctx = |ctx: &mut NativeCtx<'_>, ty: u16| {
            let r = ctx.handle_reserve().unwrap();
            ctx.handle_occupy(r, ty, Box::new(Res(dropped.clone())))
        };
        // Wrong handle type (Handle(1) for Option<Handle(0)>): rejected, slot freed, state dropped.
        {
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                opt,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            let h = occupy_ctx(&mut ctx, 1);
            assert_eq!(
                ctx.wrap(1, Some(Value::Handle(h))),
                Err(NativeFailure::ReturnContract {
                    expected: opt,
                    found: ValTy::Handle(1)
                })
            );
        }
        assert_eq!((handles.live(), dropped.get()), (0, 1));
        // Allocation failure (object limit 0): rejected, slot freed, state dropped.
        {
            let mut heap = crate::value::new_heap(0, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                opt,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            let h = occupy_ctx(&mut ctx, 0);
            assert_eq!(
                ctx.wrap(1, Some(Value::Handle(h))),
                Err(NativeFailure::HeapObjectLimit)
            );
        }
        assert_eq!((handles.live(), dropped.get()), (0, 2));
        // A stale heap payload: integrity fault (latched), nothing leaked; afterwards every wrap fails closed and a
        // handle payload is still freed.
        {
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            let s = crate::value::alloc_or_release(&mut heap, HObj::Str(Rc::from("x"))).unwrap();
            let Value::Obj(sh) = &s else { unreachable!() };
            let stale = Value::Obj(sh.clone_for_test());
            s.release(&mut heap);
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                opt,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            let h = occupy_ctx(&mut ctx, 0);
            let _g = crate::rheap::lenient_scope();
            assert_eq!(ctx.wrap(1, Some(stale)), Err(NativeFailure::HeapIntegrity));
            assert!(ctx.view().fault(), "the stale payload latched the fault");
            assert_eq!(
                ctx.wrap(1, Some(Value::Handle(h))),
                Err(NativeFailure::HeapIntegrity)
            );
            assert_eq!(ctx.wrap(0, None), Err(NativeFailure::HeapIntegrity));
        }
        assert_eq!((handles.live(), dropped.get()), (0, 3));
        // End to end through the return check: a native returning a raw handle where `Unit` is declared.
        {
            let mut host = NativeHost::with_print();
            let sig = *host.registry.get(0).expect("native 0");
            let d = dropped.clone();
            let idx = host.push("leaky", sig, move |_args, ctx| {
                let r = ctx.handle_reserve().unwrap();
                Ok(Value::Handle(ctx.handle_occupy(
                    r,
                    0,
                    Box::new(Res(d.clone())),
                )))
            });
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                ValTy::Unit,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            assert_eq!(
                host.call(idx, &[], &mut ctx).expect("registered"),
                Err(NativeFailure::ReturnContract {
                    expected: ValTy::Unit,
                    found: ValTy::Handle(0)
                })
            );
        }
        assert_eq!((handles.live(), dropped.get()), (0, 4));
        // A pre-existing handle (issued before the call, e.g. an argument echoed back with the wrong type) is not
        // freed by the rejection: the program may still hold it.
        {
            let h = occupy(&mut handles, 1);
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                opt,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            assert!(ctx.wrap(1, Some(Value::Handle(h))).is_err());
            let _ = &ctx; // last use of the context (it has no drop glue; the borrow ends here)
            assert_eq!(handles.live(), 1, "pre-existing handle kept");
            let _ = handles.release(h);
        }
        assert_eq!((handles.live(), dropped.get()), (0, 5));
        // A native echoing its argument handle with the wrong type through the return check, and a
        // pre-existing handle on the allocation-failure path, are both left alone (the program still holds them).
        let h = occupy(&mut handles, 0);
        {
            let mut host = NativeHost::with_print();
            let sig = *host.registry.get(0).expect("native 0");
            let idx = host.push("echo", sig, |args, _ctx| match args[0] {
                Value::Handle(h) => Ok(Value::Handle(h)),
                _ => Ok(Value::Unit),
            });
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                ValTy::Unit,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            assert!(host
                .call(idx, &[Value::Handle(h)], &mut ctx)
                .expect("registered")
                .is_err());
        }
        assert_eq!(handles.live(), 1, "echoed argument handle kept");
        {
            let mut heap = crate::value::new_heap(0, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                opt,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            assert_eq!(
                ctx.wrap(1, Some(Value::Handle(h))),
                Err(NativeFailure::HeapObjectLimit)
            );
        }
        assert_eq!(
            handles.live(),
            1,
            "pre-existing handle kept on allocation failure"
        );
        let _ = handles.release(h);
        assert_eq!((handles.live(), dropped.get()), (0, 6));
    }

    /// A native's rejected result never frees a handle the program may still hold, and never frees a later occupant of
    /// a reused slot. Three paths, each checking the live-handle count and that no resource state was dropped:
    /// (1) an argument handle echoed back where `Unit` is declared fails with the exact `ReturnContract` error and the
    /// handle stays live; (2) with a heap integrity fault latched, wrapping a pre-existing handle fails with
    /// `HeapIntegrity` and the handle stays live; (3) a stale handle (its slot released and reoccupied, by the program
    /// before the call or by the native during it) frees nothing when discarded: the new occupant stays live.
    #[test]
    fn rejected_results_keep_pre_existing_and_reoccupied_handles() {
        use pura_bytecode::{
            ClosedArg, ClosedEntry, EnumVariant, InstanceEntry, Intrinsic, PrimTy, TypeDef,
            TypeExpr,
        };
        use std::cell::Cell;
        struct Res(Rc<Cell<u32>>);
        impl Drop for Res {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        let defs = vec![TypeDef::Enum {
            name: "Option".into(),
            params: vec![Default::default()],
            variants: vec![
                EnumVariant {
                    name: "None".into(),
                    payloads: vec![],
                },
                EnumVariant {
                    name: "Some".into(),
                    payloads: vec![TypeExpr::Param(0)],
                },
            ],
            intrinsic: Some(Intrinsic::Option),
        }];
        let inst = vec![ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Handle(0))],
        })];
        let opt = ValTy::Composite(0);
        let dropped = Rc::new(Cell::new(0));
        let limits = Limits::default();
        let mut sink = std::io::sink();
        let mut steps = 0;
        let mut handles = HandleTable::new(4);
        let occupy = |handles: &mut HandleTable| {
            let r = handles.reserve().unwrap();
            handles.occupy(r, 0, Box::new(Res(dropped.clone())))
        };

        // (1) Echo: exact error, handle kept, nothing dropped.
        let h = occupy(&mut handles);
        {
            let mut host = NativeHost::with_print();
            let sig = *host.registry.get(0).expect("native 0");
            let idx = host.push("echo", sig, |args, _ctx| match args[0] {
                Value::Handle(h) => Ok(Value::Handle(h)),
                _ => Ok(Value::Unit),
            });
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                ValTy::Unit,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            assert_eq!(
                host.call(idx, &[Value::Handle(h)], &mut ctx)
                    .expect("registered"),
                Err(NativeFailure::ReturnContract {
                    expected: ValTy::Unit,
                    found: ValTy::Handle(0)
                })
            );
        }
        assert_eq!(
            (handles.live(), dropped.get()),
            (1, 0),
            "echoed handle kept"
        );

        // (2) Latched integrity fault: wrapping the pre-existing handle refuses and keeps it.
        {
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            heap.latch_for_test();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                opt,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            assert_eq!(
                ctx.wrap(1, Some(Value::Handle(h))),
                Err(NativeFailure::HeapIntegrity)
            );
        }
        assert_eq!(
            (handles.live(), dropped.get()),
            (1, 0),
            "pre-existing handle kept on a latched fault"
        );

        // (3a) Slot reoccupied before the call: discarding the stale handle frees nothing.
        let stale = h;
        let _ = handles.release(stale).expect("live");
        assert_eq!(dropped.get(), 1);
        let reused = occupy(&mut handles);
        assert_eq!(reused.slot, stale.slot, "the freed slot is reused");
        {
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                ValTy::Unit,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            ctx.discard(Value::Handle(stale));
        }
        assert_eq!(
            (handles.live(), dropped.get()),
            (1, 1),
            "the slot's new occupant is kept"
        );

        // (3b) Slot reoccupied during the call (issued by the native, so newer than the call's epoch): discarding the
        // stale handle still frees nothing; only the native's own handle, if discarded by identity, would be freed.
        let _ = handles.release(reused).expect("live");
        assert_eq!(dropped.get(), 2);
        {
            let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
            let mut ctx = NativeCtx::new(
                &defs,
                &inst,
                &mut sink,
                ValTy::Unit,
                &mut handles,
                &limits,
                &mut steps,
                None,
                &mut heap,
            );
            let r = ctx.handle_reserve().unwrap();
            let fresh = ctx.handle_occupy(r, 0, Box::new(Res(dropped.clone())));
            assert_eq!(fresh.slot, reused.slot);
            ctx.discard(Value::Handle(reused));
            ctx.discard(Value::Handle(stale));
            assert_eq!(dropped.get(), 2, "stale handles freed nothing");
            ctx.discard(Value::Handle(fresh));
            assert_eq!(dropped.get(), 3, "the native's own fresh handle is freed");
        }
        assert_eq!(handles.live(), 0);
    }

    #[test]
    fn host_registry_matches_entries() {
        let host = NativeHost::with_print();
        assert_eq!(host.len(), 1);
        let reg = host.registry();
        assert_eq!(reg.len(), 1);
        assert_eq!(
            reg.get(0),
            Some(&NativeSig {
                arity: NativeArity::AtLeast(0),
                ret: NativeRet::Val(ValTy::Unit),
                arg_caps: CapabilityBits::PRINTABLE,
            })
        );
        assert!(NativeHost::new().registry().is_empty());
    }
}

/// The entries of the leaf natives. Each leaf implementation takes only the leaf capability
/// (`&mut LeafCtx`); its entry is a trampoline with the plain native signature, so the host dispatches leaf and plain
/// natives through the same `Impl::Function` arm (no extra dispatch arm on the call path). `LeafEntry`'s field is
/// private to this module and the only constructor is the `leaf!` macro below, which type-checks its argument as a leaf
/// implementation: outside this module a general function cannot be bound as a leaf.
mod leaf_entries {
    use super::collections as c;
    use super::{ctx, NativeCtx, NativeFailure, NativeFn, Value};
    #[allow(unused_imports)]
    use super::{
        error_message, error_new, error_omitted_count, error_secondary, error_secondary_count,
        test_glob, test_half, test_lookup, test_path_of, test_path_text, test_split, test_tag_of,
        test_tag_text,
    };

    /// A leaf native's entry point (constructed only by `leaf!`).
    #[derive(Clone, Copy)]
    pub(super) struct LeafEntry(NativeFn);
    impl LeafEntry {
        pub(super) const fn entry(self) -> NativeFn {
            self.0
        }
    }
    macro_rules! leaf {
        ($name:ident, $f:path) => {
            pub(super) const $name: LeafEntry = {
                fn entry(args: &[Value], cx: &mut NativeCtx<'_>) -> Result<Value, NativeFailure> {
                    $f(args, &mut ctx::LeafCtx::new(cx))
                }
                LeafEntry(entry)
            };
        };
    }
    leaf!(ERROR, error_new);
    leaf!(ERRORMESSAGE, error_message);
    leaf!(ERRORSECONDARYCOUNT, error_secondary_count);
    leaf!(ERRORSECONDARY, error_secondary);
    leaf!(ERROROMITTEDCOUNT, error_omitted_count);
    leaf!(LISTREMOVE, c::list_remove);
    leaf!(LISTGET, c::list_get);
    leaf!(LISTCLEAR, c::list_clear);
    leaf!(LISTCLONE, c::list_clone);
    leaf!(MAPGET, c::map_get);
    leaf!(MAPINSERT, c::map_insert);
    leaf!(MAPREMOVE, c::map_remove);
    leaf!(MAPCLEAR, c::map_clear);
    leaf!(MAPCLONE, c::map_clone);
    leaf!(SETFROM, c::set_from);
    leaf!(SETCLEAR, c::set_clear);
    leaf!(SETCLONE, c::set_clone);
    leaf!(TESTSPLIT, test_split);
    leaf!(TESTLOOKUP, test_lookup);
    leaf!(TESTHALF, test_half);
    leaf!(TESTGLOB, test_glob);
    leaf!(TESTPATHOF, test_path_of);
    leaf!(TESTPATHTEXT, test_path_text);
    leaf!(TESTTAGOF, test_tag_of);
    leaf!(TESTTAGTEXT, test_tag_text);
}

#[cfg(test)]
mod opaque_arg_tests {
    use super::*;

    /// A native reads an opaque argument only as the value type it declares: a value of another opaque type, or a
    /// string, is an argument-contract failure (a verified module cannot pass one; the check is the native's own).
    #[test]
    fn an_opaque_argument_is_read_only_as_its_declared_type() {
        let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
        let mk = |heap: &mut Heap, o: HObj| crate::value::alloc_or_release(heap, o).unwrap();
        let path = mk(
            &mut heap,
            HObj::Opaque {
                ty: TEST_PATH,
                payload: OpaquePayload::Text(Rc::from("p")),
            },
        );
        let tag = mk(
            &mut heap,
            HObj::Opaque {
                ty: TEST_TAG,
                payload: OpaquePayload::Text(Rc::from("t")),
            },
        );
        let s = mk(&mut heap, HObj::Str(Rc::from("s")));
        let args = [path, tag, s];
        assert_eq!(
            arg_opaque_text(&args, 0, TEST_PATH, &heap).as_deref(),
            Ok("p")
        );
        assert_eq!(
            arg_opaque_text(&args, 1, TEST_PATH, &heap),
            Err(NativeFailure::ArgumentContract)
        );
        assert_eq!(
            arg_opaque_text(&args, 2, TEST_PATH, &heap),
            Err(NativeFailure::ArgumentContract)
        );
        assert_eq!(
            arg_opaque_text(&args, 3, TEST_PATH, &heap),
            Err(NativeFailure::ArgumentContract)
        );
        for v in args {
            v.release(&mut heap);
        }
    }

    /// Printing an opaque value is decided by its type's declaration: a `TestPath` (declares `Printable`) renders its
    /// text, a `TestTag` (declares nothing) is refused even though its payload is a text.
    #[test]
    fn printing_an_opaque_value_follows_its_declaration() {
        let mut heap = crate::value::new_heap(u32::MAX, u64::MAX).unwrap();
        let path = crate::value::alloc_or_release(
            &mut heap,
            HObj::Opaque {
                ty: TEST_PATH,
                payload: OpaquePayload::Text(Rc::from("a/b")),
            },
        )
        .unwrap();
        let tag = crate::value::alloc_or_release(
            &mut heap,
            HObj::Opaque {
                ty: TEST_TAG,
                payload: OpaquePayload::Text(Rc::from("t")),
            },
        )
        .unwrap();
        assert_eq!(
            format_printable(&path, &heap, &[], &[]).as_deref(),
            Ok("a/b")
        );
        assert_eq!(
            format_printable(&tag, &heap, &[], &[]),
            Err(NativeFailure::NotPrintable {
                found: ValTy::Opaque(TEST_TAG.id())
            })
        );
        path.release(&mut heap);
        tag.release(&mut heap);
    }
}
