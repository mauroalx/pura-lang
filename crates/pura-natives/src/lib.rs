//! The declarative native catalog.
//!
//! This crate is the one place where a native function of the language is **declared**: its identity, its catalog
//! name, how source code reaches it (a free function, or a member of an [`Owner`] type), its signature, its execution
//! class, and the catalog's opaque types: resource ([`HandleType`]) and value ([`ValueType`], with declared [`Caps`]). It
//! has no dependency and knows nothing about the analyser's types, the bytecode's types or the VM's values. Every layer
//! derives its own view from these declarations:
//!
//! * semantic analysis resolves free natives and collection members by name and types calls from the signatures;
//! * the bytecode crate builds the registry the verifier checks call sites against;
//! * the VM binds each [`Native`] to its implementation with one exhaustive `match`.
//!
//! # Identity
//!
//! A native's identity is its [`Native`] key. Its **index** — the number a `CallNative`/`CallNativeT` instruction
//! carries — is its position in a [`Catalog`]: a catalog is a selection of [`Group`]s, and its natives are the natives
//! of the selected groups in declaration order. The index of a native therefore depends on the catalog, and is computed
//! only by [`Catalog::index_of`]; no layer writes an index.
//!
//! # What is checked when this crate is built
//!
//! The table is one macro invocation ([`Native`] and its definitions come from the same rows, so a key cannot exist
//! without a definition, twice, or in another order than its definition). Constant assertions at the end of this file
//! refuse a catalog whose groups are not contiguous, whose names repeat, whose member names disagree with their
//! collection, whose signature shapes are ill-formed (a type parameter out of range, a collection with the wrong number
//! of arguments, `Option`/`Result` in a parameter, a `Result` whose error is not `Error`, a handle in a typed signature,
//! nesting deeper than four), or whose handle types have a disposer of another shape.
//!
//! # Signatures
//!
//! Every signature is written in one vocabulary, [`Shape`]; how a call is compiled ([`CallForm`]) follows from it.

#![forbid(unsafe_code)]

/// A capability a type must have (the bound of a type parameter, or of the extra arguments of a variadic native).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Bound {
    /// No requirement.
    Any,
    /// The type can be a map key or a set element.
    Hashable,
    /// The type can be printed.
    Printable,
}

/// A collection kind that has natives.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Coll {
    List,
    Map,
    Set,
}

impl Coll {
    /// The source name of the collection type.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Coll::List => "List",
            Coll::Map => "Map",
            Coll::Set => "Set",
        }
    }

    /// The number of type arguments of the collection type.
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            Coll::List | Coll::Set => 1,
            Coll::Map => 2,
        }
    }
}

/// A leaf type of a native contract: it means the same in every module.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Leaf {
    Int,
    Float,
    Bool,
    Str,
    Unit,
    /// The prelude `Error`.
    Error,
    /// An opaque **resource** type of the catalog (a handle: acquired, borrowed and disposed; no capability).
    Handle(HandleType),
    /// An opaque **value** type of the catalog: an immutable value whose capabilities are the ones its definition
    /// declares, and nothing else.
    Value(ValueType),
}

/// A type of a native contract, composed from leaves: the one vocabulary every native signature is written in.
///
/// There is no "any value" shape and no shape that names a function: a native cannot take or return a function value,
/// so it can never call program code (the native calling convention gives it no access to frames or code either).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    Leaf(Leaf),
    /// The signature's type parameter with this index.
    Param(u8),
    /// A collection of the given kind; one shape per type argument.
    Coll(Coll, &'static [Shape]),
    /// The prelude `Option` of a shape (result position only).
    Option(&'static Shape),
    /// The prelude `Result` of two shapes (result position only); the error shape is always the prelude `Error`.
    Result(&'static Shape, &'static Shape),
}

impl Shape {
    /// Whether this shape is a leaf, or the prelude `Option`/`Result` applied to leaves: the results an ordinary
    /// (plain) native call can state without a declared type.
    #[must_use]
    pub const fn is_plain_result(&self) -> bool {
        match self {
            Shape::Leaf(_) => true,
            Shape::Option(a) => matches!(a, Shape::Leaf(_)),
            Shape::Result(a, b) => matches!(a, Shape::Leaf(_)) && matches!(b, Shape::Leaf(_)),
            Shape::Param(_) | Shape::Coll(..) => false,
        }
    }

    /// The leaf of a `Shape::Leaf`.
    #[must_use]
    pub const fn leaf(&self) -> Option<Leaf> {
        match self {
            Shape::Leaf(l) => Some(*l),
            _ => None,
        }
    }
}

/// How many arguments a call passes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Arity {
    Exactly(u16),
    AtLeast(u16),
}

/// How a call of a native is compiled, derived from its signature (see [`Signature::call_form`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CallForm {
    /// The ordinary native call: leaf parameters, and a leaf result or the prelude `Option`/`Result` of leaves.
    Plain,
    /// The typed native call: the call site declares the result type, which the verifier checks against the
    /// signature (any composite result, and every generic native).
    Typed,
}

/// The signature of a native: its type parameters with their bounds, its parameter shapes, the bound of the extra
/// arguments when it is variadic, and its result shape.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Signature {
    pub tparams: &'static [Bound],
    pub params: &'static [Shape],
    /// The bound of the arguments after the declared ones, when the native is variadic (plain natives only).
    pub rest: Option<Bound>,
    pub ret: Shape,
}

impl Signature {
    /// The number of declared parameters.
    #[must_use]
    pub const fn param_count(&self) -> usize {
        self.params.len()
    }

    /// How a call of the native is compiled: [`CallForm::Plain`] when it has no type parameter, every parameter is a
    /// leaf and the result is [plain](Shape::is_plain_result); [`CallForm::Typed`] otherwise.
    #[must_use]
    pub const fn call_form(&self) -> CallForm {
        if !self.tparams.is_empty() || !self.ret.is_plain_result() {
            return CallForm::Typed;
        }
        let mut i = 0;
        while i < self.params.len() {
            if !matches!(self.params[i], Shape::Leaf(_)) {
                return CallForm::Typed;
            }
            i += 1;
        }
        CallForm::Plain
    }

    /// The argument count a call must have. `None` when the declared parameters do not fit the count's type; the
    /// assertions at the end of this file refuse such a catalog, so every catalog native has an arity.
    #[must_use]
    pub const fn arity(&self) -> Option<Arity> {
        let n = self.param_count();
        if n > u16::MAX as usize {
            return None;
        }
        let n = n as u16;
        Some(match self.rest {
            Some(_) => Arity::AtLeast(n),
            None => Arity::Exactly(n),
        })
    }
}

/// The type that owns a native member: the receiver type of a method, or the type an associated function belongs to.
///
/// This is the catalog side of the member model: a member is found by `(owner, member name)`
/// ([`Catalog::member`], [`Catalog::associated_of`], [`Catalog::members`]) and denotes one [`Native`], whose identity
/// (catalog name `Owner.member` and contract version) a compiled module imports like any other native. Which owners a
/// program can reach with member syntax is the analyser's decision, not this table's: today only collection members are
/// reachable from source.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Owner {
    /// A collection type (`List`, `Map`, `Set`).
    Coll(Coll),
    /// `String`.
    Str,
    Int,
    Float,
    Bool,
    /// The prelude `Error`.
    Error,
    /// The prelude `Option`. A native member of it would take an `Option` receiver, which the signature rules do not
    /// allow yet (`Option`/`Result` appear only in results); the owner exists so the member table can name it.
    Option,
    /// The prelude `Result` (same restriction as [`Owner::Option`]).
    Result,
    /// An opaque value type of the catalog.
    Value(ValueType),
    /// An opaque resource (handle) type of the catalog.
    Handle(HandleType),
}

impl Owner {
    /// The source name of the owner type: the prefix of its members' catalog names (`Owner.member`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Owner::Coll(c) => c.name(),
            Owner::Str => "String",
            Owner::Int => "Int",
            Owner::Float => "Float",
            Owner::Bool => "Bool",
            Owner::Error => "Error",
            Owner::Option => "Option",
            Owner::Result => "Result",
            Owner::Value(v) => v.def().name,
            Owner::Handle(h) => h.def().name,
        }
    }

    /// The group whose natives may be members of this owner, when the owner fixes one: the collection natives for a
    /// collection, the type's own group for a catalog type; `None` for the primitives and prelude types (any group).
    #[must_use]
    pub const fn group(self) -> Option<Group> {
        match self {
            Owner::Coll(_) => Some(Group::Collections),
            Owner::Value(v) => Some(v.def().group),
            Owner::Handle(h) => Some(h.def().group),
            Owner::Str
            | Owner::Int
            | Owner::Float
            | Owner::Bool
            | Owner::Error
            | Owner::Option
            | Owner::Result => None,
        }
    }
}

/// How source code reaches a native.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Surface {
    /// A free function, called by its catalog name.
    Function,
    /// A member of a value of the owner type, `receiver.member(args)`: the receiver is the first parameter. `keeps`
    /// says that the member stores its arguments into the receiver (so an argument outlives the call).
    Method {
        owner: Owner,
        member: &'static str,
        keeps: bool,
    },
    /// An associated function of the owner type, `Owner::member(args)`.
    Associated { owner: Owner, member: &'static str },
}

/// What a native may do while it runs.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class {
    /// The native runs to completion inside its call using only the run's heap, limits and step counter: it never
    /// runs program code, never pushes or pops a frame, never suspends, never re-enters the VM, and never calls
    /// out to the embedder (no output sink, no resource table).
    Leaf,
    /// No such claim is made. A caller must assume nothing beyond the native calling convention.
    Unclassified,
}

/// Declares an enum whose variants are numbered from zero in declaration order, with `ALL` (every variant, in
/// that order) and `COUNT` generated from the same list: a variant cannot be missing from `ALL`.
macro_rules! ordered_enum {
    ($(#[$meta:meta])* $name:ident: $repr:ident { $( $(#[$vmeta:meta])* $variant:ident, )* }) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        #[repr($repr)]
        pub enum $name {
            $( $(#[$vmeta])* $variant, )*
        }

        impl $name {
            /// Every variant, in declaration order (the position of a variant is its discriminant).
            pub const ALL: [$name; $name::COUNT] = [ $( $name::$variant, )* ];
            /// The number of variants.
            pub const COUNT: usize = [ $( $name::$variant, )* ].len();
        }
    };
}

ordered_enum! {
    /// The groups of the catalog. A [`Catalog`] is a selection of groups; inside a catalog, groups appear in this
    /// order.
    Group: u8 {
        /// `print`.
        Output,
        /// The natives of the prelude `Error`.
        Errors,
        /// The test-only resource natives of the conformance suite (not a standard library).
        TestResources,
        /// The test-only natives of the conformance suite whose implementation is provided by injected kernels
        /// outside the VM (not a standard library).
        TestKernels,
        /// The test-only kernel natives that produce and consume an opaque value type with a binary representation
        /// and return a composite result (not a standard library). Selected only by
        /// [`Catalog::CONFORMANCE_WITH_KERNEL_VALUES`]: the conformance language catalog does not have them.
        TestKernelValues,
        /// The test-only natives of the conformance suite that demonstrate composite native signatures (not a
        /// standard library).
        TestShapes,
        /// The members of `List`, `Map` and `Set` that are natives.
        Collections,
    }
}

impl Group {
    const fn bit(self) -> u8 {
        1 << (self as u8)
    }

    /// Who provides the implementations of this group's natives.
    #[must_use]
    pub const fn provider(self) -> Provider {
        match self {
            Group::Output
            | Group::Errors
            | Group::TestResources
            | Group::TestShapes
            | Group::Collections => Provider::Vm,
            Group::TestKernels | Group::TestKernelValues => Provider::Kernel,
        }
    }
}

/// Who provides the implementations of a group's natives. The provider is a property of the group (a group is wholly
/// implemented by one provider); it is not part of a native's contract or identity.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Provider {
    /// The virtual machine binds the natives to its own implementations.
    Vm,
    /// The natives are kernels implemented outside the virtual machine and injected by the host when it is built. A
    /// kernel native is always [`Class::Leaf`]: it reaches the run only through the VM's kernel interface (typed
    /// arguments and admitted, typed construction of its result), never the output sink, the resource table or any
    /// platform service. An operation that needs a platform service or changes the control of the run is not a
    /// kernel of this kind.
    Kernel,
}

/// The definition of one native.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NativeDef {
    /// The catalog name: a free function's source name, or `Coll.member`.
    pub name: &'static str,
    pub group: Group,
    pub class: Class,
    pub surface: Surface,
    pub signature: Signature,
    /// The version of the native's contract: what the operation does, its signature and its class. Together with the
    /// catalog name it is the native's identity, which a compiled module records for every native it calls and which
    /// is compared with the host's catalog before the module runs. It starts at 1 and changes whenever the contract
    /// changes incompatibly. It identifies a contract; it does not authenticate a module.
    pub contract_version: u16,
}

ordered_enum! {
    /// A handle type of the catalog.
    HandleType: u8 {
        TestFile,
        TestLock,
    }
}

/// The definition of one handle type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct HandleTypeDef {
    /// The source name of the type.
    pub name: &'static str,
    /// The group whose natives work with the type; a catalog has the type exactly when it has the group.
    pub group: Group,
    /// The native that disposes a handle of the type.
    pub disposer: Native,
    /// Whether disposal can fail.
    pub fallible: bool,
    /// The version of the type's contract (see [`NativeDef::contract_version`]); with the name, the type's identity.
    pub contract_version: u16,
}

impl HandleType {
    /// The definition of this handle type.
    #[must_use]
    pub const fn def(self) -> HandleTypeDef {
        match self {
            HandleType::TestFile => HandleTypeDef {
                name: "TestFile",
                group: Group::TestResources,
                disposer: Native::TestClose,
                fallible: true,
                contract_version: 1,
            },
            HandleType::TestLock => HandleTypeDef {
                name: "TestLock",
                group: Group::TestResources,
                disposer: Native::TestUnlock,
                fallible: false,
                contract_version: 1,
            },
        }
    }
}

/// The capabilities an opaque value type declares: what programs may do with its values beyond passing them around.
/// They are part of the type's contract (a change is a contract change) and are never inferred from a value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Caps(u8);

impl Caps {
    /// No capability: the value can be stored, passed and returned, nothing else.
    pub const NONE: Caps = Caps(0);
    /// `==` and `!=`.
    pub const EQ: Caps = Caps(1 << 0);
    /// Map key and set element.
    pub const HASH: Caps = Caps(1 << 1);
    /// Ordering (`<`, `<=`, `>`, `>=`).
    pub const ORD: Caps = Caps(1 << 2);
    /// `print` and nested printing.
    pub const PRINT: Caps = Caps(1 << 3);
    /// The capabilities an opaque value type can declare today: the VM compares and prints opaque values, but does not
    /// hash or order them yet, so a declaration of [`HASH`](Caps::HASH) or [`ORD`](Caps::ORD) is refused when this crate
    /// is built (a capability the runtime cannot honour is never declared).
    pub const SUPPORTED: Caps = Caps(Caps::EQ.0 | Caps::PRINT.0);

    /// The union of two capability sets.
    #[must_use]
    pub const fn with(self, other: Caps) -> Caps {
        Caps(self.0 | other.0)
    }

    /// Whether every capability of `other` is in this set.
    #[must_use]
    pub const fn contains(self, other: Caps) -> bool {
        self.0 & other.0 == other.0
    }

    /// The raw bits (`EQ` = 1, `HASH` = 2, `ORD` = 4, `PRINT` = 8).
    #[must_use]
    pub const fn bits(self) -> u8 {
        self.0
    }
}

ordered_enum! {
    /// An opaque value type of the catalog.
    ValueType: u8 {
        /// A test path: a text with equality and printing.
        TestPath,
        /// A test tag: a text with no capability at all.
        TestTag,
        /// A test blob: a byte string (not a text) with equality, built and read only by kernels.
        TestBlob,
    }
}

/// How the values of an opaque value type are represented: part of the type's contract, so every value of the type has
/// this representation (a native can build and read a value of the type only in it).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ValueRepr {
    /// A text (valid UTF-8).
    Text,
    /// A byte string (any bytes). A type with this representation cannot declare [`Caps::PRINT`] (no printed form is
    /// defined for bytes).
    Bytes,
}

/// The definition of one opaque value type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ValueTypeDef {
    /// The source name of the type.
    pub name: &'static str,
    /// The group whose natives work with the type; a catalog has the type exactly when it has the group.
    pub group: Group,
    /// The declared capabilities (the only ones the type has).
    pub caps: Caps,
    /// The representation of every value of the type.
    pub repr: ValueRepr,
    /// The version of the type's contract (see [`NativeDef::contract_version`]); with the name, the type's identity.
    pub contract_version: u16,
}

impl ValueType {
    /// The definition of this value type.
    #[must_use]
    pub const fn def(self) -> ValueTypeDef {
        match self {
            ValueType::TestPath => ValueTypeDef {
                name: "TestPath",
                group: Group::TestShapes,
                caps: Caps::EQ.with(Caps::PRINT),
                repr: ValueRepr::Text,
                contract_version: 1,
            },
            ValueType::TestTag => ValueTypeDef {
                name: "TestTag",
                group: Group::TestShapes,
                caps: Caps::NONE,
                repr: ValueRepr::Text,
                contract_version: 1,
            },
            ValueType::TestBlob => ValueTypeDef {
                name: "TestBlob",
                group: Group::TestKernelValues,
                caps: Caps::EQ,
                repr: ValueRepr::Bytes,
                contract_version: 1,
            },
        }
    }
}

// ---- the table --------------------------------------------------------------------------------------------------

/// Generates [`Native`], [`Native::ALL`] and the definitions from one list of rows, so the three cannot disagree.
macro_rules! natives {
    (@name function($name:literal)) => { $name };
    (@name method($coll:ident, $member:literal, $keeps:literal)) => {
        concat!(stringify!($coll), ".", $member)
    };
    (@name value_method($ty:ident, $member:literal)) => {
        concat!(stringify!($ty), ".", $member)
    };
    (@name associated($coll:ident, $member:literal)) => {
        concat!(stringify!($coll), ".", $member)
    };
    (@surface function($name:literal)) => { Surface::Function };
    (@surface method($coll:ident, $member:literal, $keeps:literal)) => {
        Surface::Method { owner: Owner::Coll(Coll::$coll), member: $member, keeps: $keeps }
    };
    (@surface value_method($ty:ident, $member:literal)) => {
        Surface::Method { owner: Owner::Value(ValueType::$ty), member: $member, keeps: false }
    };
    (@surface associated($coll:ident, $member:literal)) => {
        Surface::Associated { owner: Owner::Coll(Coll::$coll), member: $member }
    };
    ($( $key:ident : $group:ident, $class:ident, $kind:ident $args:tt, $sig:expr; )*) => {
        ordered_enum! {
            /// The key of a native: its identity in every layer.
            Native: u16 {
                $( $key, )*
            }
        }

        /// The definitions, in declaration order (the position of a definition is its key's discriminant).
        static DEFS: [NativeDef; Native::COUNT] = [
            $( NativeDef {
                name: natives!(@name $kind $args),
                group: Group::$group,
                class: Class::$class,
                surface: natives!(@surface $kind $args),
                signature: $sig,
                contract_version: 1,
            }, )*
        ];
    };
}

const fn plain(params: &'static [Shape], ret: Shape) -> Signature {
    Signature {
        tparams: &[],
        params,
        rest: None,
        ret,
    }
}

const fn typed(tparams: &'static [Bound], params: &'static [Shape], ret: Shape) -> Signature {
    Signature {
        tparams,
        params,
        rest: None,
        ret,
    }
}

const fn leaf(l: Leaf) -> Shape {
    Shape::Leaf(l)
}

const FILE: Shape = leaf(Leaf::Handle(HandleType::TestFile));
const PATH: Shape = leaf(Leaf::Value(ValueType::TestPath));
const TAG: Shape = leaf(Leaf::Value(ValueType::TestTag));
const BLOB: Shape = leaf(Leaf::Value(ValueType::TestBlob));
const LOCK: Shape = leaf(Leaf::Handle(HandleType::TestLock));

/// Type parameters: one unbounded (`List<T>`), one hashable (`Set<T>`), a hashable key and a value (`Map<K, V>`).
const ANY: &[Bound] = &[Bound::Any];
const KEY: &[Bound] = &[Bound::Hashable];
const KEY_VALUE: &[Bound] = &[Bound::Hashable, Bound::Any];

const T0: Shape = Shape::Param(0);
const T1: Shape = Shape::Param(1);
const INT: Shape = leaf(Leaf::Int);
const FLOAT: Shape = leaf(Leaf::Float);
const BOOL: Shape = leaf(Leaf::Bool);
const STR: Shape = leaf(Leaf::Str);
const UNIT: Shape = leaf(Leaf::Unit);
const ERROR: Shape = leaf(Leaf::Error);
const LIST: Shape = Shape::Coll(Coll::List, &[T0]);
const MAP: Shape = Shape::Coll(Coll::Map, &[T0, T1]);
const SET: Shape = Shape::Coll(Coll::Set, &[T0]);
const OPTION_T0: Shape = Shape::Option(&T0);
const OPTION_T1: Shape = Shape::Option(&T1);
const LIST_STR: Shape = Shape::Coll(Coll::List, &[STR]);
const OPTION_STR: Shape = Shape::Option(&STR);
const LIST_PATH: Shape = Shape::Coll(Coll::List, &[PATH]);
const LIST_BLOB: Shape = Shape::Coll(Coll::List, &[BLOB]);

natives! {
    // `print(...)`: any number of printable arguments.
    Print: Output, Unclassified, function("print"),
        Signature { tparams: &[], params: &[], rest: Some(Bound::Printable), ret: UNIT };

    Error: Errors, Leaf, function("error"),
        plain(&[STR], ERROR);
    ErrorMessage: Errors, Leaf, function("error_message"),
        plain(&[ERROR], STR);
    ErrorSecondaryCount: Errors, Leaf, function("error_secondary_count"),
        plain(&[ERROR], INT);
    ErrorSecondary: Errors, Leaf, function("error_secondary"),
        plain(&[ERROR, INT], Shape::Option(&ERROR));
    ErrorOmittedCount: Errors, Leaf, function("error_omitted_count"),
        plain(&[ERROR], INT);

    TestOpen: TestResources, Unclassified, function("test_open"),
        plain(&[STR], Shape::Result(&FILE, &ERROR));
    TestOpenOpt: TestResources, Unclassified, function("test_open_opt"),
        plain(&[STR], Shape::Option(&FILE));
    TestOpenRaw: TestResources, Unclassified, function("test_open_raw"),
        plain(&[STR], FILE);
    TestWrite: TestResources, Unclassified, function("test_write"),
        plain(&[FILE, STR], Shape::Result(&UNIT, &ERROR));
    TestClose: TestResources, Unclassified, function("test_close"),
        plain(&[FILE], Shape::Result(&UNIT, &ERROR));
    TestLock: TestResources, Unclassified, function("test_lock"),
        plain(&[STR], LOCK);
    TestUnlock: TestResources, Unclassified, function("test_unlock"),
        plain(&[LOCK], UNIT);
    TestLockOpt: TestResources, Unclassified, function("test_lock_opt"),
        plain(&[STR], Shape::Option(&LOCK));
    TestTouch: TestResources, Unclassified, function("test_touch"),
        plain(&[LOCK], UNIT);

    // A kernel implemented outside the VM and injected by the host: the ASCII upper case of a text.
    TestKernelUpper: TestKernels, Leaf, function("test_kernel_upper"),
        plain(&[STR], STR);

    // Kernels over an opaque value type with a binary representation: the blobs of the comma-separated fields of a
    // text (`Err` when a field is empty), and the text a blob encodes.
    TestBlobPack: TestKernelValues, Leaf, function("test_blob_pack"),
        typed(&[], &[STR], Shape::Result(&LIST_BLOB, &ERROR));
    TestBlobUnpack: TestKernelValues, Leaf, function("test_blob_unpack"),
        plain(&[BLOB], STR);

    // `String -> List<String>`: the parts of a comma-separated text.
    TestSplit: TestShapes, Leaf, function("test_split"),
        typed(&[], &[STR], LIST_STR);
    // `Result<Option<String>, Error>`: the value of a key in a `k=v;k=v` text (`Err` when the text says `fail`).
    TestLookup: TestShapes, Leaf, function("test_lookup"),
        typed(&[], &[STR, STR], Shape::Result(&OPTION_STR, &ERROR));
    // A `Float` leaf through the ordinary call: half of the argument.
    TestHalf: TestShapes, Leaf, function("test_half"),
        plain(&[FLOAT], FLOAT);
    // `Result<List<TestPath>, Error>`: the comma-separated paths of a text (`Err` when the text is empty).
    TestGlob: TestShapes, Leaf, function("test_glob"),
        typed(&[], &[STR], Shape::Result(&LIST_PATH, &ERROR));
    // An opaque value through the ordinary call: the path of a text, and the text of a path.
    TestPathOf: TestShapes, Leaf, function("test_path"),
        plain(&[STR], PATH);
    TestPathText: TestShapes, Leaf, function("test_path_text"),
        plain(&[PATH], STR);
    // An opaque value type without capabilities: the tag of a text.
    TestTagOf: TestShapes, Leaf, function("test_tag"),
        plain(&[STR], TAG);
    // A member of an opaque value type (`TestTag.text`): in the member table, not reachable from source (member
    // syntax reaches collection members only).
    TestTagText: TestShapes, Leaf, value_method(TestTag, "text"),
        plain(&[TAG], STR);


    ListPush: Collections, Leaf, method(List, "push", true),
        typed(ANY, &[LIST, T0], UNIT);
    ListRemove: Collections, Leaf, method(List, "remove", false),
        typed(ANY, &[LIST, INT], T0);
    ListGet: Collections, Leaf, method(List, "get", false),
        typed(ANY, &[LIST, INT], OPTION_T0);
    ListIsEmpty: Collections, Leaf, method(List, "is_empty", false),
        typed(ANY, &[LIST], BOOL);
    ListClear: Collections, Leaf, method(List, "clear", false),
        typed(ANY, &[LIST], UNIT);
    ListClone: Collections, Leaf, method(List, "clone", false),
        typed(ANY, &[LIST], LIST);

    MapGet: Collections, Leaf, method(Map, "get", false),
        typed(KEY_VALUE, &[MAP, T0], OPTION_T1);
    MapInsert: Collections, Leaf, method(Map, "insert", true),
        typed(KEY_VALUE, &[MAP, T0, T1], OPTION_T1);
    MapRemove: Collections, Leaf, method(Map, "remove", false),
        typed(KEY_VALUE, &[MAP, T0], OPTION_T1);
    MapContainsKey: Collections, Leaf, method(Map, "contains_key", false),
        typed(KEY_VALUE, &[MAP, T0], BOOL);
    MapIsEmpty: Collections, Leaf, method(Map, "is_empty", false),
        typed(KEY_VALUE, &[MAP], BOOL);
    MapClear: Collections, Leaf, method(Map, "clear", false),
        typed(KEY_VALUE, &[MAP], UNIT);
    MapClone: Collections, Leaf, method(Map, "clone", false),
        typed(KEY_VALUE, &[MAP], MAP);

    SetInsert: Collections, Leaf, method(Set, "insert", true),
        typed(KEY, &[SET, T0], BOOL);
    SetRemove: Collections, Leaf, method(Set, "remove", false),
        typed(KEY, &[SET, T0], BOOL);
    SetContains: Collections, Leaf, method(Set, "contains", false),
        typed(KEY, &[SET, T0], BOOL);
    SetFrom: Collections, Leaf, associated(Set, "from"),
        typed(KEY, &[LIST], SET);
    SetIsEmpty: Collections, Leaf, method(Set, "is_empty", false),
        typed(KEY, &[SET], BOOL);
    SetClear: Collections, Leaf, method(Set, "clear", false),
        typed(KEY, &[SET], UNIT);
    SetClone: Collections, Leaf, method(Set, "clone", false),
        typed(KEY, &[SET], SET);
}

impl Native {
    /// The definition of this native.
    #[must_use]
    pub const fn def(self) -> &'static NativeDef {
        &DEFS[self as usize]
    }

    /// The catalog name of this native.
    #[must_use]
    pub const fn name(self) -> &'static str {
        self.def().name
    }

    /// The version of this native's contract (see [`NativeDef::contract_version`]).
    #[must_use]
    pub const fn contract_version(self) -> u16 {
        self.def().contract_version
    }

    /// The execution class of this native.
    #[must_use]
    pub const fn class(self) -> Class {
        self.def().class
    }

    /// The signature of this native.
    #[must_use]
    pub const fn signature(self) -> &'static Signature {
        &DEFS[self as usize].signature
    }

    /// The argument count a call of this native must have.
    #[must_use]
    pub const fn arity(self) -> Arity {
        match self.signature().arity() {
            Some(a) => a,
            // Unreachable: the assertions at the end of this file evaluate this function for every native.
            None => panic!("a catalog native has more parameters than an arity can state"),
        }
    }
}

// ---- catalogs ---------------------------------------------------------------------------------------------------

/// The first native of each group and the number of natives in it, computed from the table.
const GROUP_SPANS: [(usize, usize); Group::COUNT] = {
    let mut spans = [(0usize, 0usize); Group::COUNT];
    let mut i = 0;
    while i < Native::COUNT {
        let g = DEFS[i].group as usize;
        if spans[g].1 == 0 {
            spans[g].0 = i;
        }
        spans[g].1 += 1;
        i += 1;
    }
    spans
};

/// A native catalog: a selection of [`Group`]s. Its natives are the natives of its groups, in declaration order, and
/// a native's index in the catalog is the identifier call instructions carry.
///
/// Only the catalogs below and their [`with_collections`](Catalog::with_collections) forms can be built.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Catalog {
    groups: u8,
}

/// The empty catalog.
impl Default for Catalog {
    fn default() -> Self {
        Catalog::EMPTY
    }
}

impl Catalog {
    /// No native.
    pub const EMPTY: Catalog = Catalog { groups: 0 };
    /// `print` only.
    pub const PRINT: Catalog = Catalog {
        groups: Group::Output.bit(),
    };
    /// The natives of the language: `print` and the `Error` natives.
    pub const STANDARD: Catalog = Catalog {
        groups: Group::Output.bit() | Group::Errors.bit(),
    };
    /// The language natives and the test-only natives of the conformance suite (resources and composite
    /// signatures) that the VM implements.
    pub const CONFORMANCE: Catalog = Catalog {
        groups: Group::Output.bit()
            | Group::Errors.bit()
            | Group::TestResources.bit()
            | Group::TestShapes.bit(),
    };
    /// [`CONFORMANCE`](Catalog::CONFORMANCE) and the test-only kernel natives: a host of this catalog needs injected
    /// kernels (see [`Provider::Kernel`]).
    pub const CONFORMANCE_WITH_KERNELS: Catalog = Catalog {
        groups: Catalog::CONFORMANCE.groups | Group::TestKernels.bit(),
    };
    /// [`CONFORMANCE_WITH_KERNELS`](Catalog::CONFORMANCE_WITH_KERNELS) and the test-only kernel natives over an opaque
    /// value type with a binary representation ([`Group::TestKernelValues`]). A test catalog only: neither `pura run`
    /// nor the conformance language catalog selects it, so the native indices of those catalogs are unaffected.
    pub const CONFORMANCE_WITH_KERNEL_VALUES: Catalog = Catalog {
        groups: Catalog::CONFORMANCE_WITH_KERNELS.groups | Group::TestKernelValues.bit(),
    };

    /// The language catalog a program is analysed and compiled against: [`STANDARD`](Catalog::STANDARD), or
    /// [`CONFORMANCE_WITH_KERNELS`](Catalog::CONFORMANCE_WITH_KERNELS) when `conformance` is set, with the collection
    /// natives.
    #[must_use]
    pub const fn language(conformance: bool) -> Catalog {
        if conformance {
            Catalog::CONFORMANCE_WITH_KERNELS.with_collections()
        } else {
            Catalog::STANDARD.with_collections()
        }
    }

    /// This catalog followed by the collection natives.
    #[must_use]
    pub const fn with_collections(self) -> Catalog {
        Catalog {
            groups: self.groups | Group::Collections.bit(),
        }
    }

    /// This catalog without the collection natives.
    #[must_use]
    pub const fn without_collections(self) -> Catalog {
        Catalog {
            groups: self.groups & !Group::Collections.bit(),
        }
    }

    /// Whether the catalog has the natives of `group`.
    #[must_use]
    pub const fn has(self, group: Group) -> bool {
        self.groups & group.bit() != 0
    }

    /// The number of natives of `group` in this catalog (zero when the group is not selected).
    #[must_use]
    pub const fn group_len(self, group: Group) -> usize {
        if self.has(group) {
            GROUP_SPANS[group as usize].1
        } else {
            0
        }
    }

    /// Whether a host of this catalog needs injected kernels (a selected group is provided by kernels).
    #[must_use]
    pub const fn needs_kernels(self) -> bool {
        let mut g = 0;
        while g < Group::COUNT {
            if self.has(Group::ALL[g]) && matches!(Group::ALL[g].provider(), Provider::Kernel) {
                return true;
            }
            g += 1;
        }
        false
    }

    /// The number of natives.
    #[must_use]
    pub const fn len(self) -> usize {
        let mut n = 0;
        let mut g = 0;
        while g < Group::COUNT {
            n += self.group_len(Group::ALL[g]);
            g += 1;
        }
        n
    }

    /// Whether the catalog has no native.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.groups == 0
    }

    /// The index of `native` in this catalog, or `None` when the catalog does not have it.
    #[must_use]
    pub const fn index_of(self, native: Native) -> Option<u32> {
        let group = DEFS[native as usize].group;
        if !self.has(group) {
            return None;
        }
        let mut before = 0;
        let mut g = 0;
        while g < group as usize {
            before += self.group_len(Group::ALL[g]);
            g += 1;
        }
        // A catalog has at most `Native::COUNT` natives, which fits (asserted below).
        Some((before + (native as usize - GROUP_SPANS[group as usize].0)) as u32)
    }

    /// The native with this index, or `None` when the index is not below [`len`](Catalog::len).
    #[must_use]
    pub const fn native_at(self, index: u32) -> Option<Native> {
        let mut rest = index as usize;
        let mut g = 0;
        while g < Group::COUNT {
            let n = self.group_len(Group::ALL[g]);
            if rest < n {
                return Some(Native::ALL[GROUP_SPANS[g].0 + rest]);
            }
            rest -= n;
            g += 1;
        }
        None
    }

    /// The natives of `group` in this catalog, in index order (none when the group is not selected).
    #[must_use]
    pub fn group_natives(self, group: Group) -> &'static [Native] {
        static ALL: [Native; Native::COUNT] = Native::ALL;
        let (first, len) = GROUP_SPANS[group as usize];
        if self.has(group) {
            &ALL[first..first + len]
        } else {
            &[]
        }
    }

    /// The natives of this catalog, in index order.
    pub fn natives(self) -> impl Iterator<Item = Native> {
        Group::ALL
            .into_iter()
            .flat_map(move |g| self.group_natives(g).iter().copied())
    }

    /// The handle types of this catalog, in id order.
    pub fn handle_types(self) -> impl Iterator<Item = HandleType> {
        HandleType::ALL
            .into_iter()
            .filter(move |h| self.has(h.def().group))
    }

    /// The number of handle types of this catalog.
    #[must_use]
    pub const fn handle_type_count(self) -> usize {
        let mut n = 0;
        let mut i = 0;
        while i < HandleType::COUNT {
            if self.has(HandleType::ALL[i].def().group) {
                n += 1;
            }
            i += 1;
        }
        n
    }

    /// The id of `handle` in this catalog (its position among the catalog's handle types), or `None` when the
    /// catalog does not have it.
    #[must_use]
    pub const fn handle_id(self, handle: HandleType) -> Option<u16> {
        if !self.has(handle.def().group) {
            return None;
        }
        let mut id = 0u16;
        let mut i = 0;
        while i < handle as usize {
            if self.has(HandleType::ALL[i].def().group) {
                id += 1;
            }
            i += 1;
        }
        Some(id)
    }

    /// The handle type with this id, or `None`.
    #[must_use]
    pub const fn handle_type_at(self, id: u16) -> Option<HandleType> {
        let mut rest = id;
        let mut i = 0;
        while i < HandleType::COUNT {
            let h = HandleType::ALL[i];
            if self.has(h.def().group) {
                if rest == 0 {
                    return Some(h);
                }
                rest -= 1;
            }
            i += 1;
        }
        None
    }

    /// The handle type with this source name, or `None`.
    #[must_use]
    pub fn handle_type_named(self, name: &str) -> Option<HandleType> {
        self.handle_types().find(|h| h.def().name == name)
    }

    /// The opaque value types of this catalog, in id order.
    pub fn value_types(self) -> impl Iterator<Item = ValueType> {
        ValueType::ALL
            .into_iter()
            .filter(move |v| self.has(v.def().group))
    }

    /// The number of opaque value types of this catalog.
    #[must_use]
    pub const fn value_type_count(self) -> usize {
        let mut n = 0;
        let mut i = 0;
        while i < ValueType::COUNT {
            if self.has(ValueType::ALL[i].def().group) {
                n += 1;
            }
            i += 1;
        }
        n
    }

    /// The id of `ty` in this catalog (its position among the catalog's value types), or `None` when the catalog does
    /// not have it. Value types and handle types are numbered separately.
    #[must_use]
    pub const fn value_type_id(self, ty: ValueType) -> Option<u16> {
        if !self.has(ty.def().group) {
            return None;
        }
        let mut id = 0u16;
        let mut i = 0;
        while i < ty as usize {
            if self.has(ValueType::ALL[i].def().group) {
                id += 1;
            }
            i += 1;
        }
        Some(id)
    }

    /// The value type with this id, or `None`.
    #[must_use]
    pub const fn value_type_at(self, id: u16) -> Option<ValueType> {
        let mut rest = id;
        let mut i = 0;
        while i < ValueType::COUNT {
            let v = ValueType::ALL[i];
            if self.has(v.def().group) {
                if rest == 0 {
                    return Some(v);
                }
                rest -= 1;
            }
            i += 1;
        }
        None
    }

    /// The value type with this source name, or `None`.
    #[must_use]
    pub fn value_type_named(self, name: &str) -> Option<ValueType> {
        self.value_types().find(|v| v.def().name == name)
    }

    /// The free function with this name, or `None`. Natives are examined in index order.
    #[must_use]
    pub fn function(self, name: &str) -> Option<Native> {
        self.natives()
            .find(|n| matches!(n.def().surface, Surface::Function) && n.def().name == name)
    }

    /// The free functions of this catalog, in index order.
    pub fn functions(self) -> impl Iterator<Item = Native> {
        self.natives()
            .filter(|n| matches!(n.def().surface, Surface::Function))
    }

    /// The method `member` of `coll` and whether it keeps its arguments, or `None` (the collection case of
    /// [`member`](Catalog::member)).
    #[must_use]
    pub fn method(self, coll: Coll, member: &str) -> Option<(Native, bool)> {
        self.member(Owner::Coll(coll), member)
    }

    /// The associated function `member` of `coll`, or `None` (the collection case of
    /// [`associated_of`](Catalog::associated_of)).
    #[must_use]
    pub fn associated(self, coll: Coll, member: &str) -> Option<Native> {
        self.associated_of(Owner::Coll(coll), member)
    }

    /// The natives that may be members of `owner`, in index order: the owner's group when it fixes one, every native of
    /// the catalog otherwise.
    fn owner_natives(self, owner: Owner) -> impl Iterator<Item = Native> {
        let fixed = owner.group();
        self.natives()
            .filter(move |n| fixed.is_none_or(|g| n.def().group == g))
    }

    /// The method `member` of `owner` and whether it keeps its arguments, or `None`: the member table's lookup
    /// `owner → member name → native identity`. Natives are examined in index order among the owner's candidates.
    #[must_use]
    pub fn member(self, owner: Owner, member: &str) -> Option<(Native, bool)> {
        self.owner_natives(owner)
            .find_map(|n| match n.def().surface {
                Surface::Method {
                    owner: o,
                    member: m,
                    keeps,
                } if o == owner && m == member => Some((n, keeps)),
                _ => None,
            })
    }

    /// The associated function `member` of `owner`, or `None`.
    #[must_use]
    pub fn associated_of(self, owner: Owner, member: &str) -> Option<Native> {
        self.owner_natives(owner).find(|n| {
            matches!(n.def().surface, Surface::Associated { owner: o, member: m } if o == owner && m == member)
        })
    }

    /// Every native member of `owner` in this catalog, in index order: `(native, member name, is a method)`.
    pub fn members(self, owner: Owner) -> impl Iterator<Item = (Native, &'static str, bool)> {
        self.owner_natives(owner)
            .filter_map(move |n| match n.def().surface {
                Surface::Method {
                    owner: o, member, ..
                } if o == owner => Some((n, member, true)),
                Surface::Associated { owner: o, member } if o == owner => Some((n, member, false)),
                _ => None,
            })
    }
}

// ---- what a well-formed table is (checked when the crate is built) -----------------------------------------------

const fn str_eq(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `name` is `owner.member`.
const fn is_member_name(name: &str, owner: Owner, member: &str) -> bool {
    let (n, c, m) = (name.as_bytes(), owner.name().as_bytes(), member.as_bytes());
    if n.len() != c.len() + 1 + m.len() || n[c.len()] != b'.' {
        return false;
    }
    let mut i = 0;
    while i < c.len() {
        if n[i] != c[i] {
            return false;
        }
        i += 1;
    }
    let mut j = 0;
    while j < m.len() {
        if n[c.len() + 1 + j] != m[j] {
            return false;
        }
        j += 1;
    }
    true
}

const fn has_dot(name: &str) -> bool {
    let b = name.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'.' {
            return true;
        }
        i += 1;
    }
    false
}

/// The deepest nesting of a signature shape (a leaf is depth 0); the verifier refuses deeper parametric patterns.
const MAX_SHAPE_DEPTH: u32 = 4;

/// Whether shape `s` of a native of `group` with `tparams` type parameters is well formed at nesting `depth`: every type
/// parameter is below `tparams`; every collection has its kind's number of arguments; `Option`/`Result` appear only in
/// the result (`ret`); the error of every `Result` is the prelude `Error` (one error model for every native); a handle
/// type is named only by a plain native of the type's own group (a typed native neither takes nor returns handles); the
/// nesting is at most [`MAX_SHAPE_DEPTH`].
const fn shape_ok(
    s: &Shape,
    tparams: usize,
    ret: bool,
    plain: bool,
    group: Group,
    depth: u32,
) -> bool {
    if depth > MAX_SHAPE_DEPTH {
        return false;
    }
    match s {
        Shape::Leaf(Leaf::Handle(h)) => plain && h.def().group as u8 == group as u8,
        // A value type is named only by natives of its own group (so a catalog that has the native has the type); it
        // may appear anywhere a leaf may, collections included.
        Shape::Leaf(Leaf::Value(v)) => v.def().group as u8 == group as u8,
        Shape::Leaf(_) => true,
        Shape::Param(i) => (*i as usize) < tparams,
        Shape::Coll(c, args) => {
            if args.len() != c.arity() {
                return false;
            }
            let mut i = 0;
            while i < args.len() {
                if !shape_ok(&args[i], tparams, ret, plain, group, depth + 1) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Shape::Option(a) => ret && shape_ok(a, tparams, ret, plain, group, depth + 1),
        Shape::Result(a, b) => {
            ret && matches!(b, Shape::Leaf(Leaf::Error))
                && shape_ok(a, tparams, ret, plain, group, depth + 1)
        }
    }
}

/// Whether `s` is `coll<T0, …>`: the collection applied to the signature's type parameters in order.
const fn is_receiver(s: &Shape, coll: Coll, tparams: usize) -> bool {
    match s {
        Shape::Coll(c, args) => {
            if *c as u8 != coll as u8 || args.len() != tparams {
                return false;
            }
            let mut i = 0;
            while i < args.len() {
                match args[i] {
                    Shape::Param(k) if k as usize == i => {}
                    _ => return false,
                }
                i += 1;
            }
            true
        }
        _ => false,
    }
}

/// Whether `s` is the leaf type of a non-collection `owner` (the receiver of its methods). `Option`/`Result` owners have
/// no leaf receiver (they cannot appear in parameters), so no native can be their method yet.
const fn is_owner_leaf(s: &Shape, owner: Owner) -> bool {
    match (s, owner) {
        (Shape::Leaf(Leaf::Str), Owner::Str)
        | (Shape::Leaf(Leaf::Int), Owner::Int)
        | (Shape::Leaf(Leaf::Float), Owner::Float)
        | (Shape::Leaf(Leaf::Bool), Owner::Bool)
        | (Shape::Leaf(Leaf::Error), Owner::Error) => true,
        (Shape::Leaf(Leaf::Value(v)), Owner::Value(o)) => *v as u8 == o as u8,
        (Shape::Leaf(Leaf::Handle(h)), Owner::Handle(o)) => *h as u8 == o as u8,
        _ => false,
    }
}

/// Whether a shape mentions a resource handle type at any depth.
const fn shape_has_handle(s: &Shape) -> bool {
    match s {
        Shape::Leaf(Leaf::Handle(_)) => true,
        Shape::Leaf(_) | Shape::Param(_) => false,
        Shape::Option(x) => shape_has_handle(x),
        Shape::Result(a, b) => shape_has_handle(a) || shape_has_handle(b),
        Shape::Coll(_, args) => {
            let mut i = 0;
            while i < args.len() {
                if shape_has_handle(&args[i]) {
                    return true;
                }
                i += 1;
            }
            false
        }
    }
}

/// Whether a kernel native may take a parameter of shape `s`: a leaf the kernel interface reads (`Int`, `Float`, `Bool`,
/// `String`, or an opaque value type).
const fn kernel_param_ok(s: &Shape) -> bool {
    matches!(
        s,
        Shape::Leaf(Leaf::Int | Leaf::Float | Leaf::Bool | Leaf::Str | Leaf::Value(_))
    )
}

const fn is_handle(s: &Shape, h: HandleType) -> bool {
    matches!(s, Shape::Leaf(Leaf::Handle(x)) if *x as u8 == h as u8)
}

const _: () = {
    // The definitions are one per key (the array has `COUNT` elements by its type) and a key fits its `u16`.
    assert!(Native::COUNT <= u16::MAX as usize);
    let mut i = 0;
    while i < Native::COUNT {
        // `ALL[i]` is the key whose discriminant is `i`: `ALL`, `DEFS` and the keys are in one order.
        assert!(Native::ALL[i] as usize == i);
        let d = &DEFS[i];
        // Groups are contiguous and in `Group` order, so a catalog's natives are its groups one after another.
        if i > 0 {
            assert!(DEFS[i - 1].group as u8 <= d.group as u8);
        }
        // Evaluated here for every native, so it cannot fail when the program runs.
        let _ = Native::ALL[i].arity();
        // A kernel native is a leaf: no resource handle anywhere in its signature (resources need the resource table
        // and platform services, which the kernel interface does not give), parameters the kernel interface can read
        // (a scalar, a string or an opaque value), and no extra arguments.
        if matches!(d.group.provider(), Provider::Kernel) {
            assert!(matches!(d.class, Class::Leaf));
            assert!(d.signature.rest.is_none());
            let mut p = 0;
            while p < d.signature.params.len() {
                assert!(kernel_param_ok(&d.signature.params[p]));
                p += 1;
            }
            assert!(!shape_has_handle(&d.signature.ret));
        }
        // Contract versions start at 1 (0 is never a catalog version).
        assert!(d.contract_version >= 1);
        // Names are unique, and say how the native is reached.
        let mut j = 0;
        while j < i {
            assert!(!str_eq(DEFS[j].name, d.name));
            j += 1;
        }
        match d.surface {
            Surface::Function => assert!(!has_dot(d.name)),
            Surface::Method { owner, member, .. } | Surface::Associated { owner, member } => {
                // The catalog name is `Owner.member`, and a member of an owner that fixes a group belongs to it.
                assert!(is_member_name(d.name, owner, member));
                if let Some(g) = owner.group() {
                    assert!(d.group as u8 == g as u8);
                }
            }
        }
        let sig = &d.signature;
        assert!(sig.tparams.len() <= 256);
        let plain = matches!(sig.call_form(), CallForm::Plain);
        let mut k = 0;
        while k < sig.params.len() {
            assert!(shape_ok(
                &sig.params[k],
                sig.tparams.len(),
                false,
                plain,
                d.group,
                0
            ));
            k += 1;
        }
        assert!(shape_ok(
            &sig.ret,
            sig.tparams.len(),
            true,
            plain,
            d.group,
            0
        ));
        if plain {
            // A plain native is a free function or a member of a non-collection owner whose receiver is the owner's
            // leaf type, and the extra arguments of a variadic one are printable (the only bound the analyser reports
            // for them).
            match d.surface {
                Surface::Function => {}
                Surface::Method { owner, .. } => {
                    assert!(!matches!(owner, Owner::Coll(_)));
                    assert!(!sig.params.is_empty() && is_owner_leaf(&sig.params[0], owner));
                }
                Surface::Associated { owner, .. } => assert!(!matches!(owner, Owner::Coll(_))),
            }
            assert!(matches!(sig.rest, None | Some(Bound::Printable)));
        } else {
            // A typed native is not variadic.
            assert!(sig.rest.is_none());
            match d.surface {
                // A free typed native has no type parameter: the analyser binds type parameters through a member's
                // receiver only.
                Surface::Function => assert!(sig.tparams.is_empty()),
                // A collection method's receiver is its collection applied to the type parameters in order, so the
                // receiver's type arguments are the signature's type arguments; another owner's receiver is its leaf.
                Surface::Method { owner, .. } => {
                    assert!(!sig.params.is_empty());
                    match owner {
                        Owner::Coll(coll) => {
                            assert!(is_receiver(&sig.params[0], coll, sig.tparams.len()))
                        }
                        _ => assert!(is_owner_leaf(&sig.params[0], owner)),
                    }
                }
                Surface::Associated { .. } => {}
            }
        }
        i += 1;
    }
    assert!(Group::COUNT <= 8);
    let mut g = 0;
    while g < Group::COUNT {
        assert!(Group::ALL[g] as usize == g);
        g += 1;
    }
    // A handle type's disposer belongs to the type's group, takes exactly one handle of the type and returns `Unit`
    // (infallible) or `Result<Unit, Error>` (fallible).
    assert!(HandleType::COUNT <= u16::MAX as usize);
    let mut h = 0;
    while h < HandleType::COUNT {
        let ty = HandleType::ALL[h];
        assert!(ty as usize == h);
        let def = ty.def();
        assert!(def.contract_version >= 1);
        // Handle type names are unique.
        let mut o = 0;
        while o < h {
            assert!(!str_eq(HandleType::ALL[o].def().name, def.name));
            o += 1;
        }
        let d = &DEFS[def.disposer as usize];
        assert!(d.group as u8 == def.group as u8);
        let sig = &d.signature;
        assert!(matches!(sig.call_form(), CallForm::Plain) && sig.rest.is_none());
        assert!(sig.params.len() == 1 && is_handle(&sig.params[0], ty));
        match sig.ret {
            Shape::Leaf(Leaf::Unit) => assert!(!def.fallible),
            Shape::Result(Shape::Leaf(Leaf::Unit), Shape::Leaf(Leaf::Error)) => {
                assert!(def.fallible)
            }
            _ => panic!("a disposer returns Unit or Result<Unit, Error>"),
        }
        h += 1;
    }
    // Value types: one identity each, names unique among all catalog types, and only capabilities the runtime honours.
    assert!(ValueType::COUNT <= u16::MAX as usize);
    let mut v = 0;
    while v < ValueType::COUNT {
        let ty = ValueType::ALL[v];
        assert!(ty as usize == v);
        let def = ty.def();
        assert!(def.contract_version >= 1);
        assert!(value_caps_ok(def.caps));
        // Only a text has a printed form.
        assert!(!def.caps.contains(Caps::PRINT) || matches!(def.repr, ValueRepr::Text));
        let mut o = 0;
        while o < v {
            assert!(!str_eq(ValueType::ALL[o].def().name, def.name));
            o += 1;
        }
        let mut h = 0;
        while h < HandleType::COUNT {
            assert!(!str_eq(HandleType::ALL[h].def().name, def.name));
            h += 1;
        }
        v += 1;
    }
};

/// Whether `caps` can be declared by an opaque value type: a subset of [`Caps::SUPPORTED`].
const fn value_caps_ok(caps: Caps) -> bool {
    Caps::SUPPORTED.contains(caps)
}

#[cfg(test)]
mod tests;
