//! The declarative native catalog.
//!
//! This crate is the one place where a native function of the language is **declared**: its identity, its catalog
//! name, how source code reaches it, its signature, its execution class and the handle types it works with. It has no
//! dependency and knows nothing about the analyser's types, the bytecode's types or the VM's values. Every layer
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
    /// A handle type of the catalog.
    Handle(HandleType),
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

/// How source code reaches a native.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Surface {
    /// A free function, called by its catalog name.
    Function,
    /// A member of a collection value, `receiver.member(args)`: the receiver is the first parameter. `keeps` says
    /// that the member stores its arguments into the receiver (so an argument outlives the call).
    Method {
        coll: Coll,
        member: &'static str,
        keeps: bool,
    },
    /// An associated function of a collection type, `Coll::member(args)`.
    Associated { coll: Coll, member: &'static str },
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

// ---- the table --------------------------------------------------------------------------------------------------

/// Generates [`Native`], [`Native::ALL`] and the definitions from one list of rows, so the three cannot disagree.
macro_rules! natives {
    (@name function($name:literal)) => { $name };
    (@name method($coll:ident, $member:literal, $keeps:literal)) => {
        concat!(stringify!($coll), ".", $member)
    };
    (@name associated($coll:ident, $member:literal)) => {
        concat!(stringify!($coll), ".", $member)
    };
    (@surface function($name:literal)) => { Surface::Function };
    (@surface method($coll:ident, $member:literal, $keeps:literal)) => {
        Surface::Method { coll: Coll::$coll, member: $member, keeps: $keeps }
    };
    (@surface associated($coll:ident, $member:literal)) => {
        Surface::Associated { coll: Coll::$coll, member: $member }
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

    // `String -> List<String>`: the parts of a comma-separated text.
    TestSplit: TestShapes, Leaf, function("test_split"),
        typed(&[], &[STR], LIST_STR);
    // `Result<Option<String>, Error>`: the value of a key in a `k=v;k=v` text (`Err` when the text says `fail`).
    TestLookup: TestShapes, Leaf, function("test_lookup"),
        typed(&[], &[STR, STR], Shape::Result(&OPTION_STR, &ERROR));
    // A `Float` leaf through the ordinary call: half of the argument.
    TestHalf: TestShapes, Leaf, function("test_half"),
        plain(&[FLOAT], FLOAT);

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
    /// signatures).
    pub const CONFORMANCE: Catalog = Catalog {
        groups: Group::Output.bit()
            | Group::Errors.bit()
            | Group::TestResources.bit()
            | Group::TestShapes.bit(),
    };

    /// The language catalog a program is analysed and compiled against: [`STANDARD`](Catalog::STANDARD), or
    /// [`CONFORMANCE`](Catalog::CONFORMANCE) when `conformance` is set, with the collection natives.
    #[must_use]
    pub const fn language(conformance: bool) -> Catalog {
        if conformance {
            Catalog::CONFORMANCE.with_collections()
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

    /// The method `member` of `coll` and whether it keeps its arguments, or `None`. Natives are examined in index
    /// order, so a method is found after as many comparisons as its position among the collection natives.
    #[must_use]
    pub fn method(self, coll: Coll, member: &str) -> Option<(Native, bool)> {
        self.group_natives(Group::Collections)
            .iter()
            .find_map(|n| match n.def().surface {
                Surface::Method {
                    coll: c,
                    member: m,
                    keeps,
                } if c == coll && m == member => Some((*n, keeps)),
                _ => None,
            })
    }

    /// The associated function `member` of `coll`, or `None`.
    #[must_use]
    pub fn associated(self, coll: Coll, member: &str) -> Option<Native> {
        self.group_natives(Group::Collections)
            .iter()
            .copied()
            .find(|n| {
                matches!(n.def().surface, Surface::Associated { coll: c, member: m } if c == coll && m == member)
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

/// Whether `name` is `coll.member`.
const fn is_member_name(name: &str, coll: Coll, member: &str) -> bool {
    let (n, c, m) = (name.as_bytes(), coll.name().as_bytes(), member.as_bytes());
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
            Surface::Method { coll, member, .. } | Surface::Associated { coll, member } => {
                assert!(is_member_name(d.name, coll, member));
                assert!(matches!(d.group, Group::Collections));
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
            // A plain native is a free function, and the extra arguments of a variadic one are printable (the only
            // bound the analyser reports for them).
            assert!(matches!(d.surface, Surface::Function));
            assert!(matches!(sig.rest, None | Some(Bound::Printable)));
        } else {
            // A typed native is not variadic.
            assert!(sig.rest.is_none());
            match d.surface {
                // A free typed native has no type parameter: the analyser binds type parameters through a member's
                // receiver only.
                Surface::Function => assert!(sig.tparams.is_empty()),
                // A method's receiver is its collection applied to the type parameters in order, so the receiver's
                // type arguments are the signature's type arguments.
                Surface::Method { coll, .. } => {
                    assert!(
                        !sig.params.is_empty()
                            && is_receiver(&sig.params[0], coll, sig.tparams.len())
                    );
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
};

#[cfg(test)]
mod tests;
