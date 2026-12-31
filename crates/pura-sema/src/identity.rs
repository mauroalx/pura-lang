//! Alpha identity foundations (A1.0-F01).
//!
//! Minimal, **additive** identity infrastructure required by the ratified Alpha architecture
//! (ADR-0024; RFC-0003 §*Alpha subset*). It provides the representations that later batches build
//! on — A1.1 (records), A1.2 (enums), A1.3 (generics) — **without** introducing a second type
//! system, a universal identity registry, or any public language surface. Nothing here is exposed
//! to Pura source in A1.0; it is exercised only by internal tests.
//!
//! Identity axes are kept distinct (RFC-0003): this module models **nominal type** identity and
//! **generic-instantiation** identity. Package / module / declaration identity remain owned by the
//! existing semantic model and the (future) A4 resolver; runtime object identity is a VM concern.
//! This module does not conflate them and introduces no cross-context global registry.
//!
//! ## Ownership is structural, not by convention
//!
//! An identity minted by one [`IdentityTable`] must never be reinterpreted by another, even when the
//! two tables assign the **same bare numeric id** (both start at `0`). This is enforced *structurally*,
//! not by caller discipline:
//!
//! * The bare id types ([`NominalTypeId`], [`TypeParamId`], [`TypeInstanceId`]) carry a crate-private
//!   field, so code outside this crate **cannot fabricate** one from a raw number.
//! * Every creation entry point ([`IdentityTable::fresh_nominal`], [`IdentityTable::fresh_type_param`],
//!   and the `intern_*` methods) returns an **origin-carrying** id ([`ScopedNominalId`] /
//!   [`ScopedParamId`] / [`ScopedInstanceId`]) that records *which* table produced it. Origin is
//!   attached at the moment of creation.
//! * The origin-carrying types ([`ScopedNominalId`] / [`ScopedParamId`] / [`ScopedInstanceId`]) are
//!   **opaque**: their fields are crate-private. External code can neither construct one from parts nor
//!   overwrite its origin (`foreign.table = a.id()` does not compile — see each type's `compile_fail`
//!   doctests). Only a read-only origin accessor `table()` is exposed.
//! * There is therefore **no accessible operation that stamps a bare id with a table's origin**: a
//!   foreign id can be neither fabricated, nor hand-built, nor re-branded across the public boundary, so
//!   the re-branding hole is closed **by construction**, not merely validated afterwards.
//!
//! Internally, ids are still stored and compared as compact `u32`s (efficient local identifiers); the
//! origin travels alongside only at the boundaries where confusion is possible.

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::Ty;

/// Process-local source of unique [`TableId`] stamps. This is a monotonic counter, **not** a
/// registry: it stores no tables and is consulted only when a table is created.
static NEXT_TABLE_ID: AtomicU64 = AtomicU64::new(1);

/// Allocates a fresh process-unique [`TableId`], or `None` if the `u64` id space is exhausted.
///
/// Fail-closed: it uses a checked increment, so it **never wraps** back to a live stamp (which would
/// let one table's identities be silently accepted by another). Exhaustion needs 2^64 table creations
/// and is unreachable in practice, but it is handled explicitly rather than assumed impossible — the
/// last stamp handed out is `u64::MAX - 1`; `u64::MAX` is never issued.
fn alloc_table_id() -> Option<TableId> {
    NEXT_TABLE_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |x| x.checked_add(1))
        .ok()
        .map(TableId)
}

/// A process-unique origin stamp for an [`IdentityTable`].
///
/// It distinguishes *which* table produced an identity so that a [`TypeInstanceId`] which is
/// numerically valid in one table is not silently accepted by another. It is an opaque origin
/// marker, never persisted and never meaningful across processes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct TableId(u64);

/// A [`TypeInstanceId`] carried together with the origin of the table that produced it.
///
/// This is the only form in which an instantiation identity crosses a table boundary: it is returned by
/// the `intern_*` constructors and consumed by [`IdentityTable::resolve`] /
/// [`IdentityTable::intern_instance`], which reject a scoped id whose origin is not this table — even
/// when the numeric id is in range here.
///
/// **Opaque:** both fields are crate-private, so external code can neither fabricate one from
/// raw numbers nor re-brand an existing one by overwriting its origin. The only read exposed is the
/// origin ([`ScopedInstanceId::table`]); the bare identifier is never exposed. The following each fail to
/// compile from an external crate (real negative tests, not comments):
///
/// ```compile_fail
/// // (a) overwriting the origin of a foreign id
/// use pura_sema::{identity::IdentityTable, Ty};
/// let a = IdentityTable::new();
/// let mut b = IdentityTable::new();
/// let mut foreign = b.intern_primitive(Ty::Int).unwrap();
/// foreign.table = a.id(); // error[E0616]: field `table` is private
/// ```
/// ```compile_fail
/// // (b) re-branding by constructing from a real bare id paired with a foreign origin.
/// // Both components are of the correct field type (`real.instance: TypeInstanceId`,
/// // `a.id(): TableId`), so the ONLY reason this fails is that the fields are private —
/// // not any type mismatch. If the fields were public this would forge a cross-table id.
/// use pura_sema::{identity::{IdentityTable, ScopedInstanceId}, Ty};
/// let a = IdentityTable::new();
/// let mut b = IdentityTable::new();
/// let real = b.intern_primitive(Ty::Int).unwrap();
/// let _forged = ScopedInstanceId { table: a.id(), instance: real.instance };
/// ```
/// ```compile_fail
/// // (c) replacing the bare identifier
/// use pura_sema::{identity::IdentityTable, Ty};
/// let mut a = IdentityTable::new();
/// let mut i = a.intern_primitive(Ty::Int).unwrap();
/// i.instance = i.instance; // error[E0616]: field `instance` is private
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScopedInstanceId {
    /// The origin table that produced `instance`.
    table: TableId,
    /// The bare (table-local) instantiation id — crate-private, never exposed.
    instance: TypeInstanceId,
}

impl ScopedInstanceId {
    /// The origin table this instantiation id belongs to (read-only; cannot be changed).
    #[must_use]
    pub const fn table(&self) -> TableId {
        self.table
    }
}

/// A [`NominalTypeId`] carried together with the origin of the table that allocated it. Returned by
/// [`IdentityTable::fresh_nominal`] and consumed at the construction boundary so a nominal **base** from
/// another table cannot be reinterpreted here.
///
/// **Opaque:** both fields are crate-private — external code cannot fabricate or re-brand one.
/// Only the origin ([`ScopedNominalId::table`]) is readable. These fail to compile externally:
///
/// ```compile_fail
/// // (a) overwriting the origin of a foreign id
/// use pura_sema::identity::IdentityTable;
/// let a = IdentityTable::new();
/// let mut b = IdentityTable::new();
/// let mut foreign = b.fresh_nominal().unwrap();
/// foreign.table = a.id(); // error[E0616]: field `table` is private
/// ```
/// ```compile_fail
/// // (b) re-branding by constructing from a real bare id paired with a foreign origin.
/// // Both components are of the correct field type (`real.nominal: NominalTypeId`,
/// // `a.id(): TableId`), so the ONLY reason this fails is that the fields are private —
/// // not any type mismatch. If the fields were public this would forge a cross-table id.
/// use pura_sema::identity::{IdentityTable, ScopedNominalId};
/// let a = IdentityTable::new();
/// let mut b = IdentityTable::new();
/// let real = b.fresh_nominal().unwrap();
/// let _forged = ScopedNominalId { table: a.id(), nominal: real.nominal };
/// ```
/// ```compile_fail
/// // (c) replacing the bare identifier
/// use pura_sema::identity::IdentityTable;
/// let mut a = IdentityTable::new();
/// let mut n = a.fresh_nominal().unwrap();
/// n.nominal = n.nominal; // error[E0616]: field `nominal` is private
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScopedNominalId {
    /// The origin table that allocated `nominal`.
    table: TableId,
    /// The bare (table-local) nominal id — crate-private, never exposed.
    nominal: NominalTypeId,
}

impl ScopedNominalId {
    /// The origin table this nominal id belongs to (read-only; cannot be changed).
    #[must_use]
    pub const fn table(&self) -> TableId {
        self.table
    }
}

/// A [`TypeParamId`] carried together with the origin of the table that declared it. Returned by
/// [`IdentityTable::fresh_type_param`] and consumed at the construction boundary so a type **parameter**
/// from another table cannot be reinterpreted here.
///
/// **Opaque:** both fields are crate-private — external code cannot fabricate or re-brand one.
/// Only the origin ([`ScopedParamId::table`]) is readable. These fail to compile externally:
///
/// ```compile_fail
/// // (a) overwriting the origin of a foreign id
/// use pura_sema::identity::{CapabilitySet, IdentityTable};
/// let a = IdentityTable::new();
/// let mut b = IdentityTable::new();
/// let mut foreign = b.fresh_type_param(CapabilitySet::EMPTY).unwrap();
/// foreign.table = a.id(); // error[E0616]: field `table` is private
/// ```
/// ```compile_fail
/// // (b) re-branding by constructing from a real bare id paired with a foreign origin.
/// // Both components are of the correct field type (`real.param: TypeParamId`,
/// // `a.id(): TableId`), so the ONLY reason this fails is that the fields are private —
/// // not any type mismatch. If the fields were public this would forge a cross-table id.
/// use pura_sema::identity::{CapabilitySet, IdentityTable, ScopedParamId};
/// let a = IdentityTable::new();
/// let mut b = IdentityTable::new();
/// let real = b.fresh_type_param(CapabilitySet::EMPTY).unwrap();
/// let _forged = ScopedParamId { table: a.id(), param: real.param };
/// ```
/// ```compile_fail
/// // (c) replacing the bare identifier
/// use pura_sema::identity::{CapabilitySet, IdentityTable};
/// let mut a = IdentityTable::new();
/// let mut p = a.fresh_type_param(CapabilitySet::EMPTY).unwrap();
/// p.param = p.param; // error[E0616]: field `param` is private
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScopedParamId {
    /// The origin table that declared `param`.
    table: TableId,
    /// The bare (table-local) type-parameter id — crate-private, never exposed.
    param: TypeParamId,
}

impl ScopedParamId {
    /// The origin table this type parameter belongs to (read-only; cannot be changed).
    #[must_use]
    pub const fn table(&self) -> TableId {
        self.table
    }
}

/// Returned when an id space is exhausted. Allocation **fails closed** — it never wraps (which
/// would silently reuse a live id) and never panics.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IdExhausted {
    /// The name of the exhausted id space (for diagnostics; never user input).
    pub space: &'static str,
}

/// A monotonic `u32` id allocator that fails closed at exhaustion.
///
/// Ids are assigned in allocation order within one allocator. At `u32::MAX` the next allocation
/// returns [`IdExhausted`] rather than wrapping to `0` and reusing an identity that is still live.
#[derive(Clone, Debug)]
pub struct IdGen {
    space: &'static str,
    next: u32,
}

impl IdGen {
    /// Create an allocator for a named id space.
    #[must_use]
    pub const fn new(space: &'static str) -> Self {
        Self { space, next: 0 }
    }

    /// Allocate the next raw id, or [`IdExhausted`] when the space is full.
    ///
    /// # Errors
    /// Returns [`IdExhausted`] when `u32::MAX` ids have already been allocated.
    pub fn alloc(&mut self) -> Result<u32, IdExhausted> {
        if self.next == u32::MAX {
            return Err(IdExhausted { space: self.space });
        }
        let id = self.next;
        self.next += 1;
        Ok(id)
    }

    /// How many ids have been allocated so far.
    #[must_use]
    pub const fn allocated(&self) -> u32 {
        self.next
    }
}

/// Identity of a nominal composite-type **declaration** (the future records/enums of A1.1/A1.2).
///
/// Two declarations are distinct even when they share a display name: identity is the allocated
/// id, **never** the name. A record declared as `Point` in one module and a different `Point`
/// elsewhere have different [`NominalTypeId`]s.
///
/// The inner value is **crate-private**: a nominal id is obtained only from
/// [`IdentityTable::fresh_nominal`] (as a [`ScopedNominalId`]), so external code cannot fabricate one
/// from a raw number and launder it into a table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct NominalTypeId(u32);

/// Interned identity of a concrete type *instantiation*.
///
/// Equal [`TypeKey`]s always intern to the same `TypeInstanceId`, so `Pair<Int>` built twice has
/// a single identity, while `Pair<Int>` and `Pair<String>` have different identities.
///
/// The inner value is **crate-private**: an instantiation id is obtained only from an `intern_*`
/// constructor (as a [`ScopedInstanceId`]), never fabricated from a raw number outside this crate.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct TypeInstanceId(u32);

/// A type-parameter **capability** (bound) from the closed Alpha set. A generic parameter may require
/// any subset; a concrete type satisfies the parameter iff it provides every required capability.
/// The set is **closed** — there are no open/user-defined bounds in the Alpha foundations.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Capability {
    /// Supports `==` / `!=`.
    Equatable,
    /// Usable as a hash-map/set key (a stricter contract than equality).
    Hashable,
    /// Supports ordering (`<`, `<=`, …).
    Comparable,
    /// Can be rendered by `print` (§9.1).
    Printable,
}

/// A set of [`Capability`] bounds, represented as a compact bitset over the closed capability set.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct CapabilitySet(u8);

impl CapabilitySet {
    /// No capabilities.
    pub const EMPTY: Self = CapabilitySet(0);

    const fn bit(c: Capability) -> u8 {
        match c {
            Capability::Equatable => 1,
            Capability::Hashable => 2,
            Capability::Comparable => 4,
            Capability::Printable => 8,
        }
    }

    /// Returns this set with `c` added.
    #[must_use]
    pub const fn with(self, c: Capability) -> Self {
        CapabilitySet(self.0 | Self::bit(c))
    }

    /// Whether `c` is in the set.
    #[must_use]
    pub const fn contains(self, c: Capability) -> bool {
        self.0 & Self::bit(c) != 0
    }

    /// Whether every capability in `self` is also in `other` (i.e. `other` satisfies these bounds).
    #[must_use]
    pub const fn is_subset_of(self, other: CapabilitySet) -> bool {
        self.0 & other.0 == self.0
    }

    /// The intersection of two capability sets (capabilities present in both).
    #[must_use]
    pub const fn intersect(self, other: CapabilitySet) -> Self {
        CapabilitySet(self.0 & other.0)
    }

    /// A full set of all closed-Alpha capabilities (used as the poison value so a prior error does not
    /// cascade into a bound violation).
    #[must_use]
    pub const fn all() -> Self {
        CapabilitySet(1 | 2 | 4 | 8)
    }

    /// Builds a set from a list of capabilities.
    #[must_use]
    pub fn from_slice(caps: &[Capability]) -> Self {
        caps.iter().fold(Self::EMPTY, |s, &c| s.with(c))
    }
}

/// The capabilities each **primitive** type provides — the primitive capability dictionary. Encodes
/// the adopted Alpha contract: `Float` is **not** `Hashable` (IEEE-754 equality is not a hash
/// contract); `Unit` is **not** `Printable` (§9.1) and not `Hashable`/`Comparable`; `Error` (poison)
/// provides nothing. This is capability *metadata*, not a second type system.
#[must_use]
pub fn primitive_capabilities(ty: Ty) -> CapabilitySet {
    use Capability::{Comparable, Equatable, Hashable, Printable};
    match ty {
        Ty::Int | Ty::Str => {
            CapabilitySet::from_slice(&[Equatable, Hashable, Comparable, Printable])
        }
        Ty::Bool => CapabilitySet::from_slice(&[Equatable, Hashable, Printable]),
        Ty::Float => CapabilitySet::from_slice(&[Equatable, Comparable, Printable]),
        Ty::Unit => CapabilitySet::from_slice(&[Equatable]),
        // `Error` (A3) is printable only; a native handle provides no capability.
        Ty::ErrorValue => CapabilitySet::from_slice(&[Printable]),
        Ty::Handle(_) => CapabilitySet::EMPTY,
        // An opaque value type's capabilities are its catalog declaration, which the analyser reads; this dictionary
        // has no catalog, so it grants none (fail closed).
        Ty::Opaque(_) => CapabilitySet::EMPTY,
        // Records, enums, generic instances and abstract type parameters are not primitives: their
        // capabilities come from structural derivation or declared bounds, not from this dictionary.
        Ty::Record(_)
        | Ty::Enum(_)
        | Ty::Instance(_)
        | Ty::Param(_)
        | Ty::OpenApp(_)
        | Ty::Func(_)
        | Ty::OpenFunc(_) => CapabilitySet::EMPTY,
        Ty::Error => CapabilitySet::EMPTY,
    }
}

/// Whether a primitive `ty` satisfies all of `bounds` (every required capability is provided).
#[must_use]
pub fn primitive_satisfies(ty: Ty, bounds: CapabilitySet) -> bool {
    bounds.is_subset_of(primitive_capabilities(ty))
}

/// Identity of a declared generic **type parameter** (e.g. the `T` of a future `Pair<T>`). Distinct
/// parameters have distinct ids; a parameter carries its declared [`CapabilitySet`] bounds.
///
/// The inner value is **crate-private**: a parameter id is obtained only from
/// [`IdentityTable::fresh_type_param`] (as a [`ScopedParamId`]), never fabricated from a raw number
/// outside this crate.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct TypeParamId(u32);

/// A structural key describing a type for **identity** purposes only.
///
/// This is an identity key, not a second type system: primitives reference the existing [`Ty`].
/// A generic instantiation is a nominal base applied to ordered, already-interned type arguments.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum TypeKey {
    /// A primitive type (`Int`/`Float`/`Bool`/`Str`/`Unit`). `Ty::Error` is rejected by the table.
    Primitive(Ty),
    /// A non-generic nominal type (a record/enum with no type parameters).
    Nominal(NominalTypeId),
    /// A generic **type parameter** used as a type (the `T` inside a generic declaration). This is the
    /// machinery that lets a generic body be represented over its parameters before instantiation.
    Param(TypeParamId),
    /// A generic instantiation: a nominal base applied to ordered type arguments.
    ///
    /// The `base`/`args` are bare, table-local ids and are produced only inside this crate. Build this
    /// across a table boundary via [`IdentityTable::intern_instance`] (which validates each input's
    /// origin), never by hand — bare ids carry no origin, so a hand-built key cannot rule out a foreign
    /// argument.
    Instance {
        /// The generic nominal declaration being instantiated.
        base: NominalTypeId,
        /// The ordered type arguments — bare ids this table produced (validated at the boundary).
        args: Vec<TypeInstanceId>,
    },
}

/// Allocates [`NominalTypeId`]s and interns [`TypeKey`]s to stable [`TypeInstanceId`]s.
///
/// Deterministic: ids are assigned in first-seen order and no iteration-order-dependent work is
/// performed. Append-only: an interned identity is never reused or invalidated, and a lookup of an
/// id this table did not produce returns `None` (a stale or forged id is **not** silently
/// validated). The table owns no global state and does not span contexts.
///
/// Every public entry point that mints an identity returns an **origin-carrying** id, and every public
/// entry point that consumes a referential id takes an origin-carrying one and rejects a foreign origin
/// (see the module-level note on structural ownership). There is deliberately no public bare-id → scoped
/// conversion.
#[derive(Debug)]
pub struct IdentityTable {
    origin: TableId,
    nominals: IdGen,
    instances: IdGen,
    intern: HashMap<TypeKey, TypeInstanceId>,
    keys: Vec<TypeKey>,
    /// Declared type parameters: `param_bounds[i]` is the [`CapabilitySet`] of `TypeParamId(i)`.
    param_bounds: Vec<CapabilitySet>,
    /// Capability metadata for nominal declarations (derived/declared capabilities of records/enums).
    nominal_caps: HashMap<NominalTypeId, CapabilitySet>,
}

impl IdentityTable {
    /// Create an empty identity table with a fresh process-unique origin, or [`IdExhausted`] if the
    /// process-wide table-id space is exhausted (fail-closed; see [`alloc_table_id`]). This is the
    /// non-panicking form.
    ///
    /// # Errors
    /// [`IdExhausted`] when 2^64 tables have been created in this process (physically unreachable).
    pub fn try_new() -> Result<Self, IdExhausted> {
        let origin = alloc_table_id().ok_or(IdExhausted {
            space: "identity-table",
        })?;
        Ok(Self {
            origin,
            nominals: IdGen::new("nominal-type"),
            instances: IdGen::new("type-instance"),
            intern: HashMap::new(),
            keys: Vec::new(),
            param_bounds: Vec::new(),
            nominal_caps: HashMap::new(),
        })
    }

    /// Create an empty identity table with a fresh process-unique origin.
    ///
    /// # Panics
    /// Only if the process-wide table-id space (`u64`) is exhausted — a controlled termination that is
    /// physically unreachable (2^64 table creations). Use [`IdentityTable::try_new`] for the
    /// non-panicking, fail-closed form. Allocation never wraps, so an origin stamp is never reused.
    #[must_use]
    pub fn new() -> Self {
        Self::try_new().expect("identity-table id space exhausted (2^64 tables)")
    }

    /// This table's origin stamp.
    #[must_use]
    pub const fn id(&self) -> TableId {
        self.origin
    }

    // ---- Private origin branding (NOT part of the public API) ----------------------------------
    //
    // These stamp a freshly minted, table-local bare id with this table's origin. They are called only
    // at mint sites (where the bare id provably belongs to this table) and are never exposed, so there
    // is no accessible path that re-brands an arbitrary/foreign bare id.

    const fn brand_instance(&self, instance: TypeInstanceId) -> ScopedInstanceId {
        ScopedInstanceId {
            table: self.origin,
            instance,
        }
    }

    const fn brand_nominal(&self, nominal: NominalTypeId) -> ScopedNominalId {
        ScopedNominalId {
            table: self.origin,
            nominal,
        }
    }

    const fn brand_param(&self, param: TypeParamId) -> ScopedParamId {
        ScopedParamId {
            table: self.origin,
            param,
        }
    }

    // ---- Private range checks over bare ids (ownership = origin + range) ------------------------

    fn nominal_in_range(&self, n: NominalTypeId) -> bool {
        n.0 < self.nominals.allocated()
    }

    fn param_in_range(&self, p: TypeParamId) -> bool {
        (p.0 as usize) < self.param_bounds.len()
    }

    fn instance_in_range(&self, id: TypeInstanceId) -> bool {
        (id.0 as usize) < self.keys.len()
    }

    /// Validates that a scoped nominal belongs to this table (origin + range), returning its bare id.
    fn check_nominal_origin(&self, n: ScopedNominalId) -> Result<NominalTypeId, InternError> {
        if n.table != self.origin {
            return Err(InternError::ForeignNominal(n));
        }
        if !self.nominal_in_range(n.nominal) {
            return Err(InternError::UnknownNominal(n.nominal));
        }
        Ok(n.nominal)
    }

    /// Validates that a scoped type parameter belongs to this table (origin + range), returning its bare id.
    fn check_param_origin(&self, p: ScopedParamId) -> Result<TypeParamId, InternError> {
        if p.table != self.origin {
            return Err(InternError::ForeignParam(p));
        }
        if !self.param_in_range(p.param) {
            return Err(InternError::UnknownParam(p.param));
        }
        Ok(p.param)
    }

    /// Validates that a scoped instance argument belongs to this table (origin + range), returning its bare id.
    fn check_arg_origin(&self, a: ScopedInstanceId) -> Result<TypeInstanceId, InternError> {
        if a.table != self.origin {
            return Err(InternError::ForeignArg(a));
        }
        if !self.instance_in_range(a.instance) {
            return Err(InternError::UnknownArg(a.instance));
        }
        Ok(a.instance)
    }

    /// Resolve a scoped id, rejecting one whose origin is **not** this table.
    ///
    /// A scoped id from another table is rejected here even when `instance` is numerically in range,
    /// because its `table` origin differs. Returns `None` for a foreign origin or an out-of-range id.
    #[must_use]
    pub fn resolve(&self, scoped: ScopedInstanceId) -> Option<&TypeKey> {
        if scoped.table != self.origin {
            return None;
        }
        self.key(scoped.instance)
    }

    /// Whether `scoped` was produced by this table (origin matches and is in range).
    #[must_use]
    pub fn owns_scoped(&self, scoped: ScopedInstanceId) -> bool {
        scoped.table == self.origin && self.instance_in_range(scoped.instance)
    }

    /// Allocate a fresh nominal-type identity for a new composite-type declaration. The returned id
    /// carries this table's origin from the moment of creation.
    ///
    /// # Errors
    /// Returns [`IdExhausted`] if the nominal-type id space is full.
    pub fn fresh_nominal(&mut self) -> Result<ScopedNominalId, IdExhausted> {
        let n = NominalTypeId(self.nominals.alloc()?);
        Ok(self.brand_nominal(n))
    }

    /// Declare a generic **type parameter** with its [`CapabilitySet`] bounds, returning its (origin-
    /// carrying) identity. Parameters are table-local and distinct; the same bounds declared twice yield
    /// two parameters.
    ///
    /// # Errors
    /// [`IdExhausted`] if the type-parameter id space (`u32`) is full (fail-closed, never wraps).
    pub fn fresh_type_param(
        &mut self,
        bounds: CapabilitySet,
    ) -> Result<ScopedParamId, IdExhausted> {
        // The vector index is the id; guard against exceeding the u32 id space without wrapping.
        let next = u32::try_from(self.param_bounds.len()).map_err(|_| IdExhausted {
            space: "type-parameter",
        })?;
        self.param_bounds.push(bounds);
        Ok(self.brand_param(TypeParamId(next)))
    }

    /// The declared bounds of a type parameter, or `None` if `p` is not a parameter this table declared
    /// (a foreign origin or an out-of-range id yields `None`).
    #[must_use]
    pub fn param_bounds(&self, p: ScopedParamId) -> Option<CapabilitySet> {
        if p.table != self.origin {
            return None;
        }
        self.param_bounds.get(p.param.0 as usize).copied()
    }

    /// Whether `p` is a type parameter this table declared (origin + range).
    #[must_use]
    pub fn owns_param(&self, p: ScopedParamId) -> bool {
        p.table == self.origin && self.param_in_range(p.param)
    }

    /// Records the capability metadata of a nominal declaration (the capabilities a record/enum
    /// provides, e.g. derived `Equatable`/`Hashable`). The nominal must be one this table allocated;
    /// a foreign or out-of-range nominal is rejected.
    ///
    /// # Errors
    /// [`InternError::ForeignNominal`] for a nominal from another table, or
    /// [`InternError::UnknownNominal`] if it was not allocated here.
    pub fn set_nominal_capabilities(
        &mut self,
        n: ScopedNominalId,
        caps: CapabilitySet,
    ) -> Result<(), InternError> {
        let bare = self.check_nominal_origin(n)?;
        self.nominal_caps.insert(bare, caps);
        Ok(())
    }

    /// The recorded capability metadata of a nominal declaration (empty if none was recorded, or if the
    /// nominal is foreign / out of range here).
    #[must_use]
    pub fn nominal_capabilities(&self, n: ScopedNominalId) -> CapabilitySet {
        if n.table != self.origin {
            return CapabilitySet::EMPTY;
        }
        self.nominal_caps
            .get(&n.nominal)
            .copied()
            .unwrap_or(CapabilitySet::EMPTY)
    }

    // ---- Public construction boundary ------------------------------------------------
    //
    // All referential inputs crossing into a table — nominal bases, type parameters and instance
    // arguments — are supplied as **origin-scoped** ids (the only form the creation methods hand out) and
    // validated here, so a numerically in-range id from another table cannot be reinterpreted as a local
    // identity. Each mint returns an origin-scoped id too. The bare-id `intern` below is crate-internal
    // only (ownership structurally established by prior allocation in THIS table).

    /// Intern a **primitive** type. Primitives carry no cross-table id (just a [`Ty`]); `Ty::Error` is
    /// rejected. Returns an origin-carrying [`ScopedInstanceId`].
    ///
    /// # Errors
    /// [`InternError::ErrorType`] for the poison type, or [`InternError::Exhausted`].
    pub fn intern_primitive(&mut self, ty: Ty) -> Result<ScopedInstanceId, InternError> {
        let id = self.intern(TypeKey::Primitive(ty))?;
        Ok(self.brand_instance(id))
    }

    /// Intern a **nominal** type from an origin-scoped nominal id. A base from another table is rejected
    /// ([`InternError::ForeignNominal`]) before any identity is minted. Returns an origin-carrying id.
    ///
    /// # Errors
    /// [`InternError::ForeignNominal`], [`InternError::UnknownNominal`], or [`InternError::Exhausted`].
    pub fn intern_nominal(&mut self, n: ScopedNominalId) -> Result<ScopedInstanceId, InternError> {
        let bare = self.check_nominal_origin(n)?;
        let id = self.intern(TypeKey::Nominal(bare))?;
        Ok(self.brand_instance(id))
    }

    /// Intern a **type parameter** used as a type, from an origin-scoped parameter id. A parameter from
    /// another table is rejected ([`InternError::ForeignParam`]). Returns an origin-carrying id.
    ///
    /// # Errors
    /// [`InternError::ForeignParam`], [`InternError::UnknownParam`], or [`InternError::Exhausted`].
    pub fn intern_param(&mut self, p: ScopedParamId) -> Result<ScopedInstanceId, InternError> {
        let bare = self.check_param_origin(p)?;
        let id = self.intern(TypeKey::Param(bare))?;
        Ok(self.brand_instance(id))
    }

    /// Intern a generic **instantiation** from an origin-scoped nominal base and origin-scoped type
    /// arguments — the enforceable cross-table construction boundary. Returns an origin-carrying id.
    ///
    /// **Both** the base and every argument are validated for origin (and range) before any identity is
    /// minted: a base or argument from another table is rejected even when its numeric id is in range
    /// here, closing the cross-table-confusion hole structurally rather than by caller discipline. Once
    /// validated, ids are stored as efficient bare ids (all provably belong to this table). Equal
    /// instantiations intern to one identity.
    ///
    /// # Errors
    /// [`InternError::ForeignNominal`]/[`InternError::ForeignArg`] for a foreign base/argument,
    /// [`InternError::UnknownNominal`]/[`InternError::UnknownArg`] for an in-origin out-of-range id, or
    /// [`InternError::Exhausted`].
    pub fn intern_instance(
        &mut self,
        base: ScopedNominalId,
        args: &[ScopedInstanceId],
    ) -> Result<ScopedInstanceId, InternError> {
        let base_bare = self.check_nominal_origin(base)?;
        let mut bare = Vec::with_capacity(args.len());
        for a in args {
            bare.push(self.check_arg_origin(*a)?);
        }
        let id = self.intern(TypeKey::Instance {
            base: base_bare,
            args: bare,
        })?;
        Ok(self.brand_instance(id))
    }

    /// Intern a type key from **bare** (table-local) ids — crate-internal only.
    ///
    /// This is the internal path used once ownership is structurally established (the ids were produced
    /// by prior allocation/interning in THIS table). It validates referential inputs by range, but bare
    /// ids carry no origin, so this is **not** exposed publicly: external/cross-table construction must
    /// go through the scoped constructors above ([`intern_primitive`](IdentityTable::intern_primitive),
    /// [`intern_nominal`](IdentityTable::intern_nominal), [`intern_param`](IdentityTable::intern_param),
    /// [`intern_instance`](IdentityTable::intern_instance)).
    ///
    /// # Errors
    /// Returns [`InternError`] for an invalid key or an exhausted instance id space.
    pub(crate) fn intern(&mut self, key: TypeKey) -> Result<TypeInstanceId, InternError> {
        self.validate(&key)?;
        if let Some(&id) = self.intern.get(&key) {
            return Ok(id);
        }
        let id = TypeInstanceId(self.instances.alloc().map_err(InternError::Exhausted)?);
        self.intern.insert(key.clone(), id);
        self.keys.push(key);
        Ok(id)
    }

    /// The key for an instantiation id, or `None` if this table never produced that id — crate-internal
    /// (public access is via the origin-checked [`IdentityTable::resolve`]).
    ///
    /// Range-checking here is the stale-identity guard: an id from another table/generation, or a
    /// forged value, that is out of range is rejected rather than silently resolved.
    #[must_use]
    pub(crate) fn key(&self, id: TypeInstanceId) -> Option<&TypeKey> {
        self.keys.get(id.0 as usize)
    }

    fn validate(&self, key: &TypeKey) -> Result<(), InternError> {
        match key {
            TypeKey::Primitive(Ty::Error) => Err(InternError::ErrorType),
            TypeKey::Primitive(_) => Ok(()),
            TypeKey::Nominal(n) => self.require_nominal(*n),
            TypeKey::Param(p) => {
                if self.param_in_range(*p) {
                    Ok(())
                } else {
                    Err(InternError::UnknownParam(*p))
                }
            }
            TypeKey::Instance { base, args } => {
                self.require_nominal(*base)?;
                for a in args {
                    if !self.instance_in_range(*a) {
                        return Err(InternError::UnknownArg(*a));
                    }
                }
                Ok(())
            }
        }
    }

    fn require_nominal(&self, n: NominalTypeId) -> Result<(), InternError> {
        if self.nominal_in_range(n) {
            Ok(())
        } else {
            Err(InternError::UnknownNominal(n))
        }
    }
}

impl Default for IdentityTable {
    fn default() -> Self {
        Self::new()
    }
}

/// Why an [`IdentityTable::intern_instance`] (or another scoped constructor) call was rejected.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InternError {
    /// A nominal base id was not allocated by this table.
    UnknownNominal(NominalTypeId),
    /// A type-parameter id was not declared by this table.
    UnknownParam(TypeParamId),
    /// A type-argument id was not produced by this table.
    UnknownArg(TypeInstanceId),
    /// A scoped nominal **base** was allocated by a **different** table (foreign origin). Rejected at the
    /// construction boundary so a numerically in-range nominal from another table cannot be reused here.
    ForeignNominal(ScopedNominalId),
    /// A scoped type **parameter** was declared by a **different** table (foreign origin).
    ForeignParam(ScopedParamId),
    /// A scoped type-argument id was produced by a **different** table (foreign origin). Rejected at
    /// the construction boundary so a numerically in-range id from another table cannot be
    /// reinterpreted as a local identity.
    ForeignArg(ScopedInstanceId),
    /// `Ty::Error` (the poison type) is not a real identity and cannot be interned.
    ErrorType,
    /// The instance id space is exhausted.
    Exhausted(IdExhausted),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn idgen_allocates_monotonically() {
        let mut g = IdGen::new("t");
        assert_eq!(g.alloc(), Ok(0));
        assert_eq!(g.alloc(), Ok(1));
        assert_eq!(g.allocated(), 2);
    }

    #[test]
    fn idgen_fails_closed_at_exhaustion_without_wrapping() {
        // Same-file test: drive the allocator to the boundary directly (private fields visible).
        let mut g = IdGen {
            space: "t",
            next: u32::MAX,
        };
        assert_eq!(g.alloc(), Err(IdExhausted { space: "t" }));
        // Still exhausted on a second attempt; never wraps to 0.
        assert_eq!(g.alloc(), Err(IdExhausted { space: "t" }));
    }

    #[test]
    fn creation_returns_origin_carrying_ids() {
        // Every mint stamps the id with this table's origin at the moment of creation.
        let mut t = IdentityTable::new();
        let n = t.fresh_nominal().unwrap();
        let p = t.fresh_type_param(CapabilitySet::EMPTY).unwrap();
        let i = t.intern_primitive(Ty::Int).unwrap();
        assert_eq!(n.table, t.id());
        assert_eq!(p.table, t.id());
        assert_eq!(i.table, t.id());
    }

    #[test]
    fn distinct_declarations_have_distinct_nominal_ids_regardless_of_name() {
        let mut t = IdentityTable::new();
        let a = t.fresh_nominal().unwrap();
        let b = t.fresh_nominal().unwrap();
        // Two declarations (even if both were displayed as "Point") are different identities.
        assert_ne!(a, b);
        assert_ne!(a.nominal, b.nominal);
    }

    #[test]
    fn primitive_interns_are_deduplicated() {
        let mut t = IdentityTable::new();
        let i1 = t.intern_primitive(Ty::Int).unwrap();
        let i2 = t.intern_primitive(Ty::Int).unwrap();
        let s = t.intern_primitive(Ty::Str).unwrap();
        assert_eq!(i1, i2);
        assert_ne!(i1, s);
    }

    #[test]
    fn generic_instantiation_identity_is_coherent() {
        let mut t = IdentityTable::new();
        let pair = t.fresh_nominal().unwrap();
        let int = t.intern_primitive(Ty::Int).unwrap();
        let str_ = t.intern_primitive(Ty::Str).unwrap();

        let pair_int_a = t.intern_instance(pair, &[int]).unwrap();
        let pair_int_b = t.intern_instance(pair, &[int]).unwrap();
        let pair_str = t.intern_instance(pair, &[str_]).unwrap();

        // Same base + same args => one identity; different args => different identity.
        assert_eq!(pair_int_a, pair_int_b);
        assert_ne!(pair_int_a, pair_str);
    }

    #[test]
    fn nested_generic_instantiation_is_coherent() {
        let mut t = IdentityTable::new();
        let list = t.fresh_nominal().unwrap();
        let pair = t.fresh_nominal().unwrap();
        let int = t.intern_primitive(Ty::Int).unwrap();
        let pair_int = t.intern_instance(pair, &[int]).unwrap();
        let list_pair_int_1 = t.intern_instance(list, &[pair_int]).unwrap();
        let list_pair_int_2 = t.intern_instance(list, &[pair_int]).unwrap();
        assert_eq!(list_pair_int_1, list_pair_int_2);
        assert!(t.resolve(list_pair_int_1).is_some());
    }

    #[test]
    fn stale_or_forged_ids_are_not_silently_validated() {
        let t = IdentityTable::new();
        // A scoped id this table never produced (its own origin, but out of range) is rejected at the
        // lookup/ownership boundary.
        let forged = ScopedInstanceId {
            table: t.id(),
            instance: TypeInstanceId(9999),
        };
        assert!(!t.owns_scoped(forged));
        assert!(t.resolve(forged).is_none());
        // An out-of-range nominal is not in range (private range check, visible to this child module).
        assert!(!t.nominal_in_range(NominalTypeId(0)));
    }

    #[test]
    fn tables_have_distinct_origins() {
        let a = IdentityTable::new();
        let b = IdentityTable::new();
        assert_ne!(a.id(), b.id());
    }

    #[test]
    fn a_numerically_valid_id_from_another_table_is_rejected() {
        let mut a = IdentityTable::new();
        let mut b = IdentityTable::new();
        // Both tables mint TypeInstanceId(0) for their first primitive — numerically identical bare id.
        let a0 = a.intern_primitive(Ty::Int).unwrap();
        let b0 = b.intern_primitive(Ty::Bool).unwrap();
        assert_eq!(
            a0.instance, b0.instance,
            "same bare numeric id in both tables"
        );
        // Origin-stamped, the two ids are distinct, and a's id is NOT accepted by b (even though 0 is in
        // range in b); resolving it in b must not return b's unrelated key.
        assert_ne!(a0, b0);
        assert!(!b.owns_scoped(a0));
        assert_eq!(b.resolve(a0), None);

        // In its own table it resolves to its real key.
        assert!(a.owns_scoped(a0));
        assert_eq!(a.resolve(a0), Some(&TypeKey::Primitive(Ty::Int)));
    }

    #[test]
    fn scoped_resolution_round_trips_within_a_table() {
        let mut t = IdentityTable::new();
        let n = t.fresh_nominal().unwrap();
        let id = t.intern_nominal(n).unwrap();
        assert!(t.owns_scoped(id));
        assert_eq!(t.resolve(id), Some(&TypeKey::Nominal(n.nominal)));
        // A forged scoped id (this table's origin but out of range) is still rejected.
        let forged = ScopedInstanceId {
            table: t.id(),
            instance: TypeInstanceId(9999),
        };
        assert!(!t.owns_scoped(forged));
        assert_eq!(t.resolve(forged), None);
    }

    #[test]
    fn primitive_capability_dictionary_matches_the_adopted_contract() {
        use Capability::{Comparable, Equatable, Hashable, Printable};
        // Int and String provide all four capabilities.
        for t in [Ty::Int, Ty::Str] {
            let c = primitive_capabilities(t);
            assert!(c.contains(Equatable) && c.contains(Hashable));
            assert!(c.contains(Comparable) && c.contains(Printable));
        }
        // Float is NOT Hashable (IEEE-754 equality is not a hash contract) but is Comparable/Printable.
        let f = primitive_capabilities(Ty::Float);
        assert!(!f.contains(Hashable), "Float must not be Hashable");
        assert!(f.contains(Equatable) && f.contains(Comparable) && f.contains(Printable));
        // Bool is Hashable but not Comparable.
        let b = primitive_capabilities(Ty::Bool);
        assert!(b.contains(Hashable) && !b.contains(Comparable));
        // Unit is not Printable (§9.1) and not Hashable.
        let u = primitive_capabilities(Ty::Unit);
        assert!(!u.contains(Printable) && !u.contains(Hashable));
        // Error (poison) provides nothing.
        assert_eq!(primitive_capabilities(Ty::Error), CapabilitySet::EMPTY);
    }

    #[test]
    fn primitive_satisfaction_respects_bounds() {
        let hashable = CapabilitySet::from_slice(&[Capability::Hashable]);
        assert!(primitive_satisfies(Ty::Int, hashable), "Int is Hashable");
        assert!(
            !primitive_satisfies(Ty::Float, hashable),
            "Float is not Hashable"
        );
        let eq_cmp = CapabilitySet::from_slice(&[Capability::Equatable, Capability::Comparable]);
        assert!(primitive_satisfies(Ty::Float, eq_cmp));
        assert!(
            !primitive_satisfies(Ty::Bool, eq_cmp),
            "Bool is not Comparable"
        );
        // The empty bound set is satisfied by everything, including Unit.
        assert!(primitive_satisfies(Ty::Unit, CapabilitySet::EMPTY));
    }

    #[test]
    fn capability_set_is_a_coherent_bitset() {
        let s = CapabilitySet::from_slice(&[Capability::Equatable, Capability::Printable]);
        assert!(s.contains(Capability::Equatable) && s.contains(Capability::Printable));
        assert!(!s.contains(Capability::Hashable));
        assert!(s.is_subset_of(primitive_capabilities(Ty::Int)));
        assert!(!primitive_capabilities(Ty::Int).is_subset_of(s));
    }

    #[test]
    fn type_parameters_are_distinct_and_carry_bounds() {
        let mut t = IdentityTable::new();
        let hashable = CapabilitySet::from_slice(&[Capability::Hashable]);
        let comparable = CapabilitySet::from_slice(&[Capability::Comparable]);
        let p0 = t.fresh_type_param(hashable).unwrap();
        let p1 = t.fresh_type_param(comparable).unwrap();
        assert_ne!(p0, p1, "distinct parameters have distinct ids");
        assert_eq!(t.param_bounds(p0), Some(hashable));
        assert_eq!(t.param_bounds(p1), Some(comparable));
        assert!(t.owns_param(p0) && t.owns_param(p1));
        // An unknown parameter (own origin, out of range) is not owned and has no bounds.
        let unknown = ScopedParamId {
            table: t.id(),
            param: TypeParamId(999),
        };
        assert!(!t.owns_param(unknown));
        assert_eq!(t.param_bounds(unknown), None);
    }

    #[test]
    fn type_parameter_key_interns_and_rejects_unknown_param() {
        // The Param key integrates type parameters into the identity model (the generic machinery):
        // a parameter can be used as a type, interned to a stable identity; an unknown param is rejected.
        let mut t = IdentityTable::new();
        let p = t.fresh_type_param(CapabilitySet::EMPTY).unwrap();
        let id = t.intern_param(p).unwrap();
        assert_eq!(t.intern_param(p).unwrap(), id, "same param → one identity");
        assert_eq!(t.resolve(id), Some(&TypeKey::Param(p.param)));
        let unknown = ScopedParamId {
            table: t.id(),
            param: TypeParamId(42),
        };
        assert_eq!(
            t.intern_param(unknown),
            Err(InternError::UnknownParam(TypeParamId(42)))
        );
    }

    #[test]
    fn generic_instantiation_over_a_parameter_interns() {
        // `Pair<T>` — a nominal base applied to a type-parameter argument — is representable: the
        // machinery of generics over foundational types, integrated with identity, no public syntax.
        let mut t = IdentityTable::new();
        let pair = t.fresh_nominal().unwrap();
        let tp = t
            .fresh_type_param(CapabilitySet::from_slice(&[Capability::Equatable]))
            .unwrap();
        let t_arg = t.intern_param(tp).unwrap();
        let pair_of_t = t.intern_instance(pair, &[t_arg]).unwrap();
        // Distinct from `Pair<Int>`.
        let int = t.intern_primitive(Ty::Int).unwrap();
        let pair_of_int = t.intern_instance(pair, &[int]).unwrap();
        assert_ne!(pair_of_t, pair_of_int);
    }

    #[test]
    fn nominal_capability_metadata_round_trips() {
        let mut t = IdentityTable::new();
        let rec = t.fresh_nominal().unwrap();
        assert_eq!(
            t.nominal_capabilities(rec),
            CapabilitySet::EMPTY,
            "none by default"
        );
        let caps = CapabilitySet::from_slice(&[Capability::Equatable, Capability::Hashable]);
        t.set_nominal_capabilities(rec, caps).unwrap();
        assert_eq!(t.nominal_capabilities(rec), caps);
        // An unknown nominal (own origin, out of range) cannot carry metadata.
        let unknown = ScopedNominalId {
            table: t.id(),
            nominal: NominalTypeId(999),
        };
        assert_eq!(
            t.set_nominal_capabilities(unknown, caps),
            Err(InternError::UnknownNominal(NominalTypeId(999)))
        );
    }

    #[test]
    fn construction_boundary_rejects_foreign_base_param_and_argument() {
        // Two tables allocate numerically-identical local ids. The public construction boundary
        // must reject a nominal BASE, a type PARAMETER, and an instance ARGUMENT that belong to another
        // table — even though each is numerically in range here — not merely recommend a safer API.
        let mut a = IdentityTable::new();
        let mut b = IdentityTable::new();
        // First nominal / param / instance in each table share bare numeric ids 0.
        let a_base = a.fresh_nominal().unwrap();
        let b_base = b.fresh_nominal().unwrap();
        assert_eq!(
            a_base.nominal, b_base.nominal,
            "numerically identical nominal ids in different tables"
        );
        let a_param = a.fresh_type_param(CapabilitySet::EMPTY).unwrap();
        let b_param = b.fresh_type_param(CapabilitySet::EMPTY).unwrap();
        assert_eq!(
            a_param.param, b_param.param,
            "numerically identical param ids in different tables"
        );
        let a_int = a.intern_primitive(Ty::Int).unwrap();
        let b_int = b.intern_primitive(Ty::Int).unwrap();
        assert_eq!(
            a_int.instance, b_int.instance,
            "numerically identical instance ids in different tables"
        );

        // Own inputs: accepted, and equal instantiations dedup.
        let own = a.intern_instance(a_base, &[a_int]).unwrap();
        let own_again = a.intern_instance(a_base, &[a_int]).unwrap();
        assert_eq!(own, own_again, "equal instantiations share one identity");

        // Foreign BASE (minted by b) → rejected at construction.
        assert_eq!(
            a.intern_instance(b_base, &[a_int]),
            Err(InternError::ForeignNominal(b_base)),
            "a foreign nominal base must be rejected at the boundary"
        );
        assert_eq!(
            a.intern_nominal(b_base),
            Err(InternError::ForeignNominal(b_base)),
            "intern_nominal also rejects a foreign base"
        );

        // Foreign PARAMETER (minted by b) → rejected.
        assert_eq!(
            a.intern_param(b_param),
            Err(InternError::ForeignParam(b_param)),
            "a foreign type parameter must be rejected at the boundary"
        );

        // Foreign ARGUMENT (minted by b) → rejected.
        assert_eq!(
            a.intern_instance(a_base, &[b_int]),
            Err(InternError::ForeignArg(b_int)),
            "a foreign instance argument must be rejected at the boundary"
        );

        // In-origin but out-of-range inputs are still rejected as unknown.
        let a_unknown_base = ScopedNominalId {
            table: a.id(),
            nominal: NominalTypeId(9999),
        };
        assert_eq!(
            a.intern_instance(a_unknown_base, &[a_int]),
            Err(InternError::UnknownNominal(NominalTypeId(9999)))
        );
        let a_unknown_arg = ScopedInstanceId {
            table: a.id(),
            instance: TypeInstanceId(9999),
        };
        assert_eq!(
            a.intern_instance(a_base, &[a_unknown_arg]),
            Err(InternError::UnknownArg(TypeInstanceId(9999)))
        );
    }

    #[test]
    fn try_new_allocates_distinct_fail_closed_origins() {
        // The non-panicking constructor succeeds and hands out distinct, monotonically increasing
        // origin stamps (fail-closed allocation: ids are never reused). Full u64 exhaustion is not
        // testable in practice, but the checked-increment path guarantees it cannot wrap to a live id.
        let a = IdentityTable::try_new().expect("fresh origin");
        let b = IdentityTable::try_new().expect("fresh origin");
        assert_ne!(a.id(), b.id(), "each table gets a distinct origin");
        assert!(b.id() > a.id(), "origins are monotonically increasing");
    }

    #[test]
    fn intern_rejects_invalid_references_and_error_type() {
        // Internal bare-id path (crate-internal `intern`): the validate() guard rejects the poison type
        // and out-of-range referential ids.
        let mut t = IdentityTable::new();
        assert_eq!(
            t.intern(TypeKey::Primitive(Ty::Error)),
            Err(InternError::ErrorType)
        );
        assert_eq!(
            t.intern(TypeKey::Nominal(NominalTypeId(7))),
            Err(InternError::UnknownNominal(NominalTypeId(7)))
        );
        let base = t.fresh_nominal().unwrap();
        assert_eq!(
            t.intern(TypeKey::Instance {
                base: base.nominal,
                args: vec![TypeInstanceId(42)]
            }),
            Err(InternError::UnknownArg(TypeInstanceId(42)))
        );
    }
}
