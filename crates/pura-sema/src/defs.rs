//! Composite type definitions and the name index of their members.
//!
//! The member list of a definition (record fields, enum variants) is private: it is set only through `set_fields` /
//! `set_variants`, which rebuild the [`MemberIndex`] from the new members, and read through the read-only accessors.
//! So the index always describes the members it is consulted for.

use crate::{EnumVariantDef, FieldTy, Ty};

/// The positions of a declaration's members (fields or variants) sorted by member name, equal names in declaration
/// order. A member is found by name with a binary search and without allocating; the first declared member of a name
/// is the one found, as with a scan in declaration order. Built whenever the members are set, so it always describes
/// them.
#[derive(Clone, Debug, Default)]
pub struct MemberIndex(Box<[usize]>);

impl MemberIndex {
    pub(crate) fn new<T>(members: &[T], name: impl Fn(&T) -> &str) -> Self {
        let mut order: Vec<usize> = (0..members.len()).collect();
        // A stable sort: equal names keep declaration order.
        order.sort_by(|&a, &b| name(&members[a]).cmp(name(&members[b])));
        MemberIndex(order.into_boxed_slice())
    }

    pub(crate) fn position<T>(
        &self,
        members: &[T],
        name: impl Fn(&T) -> &str,
        wanted: &str,
    ) -> Option<usize> {
        debug_assert_eq!(self.0.len(), members.len());
        let at = self
            .0
            .partition_point(|&k| members.get(k).is_some_and(|m| name(m) < wanted));
        let k = *self.0.get(at)?;
        (name(members.get(k)?) == wanted).then_some(k)
    }
}

/// A resolved record type definition (A1.1): the declaration name and its ordered `(field, type)`
/// pairs. Consumed by lowering to build the bytecode type-definition section.
#[derive(Clone, Debug)]
pub struct RecordDef {
    pub name: String,
    fields: Vec<(String, Ty)>,
    field_index: MemberIndex,
    /// Per field, in declaration order: whether it is private to the declaring module (`priv`).
    private: Box<[bool]>,
    /// The position of the first private field (computed with `private`, so a construction check is O(1)).
    first_private: Option<usize>,
}

impl RecordDef {
    /// A definition named `name` with no fields yet; they are set once resolved ([`RecordDef::set_fields`]).
    pub(crate) fn new(name: String) -> Self {
        RecordDef {
            name,
            fields: Vec::new(),
            field_index: MemberIndex::default(),
            private: Box::default(),
            first_private: None,
        }
    }

    /// The fields, in declaration order.
    #[must_use]
    pub fn fields(&self) -> &[(String, Ty)] {
        &self.fields
    }

    /// The position of the field named `name`, if the record has one.
    #[must_use]
    pub fn field_position(&self, name: &str) -> Option<usize> {
        self.field_index
            .position(&self.fields, |f| f.0.as_str(), name)
    }

    /// Whether the field at `position` is private to the declaring module.
    #[must_use]
    pub fn field_is_private(&self, position: usize) -> bool {
        self.private.get(position).copied().unwrap_or(false)
    }

    /// The first private field, in declaration order, if the record has one.
    #[must_use]
    pub fn first_private_field(&self) -> Option<&str> {
        Some(self.fields.get(self.first_private?)?.0.as_str())
    }

    /// Sets the fields as `(name, type, private)` triples; the field index and the privacy flags are rebuilt from
    /// the same list, so they always describe the fields.
    pub(crate) fn set_fields(&mut self, fields: Vec<(String, Ty, bool)>) {
        let (fields, private): (Vec<(String, Ty)>, Vec<bool>) =
            fields.into_iter().map(|(n, t, p)| ((n, t), p)).unzip();
        self.field_index = MemberIndex::new(&fields, |f| f.0.as_str());
        self.fields = fields;
        self.first_private = private.iter().position(|&p| p);
        self.private = private.into_boxed_slice();
    }
}

/// A resolved enum type definition (A1.2): the declaration name and its ordered variants. Consumed by
/// lowering to build the bytecode type-definition section. Nominal identity, value semantics.
#[derive(Clone, Debug)]
pub struct EnumDef {
    pub name: String,
    variants: Vec<EnumVariantDef>,
    variant_index: MemberIndex,
}

impl EnumDef {
    /// A definition named `name` with no variants yet; they are set once resolved ([`EnumDef::set_variants`]).
    pub(crate) fn new(name: String) -> Self {
        EnumDef {
            name,
            variants: Vec::new(),
            variant_index: MemberIndex::default(),
        }
    }

    /// The variants, in declaration order.
    #[must_use]
    pub fn variants(&self) -> &[EnumVariantDef] {
        &self.variants
    }

    /// The position (tag) of the variant named `name`, if the enum has one.
    #[must_use]
    pub fn variant_position(&self, name: &str) -> Option<usize> {
        self.variant_index
            .position(&self.variants, |v| v.name.as_str(), name)
    }

    pub(crate) fn set_variants(&mut self, variants: Vec<EnumVariantDef>) {
        self.variant_index = MemberIndex::new(&variants, |v| v.name.as_str());
        self.variants = variants;
    }
}

/// A generic record definition (A1.3): the declaration name, the ordered bounds of its type parameters,
/// and its fields as open field types. Instantiated to concrete field types by substituting concrete
/// type arguments for the parameters (see [`Analyzer::subst_field`]).
#[derive(Clone, Debug)]
pub struct GenericRecordDef {
    pub name: String,
    pub params: Vec<crate::identity::CapabilitySet>,
    fields: Vec<(String, FieldTy)>,
    field_index: MemberIndex,
    /// Per field, in declaration order: whether it is private to the declaring module (`priv`).
    private: Box<[bool]>,
    /// The position of the first private field (computed with `private`, so a construction check is O(1)).
    first_private: Option<usize>,
}

impl GenericRecordDef {
    /// A definition named `name` with no fields yet; they are set once resolved ([`GenericRecordDef::set_fields`]).
    pub(crate) fn new(name: String, params: Vec<crate::identity::CapabilitySet>) -> Self {
        GenericRecordDef {
            name,
            params,
            fields: Vec::new(),
            field_index: MemberIndex::default(),
            private: Box::default(),
            first_private: None,
        }
    }

    /// The fields, in declaration order.
    #[must_use]
    pub fn fields(&self) -> &[(String, FieldTy)] {
        &self.fields
    }

    /// The position of the field named `name`, if the record has one.
    #[must_use]
    pub fn field_position(&self, name: &str) -> Option<usize> {
        self.field_index
            .position(&self.fields, |f| f.0.as_str(), name)
    }

    /// Whether the field at `position` is private to the declaring module.
    #[must_use]
    pub fn field_is_private(&self, position: usize) -> bool {
        self.private.get(position).copied().unwrap_or(false)
    }

    /// The first private field, in declaration order, if the record has one.
    #[must_use]
    pub fn first_private_field(&self) -> Option<&str> {
        Some(self.fields.get(self.first_private?)?.0.as_str())
    }

    /// Sets the fields as `(name, type, private)` triples; the field index and the privacy flags are rebuilt from
    /// the same list, so they always describe the fields.
    pub(crate) fn set_fields(&mut self, fields: Vec<(String, FieldTy, bool)>) {
        let (fields, private): (Vec<(String, FieldTy)>, Vec<bool>) =
            fields.into_iter().map(|(n, t, p)| ((n, t), p)).unzip();
        self.field_index = MemberIndex::new(&fields, |f| f.0.as_str());
        self.fields = fields;
        self.first_private = private.iter().position(|&p| p);
        self.private = private.into_boxed_slice();
    }
}

/// A generic enum definition (A1.3): the declaration name, the ordered parameter bounds, and its ordered
/// variants as `(name, open payload types)`. Instantiated by substituting concrete type arguments.
#[derive(Clone, Debug)]
pub struct GenericEnumDef {
    pub name: String,
    pub params: Vec<crate::identity::CapabilitySet>,
    variants: Vec<(String, Vec<FieldTy>)>,
    variant_index: MemberIndex,
}

impl GenericEnumDef {
    /// A definition named `name` with no variants yet; they are set once resolved ([`GenericEnumDef::set_variants`]).
    pub(crate) fn new(name: String, params: Vec<crate::identity::CapabilitySet>) -> Self {
        GenericEnumDef {
            name,
            params,
            variants: Vec::new(),
            variant_index: MemberIndex::default(),
        }
    }

    /// The variants, in declaration order.
    #[must_use]
    pub fn variants(&self) -> &[(String, Vec<FieldTy>)] {
        &self.variants
    }

    /// The position (tag) of the variant named `name`, if the enum has one.
    #[must_use]
    pub fn variant_position(&self, name: &str) -> Option<usize> {
        self.variant_index
            .position(&self.variants, |v| v.0.as_str(), name)
    }

    pub(crate) fn set_variants(&mut self, variants: Vec<(String, Vec<FieldTy>)>) {
        self.variant_index = MemberIndex::new(&variants, |v| v.0.as_str());
        self.variants = variants;
    }
}
