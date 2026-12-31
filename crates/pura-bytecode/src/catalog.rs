//! The registry of a native catalog: the contracts the verifier checks native calls against, derived from the
//! declarative catalog (`pura_natives`). Nothing about a native is written here; this module only translates the
//! catalog's vocabulary into the verifier's (`NativeSig`, `ParamSig`, `HandleTypeSig`), native by native, in the
//! catalog's index order.

use pura_natives::{
    Arity, Bound, CallForm, Caps, Catalog, Coll, HandleType, Leaf, Native, Shape, ValueType,
};

use crate::verify::{
    HandleTypeSig, NTy, NativeArity, NativeRegistry, NativeRet, NativeSig, ParamSig, ValTy,
};
use crate::{CapabilityBits, CollCtor};

fn caps(b: Bound) -> CapabilityBits {
    match b {
        Bound::Any => CapabilityBits::empty(),
        Bound::Hashable => CapabilityBits::HASHABLE,
        Bound::Printable => CapabilityBits::PRINTABLE,
    }
}

fn ctor(c: Coll) -> CollCtor {
    match c {
        Coll::List => CollCtor::List,
        Coll::Map => CollCtor::Map,
        Coll::Set => CollCtor::Set,
    }
}

/// The id of `h` in `catalog`.
///
/// # Panics
/// Never for a native of `catalog`: a native names only handle types of its own group (checked when the catalog
/// crate is built), and a catalog that has a group has that group's handle types.
fn handle_id(catalog: Catalog, h: HandleType) -> u16 {
    catalog
        .handle_id(h)
        .expect("a catalog has the handle types its natives name")
}

fn leaf(catalog: Catalog, l: Leaf) -> ValTy {
    match l {
        Leaf::Int => ValTy::Int,
        Leaf::Float => ValTy::Float,
        Leaf::Bool => ValTy::Bool,
        Leaf::Str => ValTy::Str,
        Leaf::Unit => ValTy::Unit,
        Leaf::Error => ValTy::Error,
        Leaf::Handle(h) => ValTy::Handle(handle_id(catalog, h)),
        Leaf::Value(v) => ValTy::Opaque(value_type_id(catalog, v)),
    }
}

/// The id of value type `v` in `catalog`.
///
/// # Panics
/// Never for a native of `catalog`: a native names only value types of its own group (checked when the catalog crate
/// is built), and a catalog that has a group has that group's value types.
fn value_type_id(catalog: Catalog, v: ValueType) -> u16 {
    catalog
        .value_type_id(v)
        .expect("a catalog has the value types its natives name")
}

/// The verifier's capability bits of a value type's declared capabilities.
fn value_caps(c: Caps) -> CapabilityBits {
    let mut bits = CapabilityBits::empty();
    for (cap, bit) in [
        (Caps::EQ, CapabilityBits::EQUATABLE),
        (Caps::HASH, CapabilityBits::HASHABLE),
        (Caps::ORD, CapabilityBits::COMPARABLE),
        (Caps::PRINT, CapabilityBits::PRINTABLE),
    ] {
        if c.contains(cap) {
            bits = bits.union(bit);
        }
    }
    bits
}

fn pattern(catalog: Catalog, p: &Shape) -> NTy {
    match p {
        Shape::Leaf(l) => NTy::Leaf(leaf(catalog, *l)),
        Shape::Param(i) => NTy::TParam(*i),
        Shape::Coll(c, args) => {
            NTy::Coll(ctor(*c), args.iter().map(|a| pattern(catalog, a)).collect())
        }
        Shape::Option(a) => NTy::Option(Box::new(pattern(catalog, a))),
        Shape::Result(a, b) => {
            NTy::Result(Box::new(pattern(catalog, a)), Box::new(pattern(catalog, b)))
        }
    }
}

/// The leaf of a plain native's shape (plain signatures have leaf parameters and a plain result).
///
/// # Panics
/// Never for a plain catalog native: [`CallForm::Plain`] holds only for such signatures.
fn plain_leaf(catalog: Catalog, s: &Shape) -> ValTy {
    leaf(
        catalog,
        s.leaf().expect("a plain signature is made of leaves"),
    )
}

fn arity(native: Native) -> NativeArity {
    match native.arity() {
        Arity::Exactly(n) => NativeArity::Fixed(n),
        Arity::AtLeast(n) => NativeArity::AtLeast(n),
    }
}

impl NativeRegistry {
    /// The registry of `catalog`: one contract per native, at the native's index in the catalog, and the catalog's
    /// handle types with their disposers' indices. Two calls with one catalog return equal registries.
    #[must_use]
    pub fn of_catalog(catalog: Catalog) -> NativeRegistry {
        let n = catalog.len();
        let mut sigs = Vec::with_capacity(n);
        let mut params = Vec::with_capacity(n);
        let mut param_sigs = Vec::with_capacity(n);
        for native in catalog.natives() {
            let sig = native.signature();
            match sig.call_form() {
                CallForm::Plain => {
                    sigs.push(NativeSig {
                        arity: arity(native),
                        ret: match &sig.ret {
                            Shape::Option(a) => NativeRet::Option(plain_leaf(catalog, a)),
                            Shape::Result(a, b) => {
                                NativeRet::Result(plain_leaf(catalog, a), plain_leaf(catalog, b))
                            }
                            r => NativeRet::Val(plain_leaf(catalog, r)),
                        },
                        // An argument of an abstract (generic) static type must statically have the bound.
                        arg_caps: sig.rest.map_or(CapabilityBits::empty(), caps),
                    });
                    params.push(sig.params.iter().map(|l| plain_leaf(catalog, l)).collect());
                    param_sigs.push(None);
                }
                CallForm::Typed => {
                    sigs.push(NativeSig {
                        arity: arity(native),
                        // The result is the call site's declared type; this leaf is never used (an ordinary call
                        // of a typed native is rejected).
                        ret: NativeRet::Val(ValTy::Unit),
                        arg_caps: CapabilityBits::empty(),
                    });
                    params.push(Vec::new());
                    param_sigs.push(Some(ParamSig {
                        tparams: sig.tparams.iter().map(|b| caps(*b)).collect(),
                        params: sig.params.iter().map(|p| pattern(catalog, p)).collect(),
                        ret: pattern(catalog, &sig.ret),
                    }));
                }
            }
        }
        let handles = catalog
            .handle_types()
            .map(|h| {
                let def = h.def();
                HandleTypeSig {
                    // A handle type's disposer belongs to the type's group (checked when the catalog crate is
                    // built), so the catalog that has the type has the disposer.
                    disposer: catalog
                        .index_of(def.disposer)
                        .expect("a catalog has the disposers of its handle types"),
                    fallible: def.fallible,
                }
            })
            .collect();
        let ids = catalog
            .natives()
            .map(|n| crate::ContractId::new(n.name(), n.contract_version()))
            .collect();
        let handle_ids = catalog
            .handle_types()
            .map(|h| crate::ContractId::new(h.def().name, h.def().contract_version))
            .collect();
        let value_caps_list = catalog
            .value_types()
            .map(|v| value_caps(v.def().caps))
            .collect();
        let value_ids = catalog
            .value_types()
            .map(|v| crate::ContractId::new(v.def().name, v.def().contract_version))
            .collect();
        NativeRegistry::from_parts(sigs, handles)
            .with_param_types(params)
            .with_param_sigs(param_sigs)
            .with_identities(ids, handle_ids)
            .with_value_types(value_caps_list, value_ids)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{verify, BytecodeModule, FunctionChunk, Instr, PrimTy, TypeExpr};

    const CATALOGS: [Catalog; 8] = [
        Catalog::EMPTY,
        Catalog::PRINT,
        Catalog::STANDARD,
        Catalog::CONFORMANCE,
        Catalog::EMPTY.with_collections(),
        Catalog::PRINT.with_collections(),
        Catalog::STANDARD.with_collections(),
        Catalog::CONFORMANCE.with_collections(),
    ];

    fn trivial_module() -> BytecodeModule {
        let mut f = FunctionChunk::new("main", 0);
        f.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        f.num_registers = 1;
        f.code = vec![Instr::Return { src: None }];
        let mut m = BytecodeModule::new();
        m.functions.push(f);
        m
    }

    /// Every catalog's registry has one contract per native and passes the verifier's own catalog check.
    #[test]
    fn the_registry_of_every_catalog_is_well_formed() {
        for c in CATALOGS {
            let reg = NativeRegistry::of_catalog(c);
            assert_eq!(reg.len(), c.len(), "{c:?}");
            assert_eq!(reg.handle_type_count(), c.handle_type_count(), "{c:?}");
            assert!(verify(&trivial_module(), &reg).is_ok(), "{c:?}");
            assert_eq!(reg, NativeRegistry::of_catalog(c));
        }
    }

    /// Distinct catalogs have distinct registries: a registry equal to a catalog's registry identifies the catalog.
    #[test]
    fn distinct_catalogs_have_distinct_registries() {
        for (i, a) in CATALOGS.iter().enumerate() {
            for b in &CATALOGS[i + 1..] {
                assert_ne!(
                    NativeRegistry::of_catalog(*a),
                    NativeRegistry::of_catalog(*b),
                    "{a:?} {b:?}"
                );
            }
        }
    }

    /// The translation, native by native, against contracts written here by hand.
    #[test]
    fn the_contracts_are_the_catalogs() {
        let c = Catalog::CONFORMANCE.with_collections();
        let reg = NativeRegistry::of_catalog(c);
        let at = |n: Native| c.index_of(n).unwrap() as usize;
        let fixed = |n: u16, ret: NativeRet| NativeSig {
            arity: NativeArity::Fixed(n),
            ret,
            arg_caps: CapabilityBits::empty(),
        };
        // `print`: variadic, each argument printable, no declared parameter.
        assert_eq!(
            reg.get(at(Native::Print)),
            Some(&NativeSig {
                arity: NativeArity::AtLeast(0),
                ret: NativeRet::Val(ValTy::Unit),
                arg_caps: CapabilityBits::PRINTABLE,
            })
        );
        assert_eq!(reg.param_types(at(Native::Print)), Some(&[][..]));
        assert!(reg.param_sig(at(Native::Print)).is_none());
        // A plain native with an `Option` result and two parameters.
        assert_eq!(
            reg.get(at(Native::ErrorSecondary)),
            Some(&fixed(2, NativeRet::Option(ValTy::Error)))
        );
        assert_eq!(
            reg.param_types(at(Native::ErrorSecondary)),
            Some(&[ValTy::Error, ValTy::Int][..])
        );
        // Handle types are stated by their id in the catalog.
        assert_eq!(
            reg.get(at(Native::TestOpen)),
            Some(&fixed(1, NativeRet::Result(ValTy::Handle(0), ValTy::Error)))
        );
        assert_eq!(
            reg.param_types(at(Native::TestUnlock)),
            Some(&[ValTy::Handle(1)][..])
        );
        assert_eq!(
            reg.handle_type(0),
            Some(&HandleTypeSig {
                disposer: 10,
                fallible: true
            })
        );
        assert_eq!(
            reg.handle_type(1),
            Some(&HandleTypeSig {
                disposer: 12,
                fallible: false
            })
        );
        assert_eq!(reg.handle_type(2), None);
        // A generic native: its parametric signature, and the placeholder contract of the ordinary call.
        let t = || NTy::TParam(0);
        let v = || NTy::TParam(1);
        let map = || NTy::Coll(CollCtor::Map, vec![t(), v()]);
        assert_eq!(
            reg.param_sig(at(Native::MapInsert)),
            Some(&ParamSig {
                tparams: vec![CapabilityBits::HASHABLE, CapabilityBits::empty()],
                params: vec![map(), t(), v()],
                ret: NTy::Option(Box::new(v())),
            })
        );
        assert_eq!(
            reg.get(at(Native::MapInsert)),
            Some(&fixed(3, NativeRet::Val(ValTy::Unit)))
        );
        assert_eq!(reg.param_types(at(Native::MapInsert)), Some(&[][..]));
        assert_eq!(
            reg.param_sig(at(Native::SetFrom)),
            Some(&ParamSig {
                tparams: vec![CapabilityBits::HASHABLE],
                params: vec![NTy::Coll(CollCtor::List, vec![t()])],
                ret: NTy::Coll(CollCtor::Set, vec![t()]),
            })
        );
        assert_eq!(
            reg.param_sig(at(Native::ListPush)),
            Some(&ParamSig {
                tparams: vec![CapabilityBits::empty()],
                params: vec![NTy::Coll(CollCtor::List, vec![t()]), t()],
                ret: NTy::Leaf(ValTy::Unit),
            })
        );
        // Composite signatures of free natives: `String -> List<String>`, `Result<Option<String>, Error>`, and a
        // `Float` leaf through the ordinary call.
        let s = || NTy::Leaf(ValTy::Str);
        assert_eq!(
            reg.param_sig(at(Native::TestSplit)),
            Some(&ParamSig {
                tparams: vec![],
                params: vec![s()],
                ret: NTy::Coll(CollCtor::List, vec![s()]),
            })
        );
        assert_eq!(
            reg.param_sig(at(Native::TestLookup)),
            Some(&ParamSig {
                tparams: vec![],
                params: vec![s(), s()],
                ret: NTy::Result(
                    Box::new(NTy::Option(Box::new(s()))),
                    Box::new(NTy::Leaf(ValTy::Error))
                ),
            })
        );
        assert_eq!(
            reg.get(at(Native::TestHalf)),
            Some(&fixed(1, NativeRet::Val(ValTy::Float)))
        );
        assert_eq!(
            reg.param_types(at(Native::TestHalf)),
            Some(&[ValTy::Float][..])
        );
        // Without the collection natives the only parametric signatures are the typed free natives.
        let plain = NativeRegistry::of_catalog(Catalog::CONFORMANCE);
        for i in 0..plain.len() {
            let typed = [Native::TestSplit, Native::TestLookup, Native::TestGlob]
                .iter()
                .any(|n| Catalog::CONFORMANCE.index_of(*n) == Some(i as u32));
            assert_eq!(plain.param_sig(i).is_some(), typed, "{i}");
        }
        assert_eq!(NativeRegistry::of_catalog(Catalog::EMPTY).len(), 0);
    }
}
