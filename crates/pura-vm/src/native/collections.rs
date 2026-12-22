//! The generic collection natives (format v8): the members of `List`, `Map` and `Set` that are not instructions, each
//! with a parametric signature (its return type follows from its argument types and is declared at the call site) and
//! implemented over the native context's collection operations. Registered by [`NativeHost::with_collections`],
//! appended after a catalog's existing natives, so existing native indices are unchanged.

use pura_bytecode::{CapabilityBits, CollCtor, NTy, ParamSig, ValTy};

use super::ctx::CollKind;
use super::{NativeFailure, NativeHost};
use crate::value::Value;

fn t() -> NTy {
    NTy::TParam(0)
}
fn v() -> NTy {
    NTy::TParam(1)
}
fn list(e: NTy) -> NTy {
    NTy::Coll(CollCtor::List, vec![e])
}
fn map(k: NTy, v: NTy) -> NTy {
    NTy::Coll(CollCtor::Map, vec![k, v])
}
fn set(e: NTy) -> NTy {
    NTy::Coll(CollCtor::Set, vec![e])
}
fn leaf(v: ValTy) -> NTy {
    NTy::Leaf(v)
}
fn opt(p: NTy) -> NTy {
    NTy::Option(Box::new(p))
}
fn sig(tparams: Vec<CapabilityBits>, params: Vec<NTy>, ret: NTy) -> ParamSig {
    ParamSig {
        tparams,
        params,
        ret,
    }
}

fn arg(args: &[Value], i: usize) -> Result<&Value, NativeFailure> {
    args.get(i).ok_or(NativeFailure::ArgumentContract)
}

impl NativeHost {
    /// Appends the generic collection natives (format v8) to this catalog. Their names are diagnostics only.
    #[must_use]
    pub fn with_collections(mut self) -> Self {
        let any = || vec![CapabilityBits::empty()];
        let hashable = || vec![CapabilityBits::HASHABLE];
        let kv = || vec![CapabilityBits::HASHABLE, CapabilityBits::empty()];
        let (int, bool_, unit) = (leaf(ValTy::Int), leaf(ValTy::Bool), leaf(ValTy::Unit));

        self.push_param(
            "List.push",
            sig(any(), vec![list(t()), t()], unit.clone()),
            |a, c| c.list_push(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "List.remove",
            sig(any(), vec![list(t()), int.clone()], t()),
            |a, c| c.list_remove(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "List.get",
            sig(any(), vec![list(t()), int], opt(t())),
            |a, c| c.list_get(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "List.is_empty",
            sig(any(), vec![list(t())], bool_.clone()),
            |a, c| c.coll_is_empty(arg(a, 0)?, CollKind::List),
        );
        self.push_param(
            "List.clear",
            sig(any(), vec![list(t())], unit.clone()),
            |a, c| c.coll_clear(arg(a, 0)?, CollKind::List),
        );
        self.push_param(
            "List.clone",
            sig(any(), vec![list(t())], list(t())),
            |a, c| c.coll_clone(arg(a, 0)?, CollKind::List),
        );

        self.push_param(
            "Map.get",
            sig(kv(), vec![map(t(), v()), t()], opt(v())),
            |a, c| c.map_get(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "Map.insert",
            sig(kv(), vec![map(t(), v()), t(), v()], opt(v())),
            |a, c| c.map_insert(arg(a, 0)?, arg(a, 1)?, arg(a, 2)?),
        );
        self.push_param(
            "Map.remove",
            sig(kv(), vec![map(t(), v()), t()], opt(v())),
            |a, c| c.map_remove(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "Map.contains_key",
            sig(kv(), vec![map(t(), v()), t()], bool_.clone()),
            |a, c| c.map_contains_key(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "Map.is_empty",
            sig(kv(), vec![map(t(), v())], bool_.clone()),
            |a, c| c.coll_is_empty(arg(a, 0)?, CollKind::Map),
        );
        self.push_param(
            "Map.clear",
            sig(kv(), vec![map(t(), v())], unit.clone()),
            |a, c| c.coll_clear(arg(a, 0)?, CollKind::Map),
        );
        self.push_param(
            "Map.clone",
            sig(kv(), vec![map(t(), v())], map(t(), v())),
            |a, c| c.coll_clone(arg(a, 0)?, CollKind::Map),
        );

        self.push_param(
            "Set.insert",
            sig(hashable(), vec![set(t()), t()], bool_.clone()),
            |a, c| c.set_insert(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "Set.remove",
            sig(hashable(), vec![set(t()), t()], bool_.clone()),
            |a, c| c.set_remove(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "Set.contains",
            sig(hashable(), vec![set(t()), t()], bool_.clone()),
            |a, c| c.set_contains(arg(a, 0)?, arg(a, 1)?),
        );
        self.push_param(
            "Set.from",
            sig(hashable(), vec![list(t())], set(t())),
            |a, c| c.set_from(arg(a, 0)?),
        );
        self.push_param(
            "Set.is_empty",
            sig(hashable(), vec![set(t())], bool_),
            |a, c| c.coll_is_empty(arg(a, 0)?, CollKind::Set),
        );
        self.push_param(
            "Set.clear",
            sig(hashable(), vec![set(t())], unit),
            |a, c| c.coll_clear(arg(a, 0)?, CollKind::Set),
        );
        self.push_param(
            "Set.clone",
            sig(hashable(), vec![set(t())], set(t())),
            |a, c| c.coll_clone(arg(a, 0)?, CollKind::Set),
        );
        self
    }
}
