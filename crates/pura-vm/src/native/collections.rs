//! The generic collection natives (format v8) that are plain functions: the members of `List`, `Map` and `Set` that
//! are neither instructions nor context-free members, each implemented over the native context's collection
//! operations. Which native each function implements is stated once, in the binding of the native catalog.

use super::ctx::CollKind;
use super::ctx::LeafCtx;
use super::NativeFailure;
use crate::value::Value;

type R = Result<Value, NativeFailure>;

fn arg(args: &[Value], i: usize) -> Result<&Value, NativeFailure> {
    args.get(i).ok_or(NativeFailure::ArgumentContract)
}

pub(super) fn list_remove(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.list_remove(arg(a, 0)?, arg(a, 1)?)
}
pub(super) fn list_get(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.list_get(arg(a, 0)?, arg(a, 1)?)
}
pub(super) fn list_clear(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.coll_clear(arg(a, 0)?, CollKind::List)
}
pub(super) fn list_clone(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.coll_clone(arg(a, 0)?, CollKind::List)
}
pub(super) fn map_get(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.map_get(arg(a, 0)?, arg(a, 1)?)
}
pub(super) fn map_insert(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.map_insert(arg(a, 0)?, arg(a, 1)?, arg(a, 2)?)
}
pub(super) fn map_remove(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.map_remove(arg(a, 0)?, arg(a, 1)?)
}
pub(super) fn map_clear(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.coll_clear(arg(a, 0)?, CollKind::Map)
}
pub(super) fn map_clone(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.coll_clone(arg(a, 0)?, CollKind::Map)
}
pub(super) fn set_from(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.set_from(arg(a, 0)?)
}
pub(super) fn set_clear(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.coll_clear(arg(a, 0)?, CollKind::Set)
}
pub(super) fn set_clone(a: &[Value], c: &mut LeafCtx<'_, '_>) -> R {
    c.coll_clone(arg(a, 0)?, CollKind::Set)
}
