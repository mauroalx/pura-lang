//! User-declared members of records and enums: the member tables, their collection, and the static resolution of
//! method calls `recv.name(args)` and associated-function calls `Type::name(args)`.
//!
//! A member is declared in the body of its type, so it always belongs to the module that declares the type (the
//! owner-module rule holds by construction). Each nominal type has one member table; names are unique within it and
//! never equal a field or variant name of the type. A member is private to the owner module unless declared `pub`.
//! A member function is an ordinary function whose name is not bound in any scope: a method call is a direct call
//! with the receiver as its first argument, evaluated once, before the arguments; an associated-function call is a
//! direct call. Nothing is dispatched at run time.

use std::collections::HashMap;

use pura_ast::{member_display_name, Expr, Ident, MemberDecl, NodeId};
use pura_span::Span;

use pura_diagnostics::presented;

use crate::modules::DeclRef;
use crate::{
    codes, modules, Analyzer, Callable, DeclTarget, EscapeKind, FieldTy, FuncId, FuncInfo,
    GenericBase, GenericFuncDef, GenericSite, Ty,
};

/// The nominal type that owns a member table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum MemberKey {
    Record(u32),
    Enum(u32),
    GenericRecord(u32),
    GenericEnum(u32),
}

/// The function a member denotes.
#[derive(Clone, Copy, Debug)]
pub(crate) enum MemberTarget {
    Func(FuncId),
    Generic(u32),
}

/// One entry of a member table.
#[derive(Clone, Debug)]
pub(crate) struct MemberEntry {
    pub(crate) target: MemberTarget,
    /// A method (with the receiver `self`) rather than an associated function.
    pub(crate) receiver: bool,
    pub(crate) public: bool,
    /// The module that declares the owner type (and therefore the member).
    pub(crate) owner_unit: u32,
    /// How many leading type parameters of a generic member are the owner's.
    pub(crate) owner_params: usize,
}

/// The member tables of the program, and the generic function of each generic member (by the node of its name).
#[derive(Default)]
pub(crate) struct MemberTables {
    tables: HashMap<MemberKey, HashMap<String, MemberEntry>>,
    generic_ids: HashMap<NodeId, u32>,
}

impl MemberTables {
    fn lookup(&self, key: MemberKey, name: &str) -> Option<&MemberEntry> {
        self.tables.get(&key)?.get(name)
    }

    fn has_members(&self, key: MemberKey) -> bool {
        self.tables.get(&key).is_some_and(|t| !t.is_empty())
    }

    /// The generic function registered for the member function whose name is node `id`, if it is generic.
    pub(crate) fn generic_of(&self, id: NodeId) -> Option<u32> {
        self.generic_ids.get(&id).copied()
    }
}

impl Analyzer {
    /// Registers the members of the record or enum declared at item `item_ix` of the current module (after the
    /// type and every signature type it can name are known). `taken` are the type's field or variant names, which
    /// no member may reuse. A member whose declaration is rejected is not registered (its body is still analyzed).
    pub(crate) fn collect_members(
        &mut self,
        item_ix: usize,
        owner: &Ident,
        taken: &[&str],
        variants: bool,
        members: &[MemberDecl],
    ) {
        if members.is_empty() {
            return;
        }
        let d = DeclRef {
            unit: u32::try_from(self.cur_unit).unwrap_or(u32::MAX),
            item: u32::try_from(item_ix).unwrap_or(u32::MAX),
        };
        let key = match self.decl_targets.get(&d) {
            Some(DeclTarget::Record(i)) => MemberKey::Record(*i),
            Some(DeclTarget::Enum(i)) => MemberKey::Enum(*i),
            Some(DeclTarget::GenericRecord(i)) => MemberKey::GenericRecord(*i),
            Some(DeclTarget::GenericEnum(i)) => MemberKey::GenericEnum(*i),
            // The type itself was rejected (already reported): its members have no table.
            _ => return,
        };
        let owner_unit = d.unit;
        for m in members {
            let f = &m.func;
            if taken.contains(&f.name.name.as_str()) {
                let what = if variants { "a variant" } else { "a field" };
                self.error(
                    codes::REDECLARATION,
                    format!(
                        "`{}` is already {what} of `{}`; a member cannot have the name of {what}",
                        f.name.name, owner.name
                    ),
                    f.name.span,
                );
                continue;
            }
            if self.members.lookup(key, &f.name.name).is_some() {
                self.error(
                    codes::REDECLARATION,
                    format!(
                        "member `{}` of `{}` is declared more than once",
                        f.name.name, owner.name
                    ),
                    f.name.span,
                );
                continue;
            }
            if !self.members_fit(f.params.len(), "parameters", &f.name) {
                continue;
            }
            let display = member_display_name(&owner.name, &f.name.name);
            let target = if f.generic_params.is_empty() {
                let params: Vec<Ty> = f.params.iter().map(|p| self.resolve_type(&p.ty)).collect();
                let ret = f.ret.as_ref().map_or(Ty::Unit, |t| self.resolve_type(t));
                if let Some(t) = &f.ret {
                    self.check_resource_position(ret, "a function return type", t.span);
                }
                let fid = FuncId(self.model.functions.len() as u32);
                self.model.functions.push(FuncInfo {
                    id: fid,
                    name: self.decl_name(&display),
                    params,
                    ret,
                    decl_span: f.name.span,
                });
                self.model.func_decls.insert(f.name.id, fid);
                MemberTarget::Func(fid)
            } else {
                let params = self.resolve_param_bounds(&f.generic_params);
                let param_map: HashMap<String, u32> = f
                    .generic_params
                    .iter()
                    .enumerate()
                    .map(|(k, p)| (p.name.name.to_string(), k as u32))
                    .collect();
                let param_types: Vec<FieldTy> = f
                    .params
                    .iter()
                    .map(|p| self.resolve_generic_field(&p.ty, &param_map, &params, true))
                    .collect();
                let ret = f.ret.as_ref().map_or(FieldTy::Closed(Ty::Unit), |t| {
                    self.resolve_generic_field(t, &param_map, &params, true)
                });
                if let Some(t) = &f.ret {
                    self.check_field_resource_position(&ret, "a function return type", t.span);
                }
                let geid = self.generic_funcs.len() as u32;
                self.generic_funcs.push(GenericFuncDef {
                    name: self.decl_name(&display),
                    params,
                    param_types,
                    ret,
                    open_apps: Vec::new(), // filled when the body is checked (check_generic_func)
                    open_funcs: Vec::new(),
                });
                self.members.generic_ids.insert(f.name.id, geid);
                MemberTarget::Generic(geid)
            };
            self.members.tables.entry(key).or_default().insert(
                f.name.name.to_string(),
                MemberEntry {
                    target,
                    receiver: m.receiver,
                    public: f.vis == pura_ast::Visibility::Public,
                    owner_unit,
                    owner_params: m.owner_params,
                },
            );
        }
    }

    /// The member table and the type arguments of a value of type `ty`, if `ty` is a record or enum type (or an
    /// application of a generic one, closed or open).
    fn member_key_of(&self, ty: Ty) -> Option<(MemberKey, Vec<Ty>)> {
        match ty {
            Ty::Record(i) => Some((MemberKey::Record(i), Vec::new())),
            Ty::Enum(i) => Some((MemberKey::Enum(i), Vec::new())),
            Ty::Instance(i) => {
                let inst = &self.instances[i as usize];
                Some((key_of_base(inst.base)?, inst.args.clone()))
            }
            Ty::OpenApp(i) => {
                let open = &self.open_apps[i as usize];
                Some((key_of_base(open.base)?, open.args.clone()))
            }
            _ => None,
        }
    }

    /// The display name of the type that owns `key`.
    fn member_owner_name(&self, key: MemberKey) -> String {
        let name = match key {
            MemberKey::Record(i) => &self.records[i as usize].name,
            MemberKey::Enum(i) => &self.enums[i as usize].name,
            MemberKey::GenericRecord(i) => &self.generic_records[i as usize].name,
            MemberKey::GenericEnum(i) => &self.generic_enums[i as usize].name,
        };
        presented(name).into_owned()
    }

    /// Whether the record type of `key` declares a field `name` (enums have no fields).
    fn key_has_field(&self, key: MemberKey, name: &str) -> bool {
        match key {
            MemberKey::Record(i) => self.records[i as usize].field_position(name).is_some(),
            MemberKey::GenericRecord(i) => self.generic_records[i as usize]
                .field_position(name)
                .is_some(),
            MemberKey::Enum(_) | MemberKey::GenericEnum(_) => false,
        }
    }

    /// `E0043` unless the current module may use member `name` of `key` (it is `pub`, or this is its owner module).
    fn check_member_visible(&mut self, key: MemberKey, name: &Ident, entry: &MemberEntry) -> bool {
        if entry.public || u32::try_from(self.cur_unit).ok() == Some(entry.owner_unit) {
            return true;
        }
        let owner = self.member_owner_name(key);
        let module = self
            .unit_names
            .get(entry.owner_unit as usize)
            .map_or_else(String::new, |m| presented(m).into_owned());
        self.error(
            modules::codes::PRIVATE_DECL,
            format!(
                "member `{}` of `{owner}` is private to module `{module}`",
                name.name
            ),
            name.span,
        );
        false
    }

    /// Types `recv.name(args)` as a call of a user-declared method, if the receiver's type has a member table and no
    /// field `name` (fields are resolved first). `None` leaves the call to the field-call typing. `recv_ty` is the
    /// already inferred receiver type.
    pub(crate) fn try_infer_method_call(
        &mut self,
        id: NodeId,
        recv_ty: Ty,
        field: &Ident,
        type_args: &[pura_ast::TypeRef],
        args: &[Expr],
        span: Span,
    ) -> Option<Ty> {
        let (key, recv_args) = self.member_key_of(recv_ty)?;
        if self.key_has_field(key, &field.name) {
            return None;
        }
        let Some(entry) = self.members.lookup(key, &field.name).cloned() else {
            if !self.members.has_members(key) {
                return None;
            }
            for x in args {
                self.infer_expr(x);
            }
            let shown = self.ty_display(recv_ty);
            self.error(
                codes::NO_MEMBER,
                format!("no field or method `{}` on `{shown}`", field.name),
                field.span,
            );
            return Some(Ty::Error);
        };
        if !entry.receiver {
            for x in args {
                self.infer_expr(x);
            }
            let owner = self.member_owner_name(key);
            self.error(
                codes::NO_MEMBER,
                format!(
                    "`{}` is an associated function of `{owner}`, not a method: call it as `{owner}::{}(…)`",
                    field.name, field.name
                ),
                field.span,
            );
            return Some(Ty::Error);
        }
        if !self.check_member_visible(key, field, &entry) {
            for x in args {
                self.infer_expr(x);
            }
            return Some(Ty::Error);
        }
        let owner = self.member_owner_name(key);
        let name = member_display_name(&owner, &field.name);
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                format!("a call of `{name}` is not a constant expression"),
                span,
            );
            return Some(Ty::Error);
        }
        let ty = self.type_member_call(
            id,
            &entry,
            &name,
            field.span,
            Some(recv_ty),
            &recv_args,
            type_args,
            args,
            span,
        );
        self.model.member_calls.insert(id);
        Some(ty)
    }

    /// `E0031` for type arguments written on a call `recv.name::<…>(…)` whose callee is not a generic method: a member
    /// of a collection, or a field of function type. The arguments are still typed for their own diagnostics.
    pub(crate) fn reject_member_type_args(
        &mut self,
        recv_ty: Ty,
        field: &Ident,
        args: &[Expr],
    ) -> Ty {
        for x in args {
            self.infer_expr(x);
        }
        let shown = self.ty_display(recv_ty);
        self.error(
            codes::GENERICS_SEMA_PENDING,
            format!(
                "`{}` of `{shown}` takes no type arguments: only a generic method does",
                field.name
            ),
            field.span,
        );
        Ty::Error
    }

    /// `E0062` for `recv.name` (no call) naming a method or associated function of the receiver's type, if the type
    /// has no field `name`. `None` when `name` is not a member (the field typing reports).
    pub(crate) fn member_named_without_call(&mut self, recv_ty: Ty, field: &Ident) -> Option<Ty> {
        let (key, _) = self.member_key_of(recv_ty)?;
        if self.key_has_field(key, &field.name) {
            return None;
        }
        self.members.lookup(key, &field.name)?;
        let shown = self.ty_display(recv_ty);
        self.error(
            codes::MEMBER_WITHOUT_CALL,
            format!(
                "`{}` is a member of `{shown}` and must be called: `….{}(…)`; members are not values",
                field.name, field.name
            ),
            field.span,
        );
        Some(Ty::Error)
    }

    /// The member table an associated path `Type[::<…>]::name` refers to, if `Type` names a record, or an enum without
    /// a variant `name` (variants resolve first), that has a member `name`.
    pub(crate) fn assoc_member_of(&self, owner: &Ident, name: &str) -> Option<MemberKey> {
        let key = if let Some(&i) = self.record_index.get(&owner.name) {
            MemberKey::Record(i)
        } else if let Some(&i) = self.generic_record_index.get(&owner.name) {
            MemberKey::GenericRecord(i)
        } else if let Some(&i) = self.enum_index.get(&owner.name) {
            if self.enums[i as usize].variant_position(name).is_some() {
                return None;
            }
            MemberKey::Enum(i)
        } else if let Some(&i) = self.generic_enum_index.get(&owner.name) {
            if self.generic_enums[i as usize]
                .variant_position(name)
                .is_some()
            {
                return None;
            }
            MemberKey::GenericEnum(i)
        } else {
            return None;
        };
        self.members.lookup(key, name).map(|_| key)
    }

    /// Types `Type[::<A…>]::name(args)` as a call of the associated function `name` of `key` (see
    /// [`Self::assoc_member_of`]). The path's type arguments, when written, are the owner type's; a member's own type
    /// parameters are inferred from the arguments.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn infer_assoc_call(
        &mut self,
        id: NodeId,
        key: MemberKey,
        owner: &Ident,
        type_args: &[pura_ast::TypeRef],
        name: &Ident,
        member_type_args: &[pura_ast::TypeRef],
        args: &[Expr],
        span: Span,
    ) -> Ty {
        let entry = self
            .members
            .lookup(key, &name.name)
            .cloned()
            .expect("checked by `assoc_member_of`");
        let owner_name = self.member_owner_name(key);
        let called = span.hi > name.span.hi;
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                format!("`{owner_name}::{}` is not a constant expression", name.name),
                span,
            );
            return Ty::Error;
        }
        if !called {
            self.error(
                codes::MEMBER_WITHOUT_CALL,
                format!(
                    "`{owner_name}::{}` is a member and must be called: `{owner_name}::{}(…)`; members are not values",
                    name.name, name.name
                ),
                name.span,
            );
            return Ty::Error;
        }
        if entry.receiver {
            for x in args {
                self.infer_expr(x);
            }
            self.error(
                codes::NO_MEMBER,
                format!(
                    "`{}` is a method of `{owner_name}`, not an associated function: call it on a value, \
                     `value.{}(…)`",
                    name.name, name.name
                ),
                name.span,
            );
            return Ty::Error;
        }
        if !self.check_member_visible(key, name, &entry) {
            for x in args {
                self.infer_expr(x);
            }
            return Ty::Error;
        }
        // The owner's type arguments from the path, when written (a non-generic owner takes none).
        let mut fixed: Vec<Ty> = Vec::new();
        if !type_args.is_empty() {
            if type_args.len() != entry.owner_params {
                for x in args {
                    self.infer_expr(x);
                }
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "type `{}` takes {} type argument(s), found {}",
                        owner.name,
                        entry.owner_params,
                        type_args.len()
                    ),
                    owner.span,
                );
                return Ty::Error;
            }
            fixed = type_args.iter().map(|t| self.resolve_type(t)).collect();
            if fixed.contains(&Ty::Error) {
                for x in args {
                    self.infer_expr(x);
                }
                return Ty::Error;
            }
        }
        // A member's own type arguments are written after the owner's: when the owner is generic, its type arguments
        // are written too (`Type::<A>::name::<B>(…)`), so no type argument is half given and half inferred.
        if !member_type_args.is_empty() && entry.owner_params > 0 && type_args.is_empty() {
            for x in args {
                self.infer_expr(x);
            }
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "the type arguments of `{owner_name}` must be written with those of `{}`: \
                     `{owner_name}::<…>::{}::<…>(…)`",
                    name.name, name.name
                ),
                owner.span,
            );
            return Ty::Error;
        }
        let display = member_display_name(&owner_name, &name.name);
        let ty = self.type_member_call(
            id,
            &entry,
            &display,
            name.span,
            None,
            &fixed,
            member_type_args,
            args,
            span,
        );
        self.model.assoc_calls.insert(id);
        ty
    }

    /// Types a direct call of member `entry` and records its target at node `id`. `recv_ty` is the receiver's type
    /// (a method call: the receiver is the first argument, already inferred); `fixed` are the owner's type arguments
    /// when they are known (from the receiver or the path).
    #[allow(clippy::too_many_arguments)]
    fn type_member_call(
        &mut self,
        id: NodeId,
        entry: &MemberEntry,
        name: &str,
        name_span: Span,
        recv_ty: Option<Ty>,
        fixed: &[Ty],
        type_args: &[pura_ast::TypeRef],
        args: &[Expr],
        span: Span,
    ) -> Ty {
        let given = usize::from(recv_ty.is_some());
        match entry.target {
            MemberTarget::Func(_) if !type_args.is_empty() => {
                for x in args {
                    self.infer_expr(x);
                }
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!("`{name}` is not generic and takes no type arguments"),
                    name_span,
                );
                Ty::Error
            }
            MemberTarget::Func(fid) => {
                let (params, ret) = {
                    let info = &self.model.functions[fid.0 as usize];
                    (info.params.clone(), info.ret)
                };
                self.model.calls.insert(id, Callable::Func(fid));
                let want = params.len().saturating_sub(given);
                if args.len() != want {
                    for x in args {
                        self.infer_expr(x);
                    }
                    self.error(
                        codes::ARITY,
                        format!("`{name}` expects {want} argument(s), found {}", args.len()),
                        span,
                    );
                    return ret;
                }
                for (x, &p) in args.iter().zip(&params[given..]) {
                    let t = self.infer_expr_expecting(x, p);
                    if t != Ty::Error && p != Ty::Error && t != p {
                        let (want, got) = (self.ty_display(p), self.ty_display(t));
                        self.error(
                            codes::ARG_TYPE,
                            format!("argument of `{name}` has type `{got}`, expected `{want}`"),
                            x.span(),
                        );
                    }
                }
                self.note_escapes(args, EscapeKind::PassedAsArgument);
                ret
            }
            MemberTarget::Generic(geid) => {
                let mut arg_tys: Vec<Ty> = Vec::with_capacity(args.len() + given);
                let mut arg_spans: Vec<Span> = Vec::with_capacity(args.len() + given);
                if let Some(t) = recv_ty {
                    arg_tys.push(t);
                    arg_spans.push(name_span);
                }
                for x in args {
                    arg_tys.push(self.infer_expr(x));
                    arg_spans.push(x.span());
                }
                self.note_escapes(args, EscapeKind::PassedAsArgument);
                let site = GenericSite {
                    geid,
                    name,
                    span: name_span,
                    fixed,
                };
                self.infer_generic_call_at(id, &site, type_args, None, &arg_tys, &arg_spans)
            }
        }
    }
}

impl Analyzer {
    /// `E0045` for a public member of a public type whose signature names a non-public type: the member is usable
    /// outside its module, so its signature must be too (the rule of public top-level functions).
    pub(crate) fn check_members_private_in_public(&mut self, units: &[modules::UnitInput<'_>]) {
        for (u, unit) in units.iter().enumerate() {
            for (i, item) in unit.program.items.iter().enumerate() {
                let (owner, vis, members) = match item {
                    pura_ast::Item::Record(r) => (&r.name, r.vis, &r.members),
                    pura_ast::Item::Enum(e) => (&e.name, e.vis, &e.members),
                    _ => continue,
                };
                if vis != pura_ast::Visibility::Public || members.is_empty() {
                    continue;
                }
                let d = DeclRef {
                    unit: u as u32,
                    item: i as u32,
                };
                let key = match self.decl_targets.get(&d) {
                    Some(DeclTarget::Record(i)) => MemberKey::Record(*i),
                    Some(DeclTarget::Enum(i)) => MemberKey::Enum(*i),
                    Some(DeclTarget::GenericRecord(i)) => MemberKey::GenericRecord(*i),
                    Some(DeclTarget::GenericEnum(i)) => MemberKey::GenericEnum(*i),
                    _ => continue,
                };
                for m in members {
                    if m.func.vis != pura_ast::Visibility::Public {
                        continue;
                    }
                    let Some(entry) = self.members.lookup(key, &m.func.name.name) else {
                        continue;
                    };
                    let mut tys: Vec<Ty> = Vec::new();
                    let mut fields: Vec<FieldTy> = Vec::new();
                    match entry.target {
                        MemberTarget::Func(fid) => {
                            let info = &self.model.functions[fid.0 as usize];
                            tys.extend(info.params.iter().copied());
                            tys.push(info.ret);
                        }
                        MemberTarget::Generic(g) => {
                            let f = &self.generic_funcs[g as usize];
                            fields.extend(f.param_types.iter().cloned());
                            fields.push(f.ret.clone());
                        }
                    }
                    let mut bases: Vec<GenericBase> = Vec::new();
                    while let Some(f) = fields.pop() {
                        match f {
                            FieldTy::Param(_) => {}
                            FieldTy::Closed(t) => tys.push(t),
                            FieldTy::App(b, args) => {
                                bases.push(b);
                                fields.extend(args);
                            }
                            FieldTy::Func(ps, r) => {
                                fields.extend(ps);
                                fields.push(*r);
                            }
                        }
                    }
                    if let Some(private) = self.first_private_nominal(&tys, &bases) {
                        self.error(
                            modules::codes::PRIVATE_IN_PUBLIC,
                            format!(
                                "public member `{}` exposes the non-public type `{private}`",
                                member_display_name(&owner.name, &m.func.name.name)
                            ),
                            m.func.name.span,
                        );
                    }
                }
            }
        }
    }
}

/// The member table of a generic base: a user record or enum. The built-in collections have their own members
/// (resolved before user members are consulted), so they have none here.
fn key_of_base(base: GenericBase) -> Option<MemberKey> {
    match base {
        GenericBase::Record(r) => Some(MemberKey::GenericRecord(r)),
        GenericBase::Enum(e) => Some(MemberKey::GenericEnum(e)),
        GenericBase::Coll(_) => None,
    }
}
