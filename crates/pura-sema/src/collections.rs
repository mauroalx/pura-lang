//! Semantic analysis of the built-in collections (A5): the prelude type constructors `List<T>`, `Map<K, V>`, `Set<T>`
//! and `Weak<C>`, collection literals, index steps and writes, members and associated functions, `weak(…)`, the `for`
//! loop with its iteration views, and `break`/`continue`.
//!
//! Collections are generic applications of [`GenericBase::Coll`]: they are interned, limited and emitted exactly as
//! user generic instances are, so every existing type rule (depth, count, handle confinement, function-freedom,
//! recursion) applies to them unchanged. Their capabilities (see `ensure_caps`): Equatable and Printable as far as
//! their type arguments are, never Hashable or Comparable; a weak reference is Equatable and Printable.
//!
//! Every resolution is recorded in the model ([`CollOp`], [`ForLoop`]) for lowering, which never re-infers it.

use pura_ast::{Expr, ForStmt, Ident, MapEntry, NodeId};
use pura_span::Span;

use pura_natives::{Coll, Native, Shape};

use crate::{codes, Analyzer, CollKind, EscapeKind, GenericBase, SymbolKind, Ty};

/// A resolved collection operation (recorded by node for lowering).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollOp {
    /// A member or associated function implemented by this native of the catalog; a member's receiver is the
    /// first argument.
    Native(Native),
    /// `c.len()`.
    Len,
    /// `w.upgrade()`.
    Upgrade,
    /// `weak(c)`.
    MakeWeak,
    /// `List::new()`, `Map::new()`, `Set::new()`: an empty collection.
    New,
    /// `Set::of(e1, …, en)`: storage for `n` elements admitted first, then each element inserted in order.
    Of,
}

/// How a `for` loop iterates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IterKind {
    /// The elements of a list (index order) or a set (insertion order).
    Elements,
    /// `xs.enumerate()`: `(index, element)`.
    Enumerate,
    /// `m.keys()`.
    Keys,
    /// `m.values()`.
    Values,
    /// `m.entries()`: `(key, value)`.
    Entries,
}

impl IterKind {
    /// The number of bindings the iteration produces.
    #[must_use]
    pub const fn bindings(self) -> usize {
        match self {
            IterKind::Enumerate | IterKind::Entries => 2,
            _ => 1,
        }
    }
}

/// The iteration of one `for` statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForLoop {
    pub kind: IterKind,
    /// The iterable is a view call (`xs.enumerate()`, `m.keys()`, …): the collection is the view's receiver.
    pub view: bool,
}

/// The views: valid only as the whole iterable of a `for` header.
const VIEWS: [&str; 4] = ["enumerate", "keys", "values", "entries"];

/// The catalog's collection kind of `k` (a weak reference has no natives).
fn native_coll(k: CollKind) -> Option<Coll> {
    match k {
        CollKind::List => Some(Coll::List),
        CollKind::Map => Some(Coll::Map),
        CollKind::Set => Some(Coll::Set),
        CollKind::Weak => None,
    }
}

fn view_kind(k: CollKind, name: &str) -> Option<IterKind> {
    match (k, name) {
        (CollKind::List, "enumerate") => Some(IterKind::Enumerate),
        (CollKind::Map, "keys") => Some(IterKind::Keys),
        (CollKind::Map, "values") => Some(IterKind::Values),
        (CollKind::Map, "entries") => Some(IterKind::Entries),
        _ => None,
    }
}

/// A member's resolved signature.
struct Member {
    params: Vec<Ty>,
    ret: Ty,
    op: CollOp,
    /// The member stores its arguments in the collection (escape metadata).
    stores: bool,
}

/// The value of a constant map key, for duplicate detection (`E0056`).
#[derive(PartialEq)]
enum ConstKey {
    Int(i64),
    Str(String),
    Bool(bool),
}

fn const_key(e: &Expr) -> Option<ConstKey> {
    match e {
        Expr::Int { value, .. } => Some(ConstKey::Int(*value)),
        Expr::Str { value, .. } => Some(ConstKey::Str(value.to_string())),
        Expr::Bool { value, .. } => Some(ConstKey::Bool(*value)),
        Expr::Unary {
            op: pura_ast::UnOp::Neg,
            expr,
            ..
        } => match **expr {
            Expr::Int { value, .. } => value.checked_neg().map(ConstKey::Int),
            _ => None,
        },
        _ => None,
    }
}

impl Analyzer {
    /// The prelude collection constructor named `name`, unless a type of the program (or a type parameter in scope)
    /// has that name: a declaration shadows the prelude constructor.
    pub(crate) fn coll_ctor_named(&self, name: &str) -> Option<CollKind> {
        let k = CollKind::from_name(name)?;
        let user = self.current_generic_names.iter().any(|n| n == name)
            || self.record_index.contains_key(name)
            || self.enum_index.contains_key(name)
            || self.generic_record_index.contains_key(name)
            || self.generic_enum_index.contains_key(name);
        (!user).then_some(k)
    }

    /// Whether `weak` names the prelude function (no binding, function or native of that name).
    pub(crate) fn weak_is_prelude(&self, name: &str) -> bool {
        name == "weak"
            && self.lookup(name).is_none()
            && !self.functions.contains_key(name)
            && !self.generic_func_index.contains_key(name)
            && self.native_def(name).is_none()
    }

    /// Whether `e` is a collection literal or a collection associated-function path: it takes an expected type.
    pub(crate) fn is_coll_expr(&self, e: &Expr) -> bool {
        match e {
            Expr::ListLit { .. } | Expr::MapLit { .. } => true,
            Expr::EnumCtor { enum_name, .. } => self.coll_ctor_named(&enum_name.name).is_some(),
            _ => false,
        }
    }

    /// Whether `e` cannot fix its own type and needs an expected type (constructor completion, a generic function
    /// value, an empty literal, a literal all of whose entries need one, an associated function without type
    /// arguments that has nothing else to infer them from). Recursion is bounded by the syntax depth.
    pub(crate) fn needs_expected(&self, e: &Expr) -> bool {
        if self.denotes_generic_fn_value(e) || self.ctor_needs_expected(e) {
            return true;
        }
        match e {
            Expr::ListLit { elems, .. } => elems.iter().all(|x| self.needs_expected(x)),
            Expr::MapLit { entries, .. } => {
                entries.iter().all(|x| self.needs_expected(&x.key))
                    || entries.iter().all(|x| self.needs_expected(&x.value))
            }
            Expr::EnumCtor {
                enum_name,
                type_args,
                variant,
                args,
                ..
            } if type_args.is_empty() && self.coll_ctor_named(&enum_name.name).is_some() => {
                match variant.name.as_str() {
                    "of" => args.iter().all(|x| self.needs_expected(x)),
                    "from" => args.iter().all(|x| self.needs_expected(x)),
                    _ => true,
                }
            }
            _ => false,
        }
    }

    /// The prelude `Option<t>` (a member result). When a declaration shadows the prelude enum the member cannot be
    /// used: reported at `span`.
    fn option_of(&mut self, what: &str, t: Ty, span: Span) -> Ty {
        if t == Ty::Error {
            return Ty::Error;
        }
        let Some(g) = self.prelude_geid("Option") else {
            self.error(
                codes::NOT_CALLABLE,
                format!("`{what}` returns the prelude `Option`, which a declaration in this module shadows"),
                span,
            );
            return Ty::Error;
        };
        self.intern_instance(GenericBase::Enum(g), vec![t], span)
    }

    /// The prelude `Result<t, e>` (a member result). When a declaration shadows the prelude enum the member cannot be
    /// used: reported at `span`.
    fn result_of(&mut self, what: &str, t: Ty, e: Ty, span: Span) -> Ty {
        if t == Ty::Error || e == Ty::Error {
            return Ty::Error;
        }
        let Some(g) = self.prelude_geid("Result") else {
            self.error(
                codes::NOT_CALLABLE,
                format!("`{what}` returns the prelude `Result`, which a declaration in this module shadows"),
                span,
            );
            return Ty::Error;
        };
        self.intern_instance(GenericBase::Enum(g), vec![t, e], span)
    }

    /// The collection type of a native shape `c<args>` (see [`Analyzer::coll_ty`]).
    pub(crate) fn native_coll_ty(&mut self, c: Coll, args: Vec<Ty>, span: Span) -> Ty {
        let k = match c {
            Coll::List => CollKind::List,
            Coll::Map => CollKind::Map,
            Coll::Set => CollKind::Set,
        };
        self.coll_ty(k, args, span)
    }

    /// The collection type `k<args>`: the arguments are checked first, then the application is interned.
    pub(crate) fn coll_ty(&mut self, k: CollKind, args: Vec<Ty>, span: Span) -> Ty {
        if args.contains(&Ty::Error) {
            return Ty::Error;
        }
        if self.in_member_resolution {
            self.deferred_bound_checks
                .push((GenericBase::Coll(k), args.clone(), span));
        } else if !self.check_coll_args(k, &args, span) {
            return Ty::Error;
        }
        self.intern_instance(GenericBase::Coll(k), args, span)
    }

    /// Types `[e1, …, en]` / `[]`: the expected `List<T>` first, else the first element that fixes its own
    /// type; every element then has exactly that type (no coercion, `E0055`).
    pub(crate) fn infer_list_lit(&mut self, elems: &[Expr], span: Span) -> Ty {
        let expected = self.expected_coll.take();
        if expected == Some(Ty::Error) {
            // The expected type was already reported: type the entries, report nothing more.
            for e in elems {
                self.infer_expr(e);
            }
            return Ty::Error;
        }
        let from_expected = expected
            .and_then(|t| self.coll_parts(t))
            .and_then(|(k, a)| (k == CollKind::List).then(|| a[0]));
        let elem = self.infer_entries(elems, from_expected, "list element", span);
        for e in elems {
            self.note_escape(e, EscapeKind::StoredInComposite);
        }
        match elem {
            Some(t) => self.coll_ty(CollKind::List, vec![t], span),
            None => Ty::Error,
        }
    }

    /// Types a sequence of literal entries against one entry type: the given one, else the type of the first entry
    /// that fixes its own type (inferred first), else `E0031`. Returns the entry type (`None` after an error that
    /// leaves it unknown).
    fn infer_entries(
        &mut self,
        entries: &[Expr],
        given: Option<Ty>,
        what: &str,
        span: Span,
    ) -> Option<Ty> {
        let (ty, first) = match given {
            Some(t) => (t, None),
            None => match entries.iter().position(|e| !self.needs_expected(e)) {
                Some(i) => (self.infer_expr(&entries[i]), Some(i)),
                None => {
                    for e in entries {
                        self.infer_expr(e);
                    }
                    self.error(
                        codes::GENERICS_SEMA_PENDING,
                        format!(
                            "the {what} type of this literal cannot be inferred: no expected type and no entry that \
                             fixes its own type; annotate the binding (e.g. `let xs: List<Int> = []`)"
                        ),
                        span,
                    );
                    return None;
                }
            },
        };
        for (i, e) in entries.iter().enumerate() {
            if Some(i) == first {
                continue;
            }
            let t = self.infer_expr_expecting(e, ty);
            if t != Ty::Error && ty != Ty::Error && t != ty {
                let (want, got) = (self.ty_display(ty), self.ty_display(t));
                self.error(
                    codes::COLL_LIT_TYPE,
                    format!("{what} of type `{got}` where the literal's {what}s have type `{want}` (no coercion)"),
                    e.span(),
                );
            }
        }
        (ty != Ty::Error).then_some(ty)
    }

    /// Types `[k1: v1, …]` / `[:]`: keys and values as list elements, independently; constant duplicate keys are
    /// `E0056`; a non-Hashable key type is `E0031` (at the type's admission).
    pub(crate) fn infer_map_lit(&mut self, entries: &[MapEntry], span: Span) -> Ty {
        let expected = self.expected_coll.take();
        if expected == Some(Ty::Error) {
            for en in entries {
                self.infer_expr(&en.key);
                self.infer_expr(&en.value);
            }
            return Ty::Error;
        }
        let from_expected = expected
            .and_then(|t| self.coll_parts(t))
            .and_then(|(k, a)| (k == CollKind::Map).then(|| (a[0], a[1])));
        // Keys and values are evaluated pairwise at run time; types are inferred keys first, then values (diagnostics
        // only).
        let kt = self.infer_map_side(entries, from_expected.map(|p| p.0), true, span);
        let vt = self.infer_map_side(entries, from_expected.map(|p| p.1), false, span);
        // Constant duplicate keys (quadratic in the number of constant keys of one literal, bounded by its length,
        // which the syntax bounds; comparisons are of already-parsed constants).
        let mut seen: Vec<(ConstKey, Span)> = Vec::new();
        for en in entries {
            if let Some(c) = const_key(&en.key) {
                if let Some((_, first)) = seen.iter().find(|(x, _)| *x == c) {
                    let first = *first;
                    self.error(
                        codes::COLL_DUP_KEY,
                        format!(
                            "duplicate constant key in this map literal (first at offset {})",
                            first.lo
                        ),
                        en.key.span(),
                    );
                } else {
                    seen.push((c, en.key.span()));
                }
            }
        }
        for en in entries {
            self.note_escape(&en.key, EscapeKind::StoredInComposite);
            self.note_escape(&en.value, EscapeKind::StoredInComposite);
        }
        match (kt, vt) {
            (Some(k), Some(v)) => self.coll_ty(CollKind::Map, vec![k, v], span),
            _ => Ty::Error,
        }
    }

    fn infer_map_side(
        &mut self,
        entries: &[MapEntry],
        given: Option<Ty>,
        keys: bool,
        span: Span,
    ) -> Option<Ty> {
        let what = if keys { "key" } else { "value" };
        let (ty, first) = match given {
            Some(t) => (t, None),
            None => {
                let pos = entries
                    .iter()
                    .position(|en| !self.needs_expected(if keys { &en.key } else { &en.value }));
                match pos {
                    Some(i) => {
                        let e = if keys {
                            &entries[i].key
                        } else {
                            &entries[i].value
                        };
                        (self.infer_expr(e), Some(i))
                    }
                    None => {
                        for en in entries {
                            self.infer_expr(if keys { &en.key } else { &en.value });
                        }
                        self.error(
                            codes::GENERICS_SEMA_PENDING,
                            format!(
                                "the {what} type of this map literal cannot be inferred: no expected type and no {what} \
                                 that fixes its own type; annotate the binding (e.g. `let m: Map<String, Int> = [:]`)"
                            ),
                            span,
                        );
                        return None;
                    }
                }
            }
        };
        for (i, en) in entries.iter().enumerate() {
            if Some(i) == first {
                continue;
            }
            let e = if keys { &en.key } else { &en.value };
            let t = self.infer_expr_expecting(e, ty);
            if t != Ty::Error && ty != Ty::Error && t != ty {
                let (want, got) = (self.ty_display(ty), self.ty_display(t));
                self.error(
                    codes::COLL_LIT_TYPE,
                    format!("map {what} of type `{got}` where the literal's {what}s have type `{want}` (no coercion)"),
                    e.span(),
                );
            }
        }
        (ty != Ty::Error).then_some(ty)
    }

    /// Types an index step `base[index]`: `List<T>` by `Int` yields `T`; `Map<K, V>` by `K` yields `V`;
    /// anything else is `E0063`. Returns the element type and records nothing else (lowering reads the types).
    pub(crate) fn infer_index(&mut self, base: &Expr, index: &Expr, span: Span) -> Ty {
        let bt = self.infer_expr(base);
        self.index_on(bt, index, span)
    }

    fn index_on(&mut self, bt: Ty, index: &Expr, span: Span) -> Ty {
        let parts = self.coll_parts(bt);
        let (key, elem) = match parts {
            Some((CollKind::List, a)) => (Ty::Int, a[0]),
            Some((CollKind::Map, a)) => (a[0], a[1]),
            _ => {
                self.infer_expr(index);
                if bt != Ty::Error {
                    let shown = self.ty_display(bt);
                    self.error(
                        codes::INDEX_STEP,
                        format!("a value of type `{shown}` cannot be indexed (only `List` and `Map` can)"),
                        span,
                    );
                }
                return Ty::Error;
            }
        };
        let it = self.infer_expr_expecting(index, key);
        if it != Ty::Error && key != Ty::Error && it != key {
            let (want, got) = (self.ty_display(key), self.ty_display(it));
            self.error(
                codes::INDEX_STEP,
                format!("index of type `{got}`; this collection is indexed by `{want}`"),
                index.span(),
            );
            return Ty::Error;
        }
        elem
    }

    /// Checks `base[index] = value` (order: receiver, index, value). The value is checked against the element
    /// type (an expected-type position).
    pub(crate) fn check_set_index(&mut self, target: &Expr, value: &Expr) {
        let Expr::Index {
            base, index, span, ..
        } = target
        else {
            return;
        };
        let bt = self.infer_expr(base);
        let elem = self.index_on(bt, index, *span);
        self.model.expr_types.insert(target.id(), elem);
        let vt = if elem == Ty::Error {
            self.infer_expr(value)
        } else {
            self.infer_expr_expecting(value, elem)
        };
        if vt != Ty::Error && elem != Ty::Error && vt != elem {
            let (want, got) = (self.ty_display(elem), self.ty_display(vt));
            self.error(
                codes::ASSIGN_TYPE,
                format!("cannot store a value of type `{got}` into an element of type `{want}`"),
                value.span(),
            );
        }
        self.note_escape(value, EscapeKind::StoredInComposite);
    }

    /// The members of collection kind `k` with type arguments `a`.
    fn member(
        &mut self,
        k: CollKind,
        a: &[Ty],
        recv: Ty,
        name: &str,
        span: Span,
    ) -> Option<Member> {
        // The instruction-backed members; every other member is a native of the catalog.
        match (k, name) {
            (CollKind::Weak, "upgrade") => {
                let ret = self.option_of("upgrade", a[0], span);
                return Some(Member {
                    params: vec![],
                    ret,
                    op: CollOp::Upgrade,
                    stores: false,
                });
            }
            (CollKind::Weak, _) => return None,
            (_, "len") => {
                return Some(Member {
                    params: vec![],
                    ret: Ty::Int,
                    op: CollOp::Len,
                    stores: false,
                });
            }
            _ => {}
        }
        let (native, stores) = self.catalog.method(native_coll(k)?, name)?;
        // A method's signature is generic, its first parameter is the receiver (the collection applied to the
        // signature's type parameters in order, so they are the receiver's type arguments `a`), and no type
        // parameter lies beyond them: the catalog is built only if that holds.
        let sig = native.signature();
        let (tparams, params, ret) = (sig.tparams, sig.params, &sig.ret);
        let (receiver, rest) = params.split_first()?;
        if tparams.len() != a.len() {
            return None;
        }
        let mut tys = Vec::with_capacity(rest.len());
        for p in rest {
            tys.push(self.pattern_ty(p, receiver, a, recv, name, span)?);
        }
        let ret = self.pattern_ty(ret, receiver, a, recv, name, span)?;
        Some(Member {
            params: tys,
            ret,
            op: CollOp::Native(native),
            stores,
        })
    }

    /// The semantic type of pattern `p` of the signature of member `what`, whose receiver pattern is `receiver`, whose
    /// type parameters are bound to `a` and whose receiver has type `recv`. `None` for a type parameter that is not
    /// bound (never for a catalog method).
    fn pattern_ty(
        &mut self,
        p: &Shape,
        receiver: &Shape,
        a: &[Ty],
        recv: Ty,
        what: &str,
        span: Span,
    ) -> Option<Ty> {
        if p == receiver {
            return Some(recv);
        }
        Some(match p {
            Shape::Leaf(l) => self.native_leaf_ty(*l),
            Shape::Param(i) => *a.get(usize::from(*i))?,
            Shape::Coll(c, args) => {
                let mut tys = Vec::with_capacity(args.len());
                for x in *args {
                    tys.push(self.pattern_ty(x, receiver, a, recv, what, span)?);
                }
                self.native_coll_ty(*c, tys, span)
            }
            Shape::Option(x) => {
                let t = self.pattern_ty(x, receiver, a, recv, what, span)?;
                self.option_of(what, t, span)
            }
            Shape::Result(x, e) => {
                let t = self.pattern_ty(x, receiver, a, recv, what, span)?;
                let e = self.pattern_ty(e, receiver, a, recv, what, span)?;
                self.result_of(what, t, e, span)
            }
        })
    }

    /// Whether `name` is a member of collection kind `k` (instruction-backed or a native method; views excluded).
    fn is_member_name(&self, k: CollKind, name: &str) -> bool {
        match native_coll(k) {
            None => name == "upgrade",
            Some(c) => name == "len" || self.catalog.method(c, name).is_some(),
        }
    }

    /// Types a member call `recv.name(args)` on a collection or weak value of type `recv`: the member is
    /// resolved statically on the receiver's type; views are rejected here (`E0060`, only a `for` header takes them);
    /// an unknown member is `E0061`. Records the operation at `apply_id`.
    pub(crate) fn infer_coll_method(
        &mut self,
        apply_id: NodeId,
        recv: Ty,
        field: &Ident,
        args: &[Expr],
        span: Span,
    ) -> Ty {
        let Some((k, a)) = self.coll_parts(recv) else {
            return Ty::Error;
        };
        let a = a.to_vec();
        if view_kind(k, &field.name).is_some() {
            for x in args {
                self.infer_expr(x);
            }
            self.error(
                codes::VIEW_POSITION,
                format!(
                    "`{}()` is an iteration view: it is valid only as the whole iterable of a `for` header \
                     (`for … in c.{}()`)",
                    field.name, field.name
                ),
                field.span,
            );
            return Ty::Error;
        }
        let Some(mem) = self.member(k, &a, recv, &field.name, field.span) else {
            for x in args {
                self.infer_expr(x);
            }
            let shown = self.ty_display(recv);
            self.error(
                codes::NO_MEMBER,
                format!("no method `{}` on `{shown}`", field.name),
                field.span,
            );
            return Ty::Error;
        };
        self.check_member_args(&field.name, &mem.params, args, span);
        if mem.stores {
            for x in args {
                self.note_escape(x, EscapeKind::StoredInComposite);
            }
        }
        self.model.coll_ops.insert(apply_id, mem.op);
        mem.ret
    }

    /// Checks a member's or associated function's arguments: arity (`E0008`), then each against its parameter type
    /// (an expected-type position; `E0009`).
    fn check_member_args(&mut self, name: &str, params: &[Ty], args: &[Expr], span: Span) {
        if args.len() != params.len() {
            for x in args {
                self.infer_expr(x);
            }
            self.error(
                codes::ARITY,
                format!(
                    "`{name}` takes {} argument(s), found {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
            return;
        }
        for (x, &p) in args.iter().zip(params) {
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
    }

    /// `E0062`/`E0061` for a field access on a collection or weak value: a member named without a call, or a name
    /// that is not a member.
    pub(crate) fn coll_field_misuse(&mut self, base_ty: Ty, field: &Ident) -> Ty {
        let Some((k, _)) = self.coll_parts(base_ty) else {
            return Ty::Error;
        };
        let shown = self.ty_display(base_ty);
        if self.is_member_name(k, &field.name) || VIEWS.contains(&field.name.as_str()) {
            self.error(
                codes::MEMBER_WITHOUT_CALL,
                format!(
                    "`{}` is a method of `{shown}` and must be called: `….{}(…)`",
                    field.name, field.name
                ),
                field.span,
            );
        } else {
            self.error(
                codes::NO_MEMBER,
                format!("no field or method `{}` on `{shown}`", field.name),
                field.span,
            );
        }
        Ty::Error
    }

    /// Types a collection associated-function path `K[::<A…>]::name(args)`: `new` (all three),
    /// `Set::of` and `Set::from`. Type arguments come from the turbofish or the expected type (which must agree), or,
    /// for `of`/`from`, from the arguments; none ⇒ `E0031`. A path without a call is `E0062`; another name `E0061`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn infer_coll_assoc(
        &mut self,
        id: NodeId,
        k: CollKind,
        type_args: &[pura_ast::TypeRef],
        variant: &Ident,
        args: &[Expr],
        span: Span,
    ) -> Ty {
        let expected = self.expected_coll.take();
        if expected == Some(Ty::Error) {
            // The expected type was already reported: type the arguments, report nothing more.
            for x in args {
                self.infer_expr(x);
            }
            return Ty::Error;
        }
        let called = span.hi > variant.span.hi;
        if self.const_depth > 0 {
            self.error(
                codes::NON_CONST,
                format!(
                    "`{}::{}` is not a constant expression",
                    k.name(),
                    variant.name
                ),
                span,
            );
            return Ty::Error;
        }
        // An associated function that is a native is resolved by the catalog. The typing below is written for
        // `Set::from` (its type argument flows from the argument to the result), so no other one is accepted.
        let native = native_coll(k).and_then(|c| self.catalog.associated(c, &variant.name));
        let op = match (k, variant.name.as_str(), native) {
            (CollKind::List | CollKind::Map | CollKind::Set, "new", _) => CollOp::New,
            (CollKind::Set, "of", _) => CollOp::Of,
            (_, _, Some(Native::SetFrom)) => CollOp::Native(Native::SetFrom),
            _ => {
                for x in args {
                    self.infer_expr(x);
                }
                self.error(
                    codes::NO_MEMBER,
                    format!(
                        "no associated function `{}` on `{}`",
                        variant.name,
                        k.name()
                    ),
                    variant.span,
                );
                return Ty::Error;
            }
        };
        if !called {
            self.error(
                codes::MEMBER_WITHOUT_CALL,
                format!(
                    "`{}::{}` is an associated function and must be called: `{}::{}(…)`",
                    k.name(),
                    variant.name,
                    k.name(),
                    variant.name
                ),
                variant.span,
            );
            return Ty::Error;
        }
        // Type arguments: turbofish, expected type, both (must agree).
        let explicit: Option<Vec<Ty>> = if type_args.is_empty() {
            None
        } else {
            let ts: Vec<Ty> = type_args.iter().map(|t| self.resolve_type(t)).collect();
            if ts.len() != k.arity() {
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "`{}` takes {} type argument(s), found {}",
                        k.name(),
                        k.arity(),
                        ts.len()
                    ),
                    span,
                );
                for x in args {
                    self.infer_expr(x);
                }
                return Ty::Error;
            }
            if ts.contains(&Ty::Error) {
                for x in args {
                    self.infer_expr(x);
                }
                return Ty::Error;
            }
            Some(ts)
        };
        let from_expected: Option<Vec<Ty>> = expected
            .and_then(|t| self.coll_parts(t))
            .and_then(|(ek, a)| (ek == k).then(|| a.to_vec()));
        let mut targs = match (explicit, from_expected) {
            (Some(x), Some(e)) if x != e => {
                let shown = self.ty_display_list_plain(&e);
                self.error(
                    codes::GENERICS_SEMA_PENDING,
                    format!(
                        "the type arguments of `{}::{}` differ from the expected `{}<{shown}>`",
                        k.name(),
                        variant.name,
                        k.name()
                    ),
                    span,
                );
                for x in args {
                    self.infer_expr(x);
                }
                return Ty::Error;
            }
            (Some(x), _) => Some(x),
            (None, e) => e,
        };
        match op {
            CollOp::New => {
                if !args.is_empty() {
                    for x in args {
                        self.infer_expr(x);
                    }
                    self.error(
                        codes::ARITY,
                        format!(
                            "`{}::new` takes no arguments, found {}",
                            k.name(),
                            args.len()
                        ),
                        span,
                    );
                    return Ty::Error;
                }
            }
            CollOp::Of => {
                let given = targs.as_ref().map(|t| t[0]);
                match self.infer_entries(args, given, "set element", span) {
                    Some(t) => targs = Some(vec![t]),
                    None => return Ty::Error,
                }
                for x in args {
                    self.note_escape(x, EscapeKind::StoredInComposite);
                }
            }
            _ => {
                // `Set::from(xs: List<T>)`: the argument expects `List<T>` when `T` is known.
                if args.len() != 1 {
                    for x in args {
                        self.infer_expr(x);
                    }
                    self.error(
                        codes::ARITY,
                        format!("`Set::from` takes 1 argument, found {}", args.len()),
                        span,
                    );
                    return Ty::Error;
                }
                let at = match &targs {
                    Some(t) => {
                        let lt = self.coll_ty(CollKind::List, vec![t[0]], span);
                        self.infer_expr_expecting(&args[0], lt)
                    }
                    None => self.infer_expr(&args[0]),
                };
                match self.coll_parts(at) {
                    Some((CollKind::List, a)) => {
                        let e = a[0];
                        match &targs {
                            Some(t) if t[0] != e => {
                                let (want, got) = (self.ty_display(t[0]), self.ty_display(e));
                                self.error(
                                    codes::ARG_TYPE,
                                    format!("`Set::from` of a `List<{got}>` where `Set<{want}>` is expected"),
                                    args[0].span(),
                                );
                                return Ty::Error;
                            }
                            _ => targs = Some(vec![e]),
                        }
                    }
                    _ if at == Ty::Error => return Ty::Error,
                    _ => {
                        let got = self.ty_display(at);
                        self.error(
                            codes::ARG_TYPE,
                            format!("`Set::from` takes a `List`, found `{got}`"),
                            args[0].span(),
                        );
                        return Ty::Error;
                    }
                }
            }
        }
        let Some(targs) = targs else {
            self.error(
                codes::GENERICS_SEMA_PENDING,
                format!(
                    "the type arguments of `{}::{}` cannot be inferred: no expected type; annotate the binding or write \
                     `{}::<…>::{}`",
                    k.name(),
                    variant.name,
                    k.name(),
                    variant.name
                ),
                span,
            );
            return Ty::Error;
        };
        let t = self.coll_ty(k, targs, span);
        if t != Ty::Error {
            self.model.coll_ops.insert(id, op);
        }
        t
    }

    /// `T1, T2` (for messages).
    fn ty_display_list_plain(&self, ts: &[Ty]) -> String {
        ts.iter()
            .map(|&t| self.ty_display(t))
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// Types `weak(c)`: `c` is a `List`, `Map` or `Set` value; the result is `Weak<C>`.
    pub(crate) fn infer_weak_call(&mut self, id: NodeId, callee: &Ident, args: &[Expr]) -> Ty {
        if args.len() != 1 {
            for x in args {
                self.infer_expr(x);
            }
            self.error(
                codes::ARITY,
                format!("`weak` takes 1 argument, found {}", args.len()),
                callee.span,
            );
            return Ty::Error;
        }
        let t = self.infer_expr(&args[0]);
        if t == Ty::Error {
            return Ty::Error;
        }
        if !matches!(
            self.coll_parts(t),
            Some((CollKind::List | CollKind::Map | CollKind::Set, _))
        ) {
            let shown = self.ty_display(t);
            self.error(
                codes::ARG_TYPE,
                format!("`weak` takes a `List`, `Map` or `Set` value, found `{shown}`"),
                args[0].span(),
            );
            return Ty::Error;
        }
        let w = self.coll_ty(CollKind::Weak, vec![t], callee.span);
        if w != Ty::Error {
            self.model.coll_ops.insert(id, CollOp::MakeWeak);
        }
        w
    }

    /// Checks a `for` statement: the iterable is a list or a set, or a view call as the whole
    /// iterable; a map directly, another type or a wrong number of bindings is `E0059`. The bindings are immutable and
    /// scoped to the body; the body is a loop body for `break`/`continue`.
    pub(crate) fn check_for(&mut self, f: &ForStmt) {
        let (kind, view, elem) = self.for_iterable(f);
        let wanted = f.second.is_some() as usize + 1;
        let tys: Option<Vec<Ty>> = match (kind, elem) {
            (Some(k), Some(e)) => {
                if k.bindings() != wanted {
                    let shown = match k {
                        IterKind::Enumerate => "`enumerate()` binds two names: `for i, x in …`",
                        IterKind::Entries => "`entries()` binds two names: `for k, v in …`",
                        IterKind::Keys => "`keys()` binds one name",
                        IterKind::Values => "`values()` binds one name",
                        IterKind::Elements => "a list or set iteration binds one name",
                    };
                    self.error(codes::NOT_ITERABLE, shown, f.span);
                    None
                } else {
                    Some(e)
                }
            }
            _ => None,
        };
        if let (Some(kind), Some(_)) = (kind, &tys) {
            self.model
                .for_loops
                .insert(f.id, crate::ForLoop { kind, view });
        }
        self.push_scope();
        let tys = tys.unwrap_or_else(|| vec![Ty::Error, Ty::Error]);
        self.declare(&f.first, tys[0], SymbolKind::Let);
        if let Some(b) = &f.second {
            self.declare(b, tys.get(1).copied().unwrap_or(Ty::Error), SymbolKind::Let);
        }
        self.loop_depth += 1;
        self.check_block(&f.body);
        self.loop_depth -= 1;
        self.pop_scope();
    }

    /// The iteration of a `for` header: its kind, whether it is a view call, and the binding types.
    fn for_iterable(&mut self, f: &ForStmt) -> (Option<IterKind>, bool, Option<Vec<Ty>>) {
        // A view call with explicit type arguments is not a view: it is typed (and rejected) as an ordinary call.
        if let Expr::Apply {
            callee,
            type_args,
            args,
            span,
            ..
        } = &f.iterable
        {
            if let Expr::Field { base, field, .. } = &**callee {
                if type_args.is_empty() && VIEWS.contains(&field.name.as_str()) {
                    let bt = self.infer_expr(base);
                    if bt == Ty::Error {
                        for x in args.iter() {
                            self.infer_expr(x);
                        }
                        return (None, true, None);
                    }
                    if let Some((k, a)) = self.coll_parts(bt) {
                        let a = a.to_vec();
                        if let Some(v) = view_kind(k, &field.name) {
                            if !args.is_empty() {
                                for x in args.iter() {
                                    self.infer_expr(x);
                                }
                                self.error(
                                    codes::ARITY,
                                    format!("`{}()` takes no arguments", field.name),
                                    *span,
                                );
                                return (None, true, None);
                            }
                            let tys = match v {
                                IterKind::Enumerate => vec![Ty::Int, a[0]],
                                IterKind::Keys => vec![a[0]],
                                IterKind::Values => vec![a[1]],
                                IterKind::Entries => vec![a[0], a[1]],
                                IterKind::Elements => vec![a[0]],
                            };
                            return (Some(v), true, Some(tys));
                        }
                        let shown = self.ty_display(bt);
                        self.error(
                            codes::NO_MEMBER,
                            format!("no method `{}` on `{shown}`", field.name),
                            field.span,
                        );
                        return (None, true, None);
                    }
                    // Not a collection: not iterable whatever `field` names.
                    for x in args.iter() {
                        self.infer_expr(x);
                    }
                    let shown = self.ty_display(bt);
                    self.error(
                        codes::NOT_ITERABLE,
                        format!("a value of type `{shown}` is not iterable"),
                        f.iterable.span(),
                    );
                    return (None, true, None);
                }
            }
        }
        let t = self.infer_expr(&f.iterable);
        if t == Ty::Error {
            return (None, false, None);
        }
        match self.coll_parts(t) {
            Some((CollKind::List | CollKind::Set, a)) => {
                let e = a[0];
                (Some(IterKind::Elements), false, Some(vec![e]))
            }
            Some((CollKind::Map, _)) => {
                self.error(
                    codes::NOT_ITERABLE,
                    "a `Map` is not iterated directly: iterate `m.keys()`, `m.values()` or `m.entries()`",
                    f.iterable.span(),
                );
                (None, false, None)
            }
            _ => {
                let shown = self.ty_display(t);
                self.error(
                    codes::NOT_ITERABLE,
                    format!("a value of type `{shown}` is not iterable (only `List` and `Set` values and the views of a `for` header are)"),
                    f.iterable.span(),
                );
                (None, false, None)
            }
        }
    }

    /// Checks `break`/`continue`: valid only inside a `while`/`for` body of the same function or closure
    /// (`E0057`); one that would leave a `defer` body to reach its loop is `E0058`.
    pub(crate) fn check_break_continue(&mut self, is_break: bool, span: Span) {
        if self.loop_depth > 0 {
            return;
        }
        let word = if is_break { "break" } else { "continue" };
        // Leaving `defer` bodies outward: a loop reachable only through them is E0058.
        let mut through_defer = false;
        for fr in self.closure_frames.iter().rev() {
            if !fr.is_defer {
                break;
            }
            if fr.outer_loops > 0 {
                through_defer = true;
                break;
            }
        }
        if through_defer {
            self.error(
                codes::LOOP_CONTROL_DEFER,
                format!("`{word}` cannot leave a `defer` body"),
                span,
            );
        } else {
            self.error(
                codes::LOOP_CONTROL_OUTSIDE,
                format!("`{word}` outside a `while` or `for` loop of the same function"),
                span,
            );
        }
    }
}
