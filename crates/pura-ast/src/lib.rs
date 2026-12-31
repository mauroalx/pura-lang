//! AST for the Milestone 0 subset of Pura-Lang.
//!
//! Scope (MILESTONE_0): `main()`, `let/var/const`, functions, `if/while`, arithmetic/
//! logical/comparison expressions, calls, literals. **Out of M0:** objects, modules,
//! generics, UI, etc. (rejected by the parser with a diagnostic).
//!
//! Every node carries a `Span` (T-N). `to_sexpr` produces a deterministic textual form used
//! by the conformance golden tests (it is not the language's syntax).

use pura_span::Span;

/// Identity of an AST node, assigned deterministically by the parser (M0.3). A `NodeId` is
/// **unique within a single compilation of a single source** and stays consistent across the
/// phases that consume that AST. It is **not** stable across different compilations, source
/// edits, or language versions, and must not be persisted. Identity (`NodeId`) and location
/// (`Span`) are distinct axes: a span is never used as node identity.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct NodeId(pub u32);

/// A name. A qualified name `m.x` (A4), where `m` is a module alias bound by an import of the same unit, is one `Ident`
/// whose `name` is `m.x` and whose span covers both parts: the parser joins it only after an alias, so `.` never
/// appears in any other name.
#[derive(Clone, Debug)]
pub struct Ident {
    pub id: NodeId,
    pub name: Name,
    pub span: Span,
}

/// The text of an identifier, shared by every occurrence of the same name in a file (the parser interns it), so an
/// occurrence costs a pointer, not a copy of the text. It reads as a `str`.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Name(std::rc::Rc<str>);

impl Name {
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl std::ops::Deref for Name {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl std::borrow::Borrow<str> for Name {
    fn borrow(&self) -> &str {
        &self.0
    }
}

impl AsRef<str> for Name {
    fn as_ref(&self) -> &str {
        &self.0
    }
}

impl From<&str> for Name {
    fn from(s: &str) -> Self {
        Name(std::rc::Rc::from(s))
    }
}

impl From<String> for Name {
    fn from(s: String) -> Self {
        Name(std::rc::Rc::from(s))
    }
}

impl From<Name> for std::rc::Rc<str> {
    /// The shared text itself: no copy.
    fn from(n: Name) -> std::rc::Rc<str> {
        n.0
    }
}

impl From<Name> for String {
    fn from(n: Name) -> String {
        n.0.to_string()
    }
}

impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        &*self.0 == other
    }
}

impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        &*self.0 == *other
    }
}

impl PartialEq<String> for Name {
    fn eq(&self, other: &String) -> bool {
        &*self.0 == other.as_str()
    }
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::fmt::Debug for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&*self.0, f)
    }
}

/// Reference to a named type. Semantic validation is a later phase; the parser only records the name
/// (and, for A1.3 generics, any angle-bracket type arguments). `args` is empty for a non-generic type
/// (`Int`, `Foo`) and holds the ordered arguments of a type application in **type position**
/// (`Pair<Int, Opt<Bool>>`). Nested applications recurse through `args`.
#[derive(Clone, Debug)]
pub struct TypeRef {
    pub name: Name,
    /// Type arguments in type position (A1.3). Empty ⇒ non-generic. A bare type parameter use (`T`) is
    /// a `TypeRef` with `name = "T"` and no args; sema resolves it against the enclosing generic scope.
    pub args: Vec<TypeRef>,
    /// A structural function type `fn(P, …) -> R` (A2). When present, `name` is `"fn"` and `args` is
    /// empty: the parameter and return types live here.
    pub func: Option<Box<FnTypeRef>>,
    pub span: Span,
}

/// The parameter and return types of a function type `fn(P, …) -> R` (A2). The return type is
/// mandatory in a function type (`fn() -> Unit`).
#[derive(Clone, Debug)]
pub struct FnTypeRef {
    pub params: Vec<TypeRef>,
    pub ret: TypeRef,
}

impl TypeRef {
    /// Renders the type for the deterministic S-expr form: `name` when non-generic, `name<a, b>` with
    /// arguments. Backward-compatible: a non-generic `TypeRef` renders exactly as its `name`.
    #[must_use]
    pub fn render(&self) -> String {
        if let Some(f) = &self.func {
            let ps = f
                .params
                .iter()
                .map(TypeRef::render)
                .collect::<Vec<_>>()
                .join(", ");
            return format!("fn({}) -> {}", ps, f.ret.render());
        }
        if self.args.is_empty() {
            self.name.to_string()
        } else {
            let inner = self
                .args
                .iter()
                .map(TypeRef::render)
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}<{}>", self.name, inner)
        }
    }
}

/// A declared generic **type parameter** with its (possibly empty) list of declared bounds (A1.3).
/// The parser records names only; sema validates the bound names against the closed capability set
/// (`Equatable`/`Hashable`/`Comparable`/`Printable`) and checks parameter scope.
#[derive(Clone, Debug)]
pub struct GenericParam {
    pub name: Ident,
    /// Declared bounds (`T: Equatable + Printable`). Empty ⇒ unconstrained.
    pub bounds: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Program {
    /// Import declarations (A4), in source order. They all precede `items` in the source.
    pub imports: Vec<ImportDecl>,
    pub items: Vec<Item>,
}

/// Visibility of a declaration: a top-level declaration or member is module-private unless marked `pub` (A4); a record
/// field is public unless marked with the contextual `priv`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Visibility {
    Private,
    Public,
}

/// How a module path starts (A4).
#[derive(Clone, Debug)]
pub enum PathRoot {
    /// No root: absolute from the importing module's own package root (`geo.shapes`).
    Absolute,
    /// `dots` leading dots (≥ 1): relative to the importing module's logical directory (`.shapes`, `..util.x`).
    Relative { dots: u32 },
    /// `@alias.`: a package the importer refers to by `alias` (`@lib.stats`).
    Alias(Ident),
}

/// A logical module path in an import (A4): a root and at least one segment. Segment validity (lowercase ASCII,
/// length, reserved device names) is checked by the module resolver, not the parser.
#[derive(Clone, Debug)]
pub struct ModulePath {
    pub root: PathRoot,
    pub segments: Vec<Ident>,
    pub span: Span,
}

/// One `name [as alias]` of a selective import or re-export (A4).
#[derive(Clone, Debug)]
pub struct ImportItem {
    pub name: Ident,
    pub alias: Option<Ident>,
    pub span: Span,
}

/// What an import declaration binds (A4).
#[derive(Clone, Debug)]
pub enum ImportKind {
    /// `import path [as alias]`: binds the module itself (its last segment, or `alias`).
    Whole { alias: Option<Ident> },
    /// `from path import a, b as c`: binds the named public items.
    Selective(Vec<ImportItem>),
    /// `from path import *`: binds every public item of the module as a wildcard (weak) name. `star` is the `*` span.
    Wildcard { star: Span },
}

/// An import declaration (A4). `reexport` is true for `pub from … import …` (only the selective form may be re-exported;
/// the parser rejects the others).
#[derive(Clone, Debug)]
pub struct ImportDecl {
    pub id: NodeId,
    pub path: ModulePath,
    pub kind: ImportKind,
    pub reexport: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Item {
    Func(FuncDecl),
    Const(ConstDecl),
    Record(RecordDecl),
    Enum(EnumDecl),
}

/// A `record Name { field: Type, … }` declaration (A1.1). Fields are ordered; mutability comes from the
/// binding, not a per-field keyword (RFC-0003 C-ALPHA-TYPE-1). No generic parameters in this batch.
#[derive(Clone, Debug)]
pub struct RecordDecl {
    pub name: Ident,
    /// Visibility (A4); `Private` unless declared `pub`.
    pub vis: Visibility,
    /// Generic type parameters (A1.3). Empty ⇒ non-generic record.
    pub generic_params: Vec<GenericParam>,
    pub fields: Vec<FieldDecl>,
    /// Member functions declared in the record body, after the fields, in source order.
    pub members: Vec<MemberDecl>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TypeRef,
    /// `Public` unless the field is declared with the contextual marker `priv`, which makes it private to the module
    /// that declares the record: only that module may name the field or construct the record with a literal.
    pub vis: Visibility,
    pub span: Span,
}

/// An `enum Name { V1, V2(T), V3(T, U), … }` declaration (A1.2). Variants are ordered; payloads are
/// positional and typed (named-payload variants are NOT specified in this batch). No generic
/// parameters in this batch. Enums are nominal tagged unions with value (structural) semantics.
#[derive(Clone, Debug)]
pub struct EnumDecl {
    pub name: Ident,
    /// Visibility (A4); `Private` unless declared `pub`.
    pub vis: Visibility,
    /// Generic type parameters (A1.3). Empty ⇒ non-generic enum.
    pub generic_params: Vec<GenericParam>,
    pub variants: Vec<VariantDecl>,
    /// Member functions declared in the enum body, after the variants, in source order.
    pub members: Vec<MemberDecl>,
    pub span: Span,
}

/// A member function declared in the body of a record or enum: a **method** when its first parameter is the receiver
/// `self`, otherwise an **associated function** (called as `Type::name(…)`). Members can only be declared in the body
/// of their type, so they always belong to the module that declares the type.
///
/// The parser makes the member an ordinary function declaration: the receiver becomes the first parameter, named
/// `self` and typed as the owner type applied to its own type parameters (`self: Box<T>`), and the owner's type
/// parameters (with their bounds) are prepended to the member's own type parameters. `owner_params` counts those
/// prepended parameters.
#[derive(Clone, Debug)]
pub struct MemberDecl {
    pub func: FuncDecl,
    /// Whether the first parameter of `func` is the receiver `self`.
    pub receiver: bool,
    /// How many leading entries of `func.generic_params` are the owner's type parameters.
    pub owner_params: usize,
}

/// The program-wide display name of a member function: `Type::member`.
#[must_use]
pub fn member_display_name(owner: &str, member: &str) -> String {
    let mut s = String::with_capacity(owner.len().saturating_add(2).saturating_add(member.len()));
    s.push_str(owner);
    s.push_str("::");
    s.push_str(member);
    s
}

/// The type that declares a member function, as written in its declaration.
#[derive(Clone, Copy, Debug)]
pub struct MemberOwner<'a> {
    /// The owner type's name.
    pub name: &'a Ident,
    pub member: &'a MemberDecl,
}

impl Program {
    /// Every function declaration of the program in one canonical order: each top-level function at its position,
    /// and the members of each record or enum, in source order, at the position of the type's declaration. Every
    /// phase that numbers functions iterates this order, so the numbering agrees across phases by construction.
    pub fn functions(&self) -> impl Iterator<Item = (&FuncDecl, Option<MemberOwner<'_>>)> {
        self.items.iter().flat_map(|item| {
            let (single, owner, members): (Option<&FuncDecl>, Option<&Ident>, &[MemberDecl]) =
                match item {
                    Item::Func(f) => (Some(f), None, &[]),
                    Item::Record(r) => (None, Some(&r.name), &r.members),
                    Item::Enum(e) => (None, Some(&e.name), &e.members),
                    Item::Const(_) => (None, None, &[]),
                };
            single.map(|f| (f, None)).into_iter().chain(
                members
                    .iter()
                    .map(move |m| (&m.func, owner.map(|name| MemberOwner { name, member: m }))),
            )
        })
    }
}

/// One `Variant` or `Variant(T, U, …)` in an enum declaration. `payloads` is empty for a nullary variant.
#[derive(Clone, Debug)]
pub struct VariantDecl {
    pub name: Ident,
    pub payloads: Vec<TypeRef>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FuncDecl {
    pub name: Ident,
    /// Visibility (A4); `Private` unless declared `pub`.
    pub vis: Visibility,
    /// Generic type parameters (A1.3). Empty ⇒ non-generic function.
    pub generic_params: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub ret: Option<TypeRef>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: Ident,
    pub ty: TypeRef,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ConstDecl {
    pub name: Ident,
    /// Visibility (A4); `Private` unless declared `pub`.
    pub vis: Visibility,
    pub ty: Option<Box<TypeRef>>,
    pub init: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    /// `let`/`var` — `mutable` distinguishes them (T-J/§5).
    Binding {
        mutable: bool,
        name: Ident,
        ty: Option<Box<TypeRef>>,
        init: Expr,
        span: Span,
    },
    Const(Box<ConstDecl>),
    /// Assignment to an existing variable (`ident = expr`), only for `var` (checked in M0.2).
    Assign {
        target: Ident,
        value: Expr,
        span: Span,
    },
    /// Field assignment `lvalue.field = expr` (A1.1). `target` is a field-access lvalue; the root binding
    /// must be `var`. Lowered with copy-on-write write-back so value semantics are preserved.
    SetField {
        target: Box<Expr>,
        value: Expr,
        span: Span,
    },
    If {
        cond: Expr,
        then_block: Block,
        else_branch: Option<Box<ElseBranch>>,
        span: Span,
    },
    While {
        cond: Expr,
        body: Block,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Expr(Expr),
    /// `defer { stmts }` or `defer expr` (A3): registers a cleanup of the innermost enclosing scope.
    Defer(Box<DeferStmt>),
    /// `using name = init { body }` (A3): acquires a native resource owned by `body`'s scope.
    Using(Box<UsingStmt>),
    /// `for x in iterable { body }` or `for a, b in iterable { body }` (A5).
    For(Box<ForStmt>),
    /// `break` (A5): leaves the innermost `while`/`for` loop.
    Break {
        span: Span,
    },
    /// `continue` (A5): starts the next iteration of the innermost `while`/`for` loop.
    Continue {
        span: Span,
    },
    /// Index assignment `receiver[index] = value` (A5). `target` is an [`Expr::Index`]; the receiver, the index
    /// and the value are evaluated in that order, then the element is written.
    SetIndex {
        target: Box<Expr>,
        value: Expr,
        span: Span,
    },
}

/// A `for` loop (A5): one or two bindings, the iterable expression and the body.
#[derive(Clone, Debug)]
pub struct ForStmt {
    pub id: NodeId,
    pub first: Ident,
    pub second: Option<Ident>,
    pub iterable: Expr,
    pub body: Block,
    pub span: Span,
}

/// One `key: value` entry of a map literal (A5).
#[derive(Clone, Debug)]
pub struct MapEntry {
    pub key: Expr,
    pub value: Expr,
}

/// A `defer` statement. Its body runs when the enclosing scope exits (by any exit), after the cleanups registered
/// later in that scope. It is analyzed as a zero-parameter closure (`id` identifies it like a closure literal).
#[derive(Clone, Debug)]
pub struct DeferStmt {
    pub id: NodeId,
    pub body: DeferBody,
    pub span: Span,
}

/// The body of a `defer`: a block (an infallible cleanup) or an expression (`Unit`, or `Result<Unit, Error>` for a
/// fallible cleanup).
#[derive(Clone, Debug)]
pub enum DeferBody {
    Block(Block),
    Expr(Expr),
}

/// A `using` statement: `init` acquires a resource bound immutably to `name` for `body`; the resource is disposed
/// when `body`'s scope exits.
#[derive(Clone, Debug)]
pub struct UsingStmt {
    pub name: Ident,
    pub init: Expr,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ElseBranch {
    Block(Block),
    If(Box<Stmt>), // else-if chaining (Stmt::If); boxed to keep this enum small (Stmt is large)
}

#[derive(Clone, Debug)]
pub enum Expr {
    Int {
        id: NodeId,
        value: i64,
        span: Span,
    },
    Float {
        id: NodeId,
        value: f64,
        span: Span,
    },
    Bool {
        id: NodeId,
        value: bool,
        span: Span,
    },
    Str {
        id: NodeId,
        value: String,
        span: Span,
    },
    /// A name use. Its node identity is the inner `Ident`'s `id` (it does not consume a separate
    /// `NodeId`), so the use site and the expression share one identity.
    Name(Ident),
    Unary {
        id: NodeId,
        op: UnOp,
        expr: Box<Expr>,
        span: Span,
    },
    Binary {
        id: NodeId,
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    Call {
        id: NodeId,
        callee: Ident,
        /// Turbofish type arguments `callee::<…>(args)` (A1.3). Empty ⇒ inferred / non-generic.
        type_args: Box<[TypeRef]>,
        args: Box<[Expr]>,
        span: Span,
    },
    /// A call whose callee is an arbitrary postfix expression (A2): the result of a call, a field
    /// access, or a parenthesized expression — `f(a)(b)`, `r.handler(x)`, `(g)(1)`. The callee is
    /// evaluated (once) to a function value, which is then called. A bare-identifier callee is the
    /// [`Expr::Call`] form.
    Apply {
        id: NodeId,
        callee: Box<Expr>,
        /// Explicit type arguments of a method call `recv.name::<T, …>(args)`: the method's own type parameters.
        /// Empty for every other call (and for a method call that infers them).
        type_args: Box<[TypeRef]>,
        args: Vec<Expr>,
        span: Span,
    },
    /// A name with explicit type arguments in value position, `name::<T, …>`, not followed by a call
    /// (A2): a generic function value with its type arguments fixed.
    GenericName {
        id: NodeId,
        name: Ident,
        type_args: Box<[TypeRef]>,
        span: Span,
    },
    /// A record literal `TypeName { field: expr, … }` (A1.1), optionally `TypeName::<…> { … }` (A1.3).
    RecordLit {
        id: NodeId,
        type_name: Ident,
        /// Turbofish type arguments (A1.3). Empty ⇒ inferred / non-generic.
        type_args: Box<[TypeRef]>,
        fields: Box<[FieldInit]>,
        span: Span,
    },
    /// Field access `base.field` (A1.1).
    Field {
        id: NodeId,
        base: Box<Expr>,
        field: Ident,
        span: Span,
    },
    /// An enum constructor `EnumName::Variant(args)` (A1.2). `args` is empty for a nullary variant
    /// written as `EnumName::Variant`. Payload arity and types are checked in semantic analysis.
    EnumCtor {
        id: NodeId,
        enum_name: Box<Ident>,
        /// Turbofish type arguments `EnumName::<…>::Variant(args)` (A1.3). Empty ⇒ inferred / non-generic.
        type_args: Box<[TypeRef]>,
        variant: Box<Ident>,
        /// Explicit type arguments of an associated-function call `Type::name::<T, …>(args)`: the function's own type
        /// parameters. Empty for an enum constructor (a variant has no type parameters of its own).
        member_type_args: Box<[TypeRef]>,
        args: Box<[Expr]>,
        span: Span,
    },
    /// A `match scrutinee { pattern => body, … }` expression (A1.2). First-match semantics, arm order
    /// significant; the scrutinee is evaluated once. As an expression, all arm bodies agree on one result
    /// type; in statement position the value is discarded (RFC-0001 §Alpha).
    Match {
        id: NodeId,
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
        span: Span,
    },
    /// A closure literal `fn [name](params) [-> R] { body }` (A2), boxed so that adding it does not enlarge every
    /// expression (and every recursive parser, analysis and lowering frame holding one).
    Closure(Box<ClosureLit>),
    /// The error-propagation operator `expr?`: the success payload of a `Result`/`Option`, or an early exit of the
    /// enclosing function or closure with the error (or `None`). A postfix operator.
    Try {
        id: NodeId,
        expr: Box<Expr>,
        span: Span,
    },
    /// A list literal `[e1, …, en]` or `[]` (A5): its type comes from the expected type, else from the first
    /// element whose type does not need one.
    ListLit {
        id: NodeId,
        elems: Box<[Expr]>,
        span: Span,
    },
    /// A map literal `[k1: v1, …]` or `[:]` (A5).
    MapLit {
        id: NodeId,
        entries: Box<[MapEntry]>,
        span: Span,
    },
    /// An index step `base[index]` (A5): `List<T>` by `Int`, `Map<K, V>` by `K`.
    Index {
        id: NodeId,
        base: Box<Expr>,
        index: Box<Expr>,
        span: Span,
    },
}

/// A closure literal `fn [name](params) [-> R] { body }` (A2). Each evaluation creates a new closure instance.
/// Parameter types are mandatory; without `-> R` the return type is `Unit`. The optional `name` is bound only
/// inside `body`, to the closure instance being called (named self-access).
#[derive(Clone, Debug)]
pub struct ClosureLit {
    pub id: NodeId,
    pub name: Option<Ident>,
    pub params: Vec<Param>,
    pub ret: Option<TypeRef>,
    pub body: Block,
    pub span: Span,
}

/// One arm of a `match`: a pattern and the body evaluated when it matches.
#[derive(Clone, Debug)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: MatchBody,
    pub span: Span,
}

/// A match arm body: an expression (its value is the arm's value) or a block (a statement sequence,
/// value `Unit`). No block-as-value exists in this batch, so a block arm has type `Unit`.
#[derive(Clone, Debug)]
pub enum MatchBody {
    Expr(Expr),
    Block(Block),
}

/// A pattern (A1.2). Bare identifiers are ambiguous at parse time (a nullary variant, a constant, or a
/// new binding); semantic analysis resolves them by the precedence variant → constant → binding.
/// Deferred in this batch: guard clauses, or-patterns, range patterns, `@`-bindings, named-field
/// (record) destructuring, binding mutability modifiers.
#[derive(Clone, Debug)]
pub enum Pattern {
    /// `_` — matches anything, binds nothing.
    Wildcard {
        span: Span,
    },
    /// A bare identifier: resolved in sema to a nullary variant, a constant, or a new binding.
    Ident(Ident),
    /// A constructor-form pattern `Name(sub, …)` — an enum variant with positional payload sub-patterns
    /// (which may themselves be nested patterns).
    Variant {
        id: NodeId,
        name: Ident,
        subpatterns: Box<[Pattern]>,
        span: Span,
    },
    /// A type-qualified variant pattern `Type::Variant` or `Type::Variant(sub, …)`. Unlike a bare identifier it is
    /// always a variant pattern, never a constant or a binding; semantic analysis requires `Type` to name the
    /// scrutinee's own enum. Boxed so the rarer qualified form does not enlarge every pattern.
    QualifiedVariant(Box<QualifiedVariantPattern>),
    /// Literal patterns, matched by value equality against the scrutinee / payload.
    Int {
        value: i64,
        span: Span,
    },
    Bool {
        value: bool,
        span: Span,
    },
    Str {
        value: String,
        span: Span,
    },
    Float {
        value: f64,
        span: Span,
    },
}

/// The parts of a [`Pattern::QualifiedVariant`]: the enum type it names and the variant pattern it qualifies, with the
/// same fields as [`Pattern::Variant`] (a no-payload variant written `Type::Variant` has no sub-patterns).
#[derive(Clone, Debug)]
pub struct QualifiedVariantPattern {
    /// The enum type name as written: `Type`, or `m.Type` for a type of an imported module.
    pub enum_name: Ident,
    pub id: NodeId,
    pub name: Ident,
    pub subpatterns: Box<[Pattern]>,
    pub span: Span,
}

impl Pattern {
    #[must_use]
    pub fn span(&self) -> Span {
        match self {
            Pattern::Wildcard { span, .. }
            | Pattern::Variant { span, .. }
            | Pattern::Int { span, .. }
            | Pattern::Bool { span, .. }
            | Pattern::Str { span, .. }
            | Pattern::Float { span, .. } => *span,
            Pattern::Ident(id) => id.span,
            Pattern::QualifiedVariant(q) => q.span,
        }
    }
}

/// One `field: expr` in a record literal.
#[derive(Clone, Debug)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Expr,
    pub span: Span,
}

impl Expr {
    #[must_use]
    pub fn span(&self) -> Span {
        match self {
            Expr::Int { span, .. }
            | Expr::Float { span, .. }
            | Expr::Bool { span, .. }
            | Expr::Str { span, .. }
            | Expr::Unary { span, .. }
            | Expr::Binary { span, .. }
            | Expr::Call { span, .. }
            | Expr::Apply { span, .. }
            | Expr::GenericName { span, .. }
            | Expr::RecordLit { span, .. }
            | Expr::Field { span, .. }
            | Expr::EnumCtor { span, .. }
            | Expr::Match { span, .. }
            | Expr::Try { span, .. }
            | Expr::ListLit { span, .. }
            | Expr::MapLit { span, .. }
            | Expr::Index { span, .. } => *span,
            Expr::Closure(c) => c.span,
            Expr::Name(id) => id.span,
        }
    }

    /// The node identity of this expression (M0.3). For `Name`, this is the inner `Ident`'s id.
    #[must_use]
    pub fn id(&self) -> NodeId {
        match self {
            Expr::Int { id, .. }
            | Expr::Float { id, .. }
            | Expr::Bool { id, .. }
            | Expr::Str { id, .. }
            | Expr::Unary { id, .. }
            | Expr::Binary { id, .. }
            | Expr::Call { id, .. }
            | Expr::Apply { id, .. }
            | Expr::GenericName { id, .. }
            | Expr::RecordLit { id, .. }
            | Expr::Field { id, .. }
            | Expr::EnumCtor { id, .. }
            | Expr::Match { id, .. }
            | Expr::Try { id, .. }
            | Expr::ListLit { id, .. }
            | Expr::MapLit { id, .. }
            | Expr::Index { id, .. } => *id,
            Expr::Closure(c) => c.id,
            Expr::Name(ident) => ident.id,
        }
    }
}

/// Destruction without native recursion along unbounded chains.
///
/// The syntax-depth guard bounds *nesting* (parentheses, blocks, prefix operators, call suffixes), but a
/// left-associative chain — `a + b + c + …` or `r.a.b.c…` — is built by a loop and can be arbitrarily long
/// while staying within that bound. Its tree is nevertheless as deep as it is long, so the derived (recursive)
/// destructor would exhaust the native stack. Every boxed sub-expression is therefore detached into an explicit
/// worklist and destroyed iteratively; vectors of sub-expressions (arguments, fields, arms) are destroyed by
/// their own elements' `drop`, whose native nesting is bounded by the syntax-depth guard.
impl Drop for Expr {
    fn drop(&mut self) {
        let mut work: Vec<Expr> = Vec::new();
        detach_boxed_children(self, &mut work);
        while let Some(mut e) = work.pop() {
            detach_boxed_children(&mut e, &mut work);
            // `e` is dropped here; its boxed children are detached placeholders.
        }
    }
}

/// Moves every boxed child of `e` that itself has boxed children into `work`, leaving a childless placeholder
/// in its slot (leaf children are left in place: dropping them cannot recurse).
fn detach_boxed_children(e: &mut Expr, work: &mut Vec<Expr>) {
    let mut take = |b: &mut Box<Expr>| {
        if has_boxed_children(b) {
            work.push(std::mem::replace(&mut **b, detached_placeholder()));
        }
    };
    match e {
        Expr::Unary { expr, .. } => take(expr),
        Expr::Binary { lhs, rhs, .. } => {
            take(lhs);
            take(rhs);
        }
        Expr::Apply { callee, .. } => take(callee),
        Expr::Field { base, .. } => take(base),
        Expr::Match { scrutinee, .. } => take(scrutinee),
        Expr::Try { expr, .. } => take(expr),
        Expr::Index { base, index, .. } => {
            take(base);
            take(index);
        }
        Expr::ListLit { .. } | Expr::MapLit { .. } => {}
        Expr::Int { .. }
        | Expr::Float { .. }
        | Expr::Bool { .. }
        | Expr::Str { .. }
        | Expr::Name(_)
        | Expr::Call { .. }
        | Expr::GenericName { .. }
        | Expr::RecordLit { .. }
        | Expr::EnumCtor { .. }
        | Expr::Closure(_) => {}
    }
}

fn has_boxed_children(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Unary { .. }
            | Expr::Binary { .. }
            | Expr::Apply { .. }
            | Expr::Field { .. }
            | Expr::Match { .. }
            | Expr::Try { .. }
            | Expr::Index { .. }
    )
}

/// A childless expression left in a slot whose subtree was detached for destruction; never observed.
fn detached_placeholder() -> Expr {
    Expr::Bool {
        id: NodeId(0),
        value: false,
        span: Span::new(0, 0),
    }
}

/// An `else if` chain is a linked list (`ElseBranch::If` → `Stmt::If` → its `else_branch`) as long as the chain,
/// with no nesting bound; it is unlinked iteratively, so destroying it never recurses along the chain.
impl Drop for ElseBranch {
    fn drop(&mut self) {
        let mut next = match self {
            ElseBranch::If(s) => detach_else(s),
            ElseBranch::Block(_) => None,
        };
        while let Some(mut b) = next {
            next = match &mut *b {
                ElseBranch::If(s) => detach_else(s),
                ElseBranch::Block(_) => None,
            };
            // `b` is dropped here, its own continuation already detached.
        }
    }
}

fn detach_else(s: &mut Stmt) -> Option<Box<ElseBranch>> {
    match s {
        Stmt::If { else_branch, .. } => else_branch.take(),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg, // -
    Not, // !
    /// `~` (bitwise complement of an `Int`).
    BitNot,
}

impl UnOp {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            UnOp::Neg => "-",
            UnOp::Not => "!",
            UnOp::BitNot => "~",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    /// `&` (bitwise and of `Int`s).
    BitAnd,
    /// `|` (bitwise or of `Int`s).
    BitOr,
    /// `^` (bitwise exclusive or of `Int`s).
    BitXor,
    /// `<<` (left shift of an `Int`).
    Shl,
    /// `>>` (arithmetic right shift of an `Int`).
    Shr,
    /// `>>>` (logical right shift of an `Int`).
    UShr,
}

impl BinOp {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::UShr => ">>>",
        }
    }
}

// ---- Deterministic S-expr printing (golden tests) -------------------------------------

#[must_use]
pub fn to_sexpr(program: &Program) -> String {
    let mut s = String::new();
    s.push_str("(program");
    for import in &program.imports {
        s.push(' ');
        import_sexpr(import, &mut s);
    }
    for item in &program.items {
        s.push(' ');
        let public = matches!(
            item,
            Item::Func(FuncDecl {
                vis: Visibility::Public,
                ..
            }) | Item::Const(ConstDecl {
                vis: Visibility::Public,
                ..
            }) | Item::Record(RecordDecl {
                vis: Visibility::Public,
                ..
            }) | Item::Enum(EnumDecl {
                vis: Visibility::Public,
                ..
            })
        );
        if public {
            s.push_str("(pub ");
            item_sexpr(item, &mut s);
            s.push(')');
        } else {
            item_sexpr(item, &mut s);
        }
    }
    s.push(')');
    s
}

/// S-expr form of an import (A4); absent from programs without imports, so older golden output is unchanged.
fn import_sexpr(import: &ImportDecl, s: &mut String) {
    let path = {
        let segs: Vec<&str> = import
            .path
            .segments
            .iter()
            .map(|i| i.name.as_str())
            .collect();
        let prefix = match &import.path.root {
            PathRoot::Absolute => String::new(),
            PathRoot::Relative { dots } => ".".repeat(*dots as usize),
            PathRoot::Alias(a) => format!("@{}.", a.name),
        };
        format!("{prefix}{}", segs.join("."))
    };
    match &import.kind {
        ImportKind::Whole { alias } => {
            s.push_str(&format!("(import {path}"));
            if let Some(a) = alias {
                s.push_str(&format!(" as {}", a.name));
            }
            s.push(')');
        }
        ImportKind::Wildcard { .. } => s.push_str(&format!("(from {path} *)")),
        ImportKind::Selective(items) => {
            s.push_str(if import.reexport {
                "(pub-from "
            } else {
                "(from "
            });
            s.push_str(&path);
            for it in items {
                s.push_str(&format!(" {}", it.name.name));
                if let Some(a) = &it.alias {
                    s.push_str(&format!(":{}", a.name));
                }
            }
            s.push(')');
        }
    }
}

/// Renders a generic-parameter list for the S-expr form, or `""` when there are none (so non-generic
/// declarations render exactly as before — backward-compatible golden output).
fn generics_sexpr(params: &[GenericParam]) -> String {
    if params.is_empty() {
        return String::new();
    }
    let mut out = String::from(" (generics");
    for p in params {
        out.push_str(&format!(" ({}", p.name.name));
        for b in &p.bounds {
            out.push_str(&format!(" {}", b.name));
        }
        out.push(')');
    }
    out.push(')');
    out
}

/// Renders turbofish type arguments for the S-expr form, or `""` when there are none.
fn type_args_sexpr(args: &[TypeRef]) -> String {
    if args.is_empty() {
        return String::new();
    }
    let inner = args
        .iter()
        .map(TypeRef::render)
        .collect::<Vec<_>>()
        .join(", ");
    format!(" (type-args {inner})")
}

fn item_sexpr(item: &Item, s: &mut String) {
    match item {
        Item::Func(f) => func_sexpr(f, s),
        Item::Const(c) => const_sexpr(c, s),
        Item::Record(r) => {
            s.push_str("(record ");
            s.push_str(&r.name.name);
            s.push_str(&generics_sexpr(&r.generic_params));
            s.push_str(" (fields");
            for fd in &r.fields {
                let marker = if fd.vis == Visibility::Private {
                    "priv "
                } else {
                    ""
                };
                s.push_str(&format!(" ({marker}{}:{})", fd.name.name, fd.ty.render()));
            }
            s.push(')');
            members_sexpr(&r.members, s);
            s.push(')');
        }
        Item::Enum(e) => {
            s.push_str("(enum ");
            s.push_str(&e.name.name);
            s.push_str(&generics_sexpr(&e.generic_params));
            s.push_str(" (variants");
            for v in &e.variants {
                s.push_str(&format!(" ({}", v.name.name));
                for p in &v.payloads {
                    s.push_str(&format!(" {}", p.render()));
                }
                s.push(')');
            }
            s.push(')');
            members_sexpr(&e.members, s);
            s.push(')');
        }
    }
}

fn func_sexpr(f: &FuncDecl, s: &mut String) {
    s.push_str("(fn ");
    s.push_str(&f.name.name);
    s.push_str(&generics_sexpr(&f.generic_params));
    s.push_str(" (params");
    for p in &f.params {
        s.push_str(&format!(" ({}:{})", p.name.name, p.ty.render()));
    }
    s.push(')');
    if let Some(r) = &f.ret {
        s.push_str(&format!(" (ret {})", r.render()));
    }
    s.push(' ');
    block_sexpr(&f.body, s);
    s.push(')');
}

/// S-expr form of a type's members; absent for a type without members, so older golden output is unchanged.
fn members_sexpr(members: &[MemberDecl], s: &mut String) {
    for m in members {
        s.push_str(if m.func.vis == Visibility::Public {
            " (pub-member "
        } else {
            " (member "
        });
        s.push_str(if m.receiver { "method " } else { "assoc " });
        func_sexpr(&m.func, s);
        s.push(')');
    }
}

fn const_sexpr(c: &ConstDecl, s: &mut String) {
    s.push_str("(const ");
    s.push_str(&c.name.name);
    if let Some(t) = &c.ty {
        s.push_str(&format!(":{}", t.render()));
    }
    s.push(' ');
    expr_sexpr(&c.init, s);
    s.push(')');
}

fn block_sexpr(b: &Block, s: &mut String) {
    s.push_str("(block");
    for st in &b.stmts {
        s.push(' ');
        stmt_sexpr(st, s);
    }
    s.push(')');
}

fn stmt_sexpr(st: &Stmt, s: &mut String) {
    match st {
        Stmt::Binding {
            mutable,
            name,
            ty,
            init,
            ..
        } => {
            s.push_str(if *mutable { "(var " } else { "(let " });
            s.push_str(&name.name);
            if let Some(t) = ty {
                s.push_str(&format!(":{}", t.render()));
            }
            s.push(' ');
            expr_sexpr(init, s);
            s.push(')');
        }
        Stmt::Const(c) => const_sexpr(c, s),
        Stmt::Assign { target, value, .. } => {
            s.push_str(&format!("(assign {} ", target.name));
            expr_sexpr(value, s);
            s.push(')');
        }
        Stmt::SetField { target, value, .. } => {
            s.push_str("(set-field ");
            expr_sexpr(target, s);
            s.push(' ');
            expr_sexpr(value, s);
            s.push(')');
        }
        Stmt::If { .. } => {
            // An `else if` chain is rendered by a loop (it may be arbitrarily long; see `parse_if`).
            let mut cur = st;
            let mut closers = 0usize;
            while let Stmt::If {
                cond,
                then_block,
                else_branch,
                ..
            } = cur
            {
                s.push_str("(if ");
                expr_sexpr(cond, s);
                s.push(' ');
                block_sexpr(then_block, s);
                closers += 1;
                let Some(eb) = else_branch else { break };
                s.push_str(" (else ");
                closers += 1;
                match eb.as_ref() {
                    ElseBranch::Block(b) => {
                        block_sexpr(b, s);
                        break;
                    }
                    ElseBranch::If(i) if matches!(**i, Stmt::If { .. }) => cur = i,
                    ElseBranch::If(i) => {
                        stmt_sexpr(i, s);
                        break;
                    }
                }
            }
            for _ in 0..closers {
                s.push(')');
            }
        }
        Stmt::While { cond, body, .. } => {
            s.push_str("(while ");
            expr_sexpr(cond, s);
            s.push(' ');
            block_sexpr(body, s);
            s.push(')');
        }
        Stmt::Return { value, .. } => {
            s.push_str("(return");
            if let Some(v) = value {
                s.push(' ');
                expr_sexpr(v, s);
            }
            s.push(')');
        }
        Stmt::Expr(e) => {
            s.push_str("(expr ");
            expr_sexpr(e, s);
            s.push(')');
        }
        Stmt::Defer(d) => {
            s.push_str("(defer ");
            match &d.body {
                DeferBody::Block(b) => block_sexpr(b, s),
                DeferBody::Expr(e) => expr_sexpr(e, s),
            }
            s.push(')');
        }
        Stmt::Using(u) => {
            s.push_str(&format!("(using {} ", u.name.name));
            expr_sexpr(&u.init, s);
            s.push(' ');
            block_sexpr(&u.body, s);
            s.push(')');
        }
        Stmt::For(f) => {
            s.push_str(&format!("(for {}", f.first.name));
            if let Some(b) = &f.second {
                s.push_str(&format!(" {}", b.name));
            }
            s.push(' ');
            expr_sexpr(&f.iterable, s);
            s.push(' ');
            block_sexpr(&f.body, s);
            s.push(')');
        }
        Stmt::Break { .. } => s.push_str("(break)"),
        Stmt::Continue { .. } => s.push_str("(continue)"),
        Stmt::SetIndex { target, value, .. } => {
            s.push_str("(set-index ");
            expr_sexpr(target, s);
            s.push(' ');
            expr_sexpr(value, s);
            s.push(')');
        }
    }
}

fn expr_sexpr(e: &Expr, s: &mut String) {
    // A left spine of binary operators and field accesses may be arbitrarily long (see `impl Drop for Expr`):
    // print its prefixes top-down, the innermost operand once, then the suffixes bottom-up — no recursion
    // along the spine.
    if matches!(e, Expr::Binary { .. } | Expr::Field { .. }) {
        let mut spine: Vec<&Expr> = Vec::new();
        let mut cur = e;
        loop {
            match cur {
                Expr::Binary { op, lhs, .. } => {
                    s.push_str(&format!("(binary {} ", op.as_str()));
                    spine.push(cur);
                    cur = lhs;
                }
                Expr::Field { base, .. } => {
                    s.push_str("(field ");
                    spine.push(cur);
                    cur = base;
                }
                _ => break,
            }
        }
        expr_sexpr(cur, s);
        for node in spine.iter().rev() {
            match node {
                Expr::Binary { rhs, .. } => {
                    s.push(' ');
                    expr_sexpr(rhs, s);
                    s.push(')');
                }
                Expr::Field { field, .. } => s.push_str(&format!(" {})", field.name)),
                _ => {}
            }
        }
        return;
    }
    match e {
        Expr::Int { value, .. } => s.push_str(&format!("(int {value})")),
        Expr::Float { value, .. } => s.push_str(&format!("(float {value})")),
        Expr::Bool { value, .. } => s.push_str(&format!("(bool {value})")),
        Expr::Str { value, .. } => s.push_str(&format!("(str {value:?})")),
        Expr::Name(id) => s.push_str(&format!("(name {})", id.name)),
        Expr::Unary { op, expr, .. } => {
            s.push_str(&format!("(unary {} ", op.as_str()));
            expr_sexpr(expr, s);
            s.push(')');
        }
        Expr::Binary { .. } | Expr::Field { .. } => {
            unreachable!("binary and field chains are printed by the spine loop above")
        }
        Expr::Call {
            callee,
            type_args,
            args,
            ..
        } => {
            s.push_str(&format!("(call {}", callee.name));
            s.push_str(&type_args_sexpr(type_args));
            for a in args {
                s.push(' ');
                expr_sexpr(a, s);
            }
            s.push(')');
        }
        Expr::Try { expr, .. } => {
            s.push_str("(try ");
            expr_sexpr(expr, s);
            s.push(')');
        }
        Expr::ListLit { elems, .. } => {
            s.push_str("(list");
            for a in elems {
                s.push(' ');
                expr_sexpr(a, s);
            }
            s.push(')');
        }
        Expr::MapLit { entries, .. } => {
            s.push_str("(map");
            for en in entries {
                s.push_str(" (");
                expr_sexpr(&en.key, s);
                s.push(' ');
                expr_sexpr(&en.value, s);
                s.push(')');
            }
            s.push(')');
        }
        Expr::Index { base, index, .. } => {
            s.push_str("(index ");
            expr_sexpr(base, s);
            s.push(' ');
            expr_sexpr(index, s);
            s.push(')');
        }
        Expr::Apply {
            callee,
            type_args,
            args,
            ..
        } => {
            s.push_str("(apply ");
            expr_sexpr(callee, s);
            s.push_str(&type_args_sexpr(type_args));
            for a in args {
                s.push(' ');
                expr_sexpr(a, s);
            }
            s.push(')');
        }
        Expr::GenericName {
            name, type_args, ..
        } => {
            s.push_str(&format!("(name {}", name.name));
            s.push_str(&type_args_sexpr(type_args));
            s.push(')');
        }
        Expr::RecordLit {
            type_name,
            type_args,
            fields,
            ..
        } => {
            s.push_str(&format!("(record-lit {}", type_name.name));
            s.push_str(&type_args_sexpr(type_args));
            for fi in fields {
                s.push_str(&format!(" ({} ", fi.name.name));
                expr_sexpr(&fi.value, s);
                s.push(')');
            }
            s.push(')');
        }
        Expr::EnumCtor {
            enum_name,
            type_args,
            variant,
            member_type_args,
            args,
            ..
        } => {
            s.push_str(&format!("(enum-ctor {}::{}", enum_name.name, variant.name));
            s.push_str(&type_args_sexpr(type_args));
            if !member_type_args.is_empty() {
                s.push_str(" (member");
                s.push_str(&type_args_sexpr(member_type_args));
                s.push(')');
            }
            for a in args {
                s.push(' ');
                expr_sexpr(a, s);
            }
            s.push(')');
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            s.push_str("(match ");
            expr_sexpr(scrutinee, s);
            for arm in arms {
                s.push_str(" (arm ");
                pattern_sexpr(&arm.pattern, s);
                s.push_str(" => ");
                match &arm.body {
                    MatchBody::Expr(e) => expr_sexpr(e, s),
                    MatchBody::Block(b) => block_sexpr(b, s),
                }
                s.push(')');
            }
            s.push(')');
        }
        Expr::Closure(c) => {
            let ClosureLit {
                name,
                params,
                ret,
                body,
                ..
            } = &**c;
            s.push_str("(closure");
            if let Some(n) = name {
                s.push(' ');
                s.push_str(&n.name);
            }
            s.push_str(" (params");
            for p in params {
                s.push_str(&format!(" ({}:{})", p.name.name, p.ty.render()));
            }
            s.push(')');
            if let Some(r) = ret {
                s.push_str(&format!(" (ret {})", r.render()));
            }
            s.push(' ');
            block_sexpr(body, s);
            s.push(')');
        }
    }
}

fn pattern_sexpr(p: &Pattern, s: &mut String) {
    match p {
        Pattern::Wildcard { .. } => s.push('_'),
        Pattern::Ident(id) => s.push_str(&format!("(pat-ident {})", id.name)),
        Pattern::Variant {
            name, subpatterns, ..
        } => {
            s.push_str(&format!("(pat-variant {}", name.name));
            for sp in subpatterns {
                s.push(' ');
                pattern_sexpr(sp, s);
            }
            s.push(')');
        }
        Pattern::QualifiedVariant(q) => {
            s.push_str(&format!(
                "(pat-variant {}::{}",
                q.enum_name.name, q.name.name
            ));
            for sp in &q.subpatterns {
                s.push(' ');
                pattern_sexpr(sp, s);
            }
            s.push(')');
        }
        Pattern::Int { value, .. } => s.push_str(&format!("(pat-int {value})")),
        Pattern::Bool { value, .. } => s.push_str(&format!("(pat-bool {value})")),
        Pattern::Str { value, .. } => s.push_str(&format!("(pat-str {value:?})")),
        Pattern::Float { value, .. } => s.push_str(&format!("(pat-float {value})")),
    }
}

#[cfg(test)]
mod layout_tests {
    /// Adding an expression form must not enlarge every expression: the frames of the recursive parser, analysis
    /// and lowering paths hold expressions, so their size is a native-stack property. Larger forms are boxed.
    #[test]
    fn expressions_and_statements_keep_their_size() {
        assert!(
            std::mem::size_of::<super::Expr>() <= 144,
            "{}",
            std::mem::size_of::<super::Expr>()
        );
        assert!(
            std::mem::size_of::<super::Stmt>() <= 296,
            "{}",
            std::mem::size_of::<super::Stmt>()
        );
    }
}

/// Every node of a kind takes the size of the kind's largest variant, and the syntax tree is kept for the whole
/// compilation: a new large variant would grow every expression or statement. Large, rare payloads are boxed.
#[cfg(all(test, target_pointer_width = "64"))]
mod node_size_tests {
    use super::*;

    #[test]
    fn common_nodes_stay_small() {
        assert!(
            std::mem::size_of::<Expr>() <= 80,
            "Expr: {}",
            std::mem::size_of::<Expr>()
        );
        assert!(
            std::mem::size_of::<Stmt>() <= 136,
            "Stmt: {}",
            std::mem::size_of::<Stmt>()
        );
        assert!(
            std::mem::size_of::<Pattern>() <= 64,
            "Pattern: {}",
            std::mem::size_of::<Pattern>()
        );
    }
}
