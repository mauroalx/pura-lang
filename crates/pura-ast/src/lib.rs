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

#[derive(Clone, Debug)]
pub struct Ident {
    pub id: NodeId,
    pub name: String,
    pub span: Span,
}

/// Reference to a named type (M0: Int/Float/Bool/String/Unit). Semantic validation is a
/// later phase (M0.2); the parser only records the name.
#[derive(Clone, Debug)]
pub struct TypeRef {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Program {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug)]
pub enum Item {
    Func(FuncDecl),
    Const(ConstDecl),
    Record(RecordDecl),
    Enum(EnumDecl),
}

/// A `record Name { field: Type, … }` declaration (A1.1). Fields are ordered; mutability comes from the
/// binding, not a per-field keyword (RFC-0003 C-ALPHA-TYPE-1). No generic parameters in this batch (D-1).
#[derive(Clone, Debug)]
pub struct RecordDecl {
    pub name: Ident,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TypeRef,
    pub span: Span,
}

/// An `enum Name { V1, V2(T), V3(T, U), … }` declaration (A1.2). Variants are ordered; payloads are
/// positional and typed (named-payload variants are NOT specified in this batch — D-2). No generic
/// parameters in this batch (D-1). Enums are nominal tagged unions with value (structural) semantics.
#[derive(Clone, Debug)]
pub struct EnumDecl {
    pub name: Ident,
    pub variants: Vec<VariantDecl>,
    pub span: Span,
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
    pub ty: Option<TypeRef>,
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
        ty: Option<TypeRef>,
        init: Expr,
        span: Span,
    },
    Const(ConstDecl),
    /// Assignment to an existing variable (`ident = expr`), only for `var` (checked in M0.2).
    Assign {
        target: Ident,
        value: Expr,
        span: Span,
    },
    /// Field assignment `lvalue.field = expr` (A1.1). `target` is a field-access lvalue; the root binding
    /// must be `var`. Lowered with copy-on-write write-back so value semantics are preserved.
    SetField {
        target: Expr,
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
        args: Vec<Expr>,
        span: Span,
    },
    /// A record literal `TypeName { field: expr, … }` (A1.1). Fields in source order.
    RecordLit {
        id: NodeId,
        type_name: Ident,
        fields: Vec<FieldInit>,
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
        enum_name: Ident,
        variant: Ident,
        args: Vec<Expr>,
        span: Span,
    },
    /// A `match scrutinee { pattern => body, … }` expression (A1.2). First-match semantics, arm order
    /// significant; the scrutinee is evaluated once. As an expression, all arm bodies agree on one result
    /// type; in statement position the value is discarded (RFC-0001 §Alpha, R1.2-MATCH).
    Match {
        id: NodeId,
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
        span: Span,
    },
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
/// new binding); semantic analysis resolves them by the precedence variant → constant → binding (C04).
/// Deferred in this batch (D-3): guard clauses, or-patterns, range patterns, `@`-bindings, named-field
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
        subpatterns: Vec<Pattern>,
        span: Span,
    },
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
            | Expr::RecordLit { span, .. }
            | Expr::Field { span, .. }
            | Expr::EnumCtor { span, .. }
            | Expr::Match { span, .. } => *span,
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
            | Expr::RecordLit { id, .. }
            | Expr::Field { id, .. }
            | Expr::EnumCtor { id, .. }
            | Expr::Match { id, .. } => *id,
            Expr::Name(ident) => ident.id,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg, // -
    Not, // !
}

impl UnOp {
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            UnOp::Neg => "-",
            UnOp::Not => "!",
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
        }
    }
}

// ---- Deterministic S-expr printing (golden tests) -------------------------------------

#[must_use]
pub fn to_sexpr(program: &Program) -> String {
    let mut s = String::new();
    s.push_str("(program");
    for item in &program.items {
        s.push(' ');
        item_sexpr(item, &mut s);
    }
    s.push(')');
    s
}

fn item_sexpr(item: &Item, s: &mut String) {
    match item {
        Item::Func(f) => {
            s.push_str("(fn ");
            s.push_str(&f.name.name);
            s.push_str(" (params");
            for p in &f.params {
                s.push_str(&format!(" ({}:{})", p.name.name, p.ty.name));
            }
            s.push(')');
            if let Some(r) = &f.ret {
                s.push_str(&format!(" (ret {})", r.name));
            }
            s.push(' ');
            block_sexpr(&f.body, s);
            s.push(')');
        }
        Item::Const(c) => const_sexpr(c, s),
        Item::Record(r) => {
            s.push_str("(record ");
            s.push_str(&r.name.name);
            s.push_str(" (fields");
            for fd in &r.fields {
                s.push_str(&format!(" ({}:{})", fd.name.name, fd.ty.name));
            }
            s.push_str("))");
        }
        Item::Enum(e) => {
            s.push_str("(enum ");
            s.push_str(&e.name.name);
            s.push_str(" (variants");
            for v in &e.variants {
                s.push_str(&format!(" ({}", v.name.name));
                for p in &v.payloads {
                    s.push_str(&format!(" {}", p.name));
                }
                s.push(')');
            }
            s.push_str("))");
        }
    }
}

fn const_sexpr(c: &ConstDecl, s: &mut String) {
    s.push_str("(const ");
    s.push_str(&c.name.name);
    if let Some(t) = &c.ty {
        s.push_str(&format!(":{}", t.name));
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
                s.push_str(&format!(":{}", t.name));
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
        Stmt::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            s.push_str("(if ");
            expr_sexpr(cond, s);
            s.push(' ');
            block_sexpr(then_block, s);
            if let Some(eb) = else_branch {
                s.push_str(" (else ");
                match eb.as_ref() {
                    ElseBranch::Block(b) => block_sexpr(b, s),
                    ElseBranch::If(i) => stmt_sexpr(i, s),
                }
                s.push(')');
            }
            s.push(')');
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
    }
}

fn expr_sexpr(e: &Expr, s: &mut String) {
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
        Expr::Binary { op, lhs, rhs, .. } => {
            s.push_str(&format!("(binary {} ", op.as_str()));
            expr_sexpr(lhs, s);
            s.push(' ');
            expr_sexpr(rhs, s);
            s.push(')');
        }
        Expr::Call { callee, args, .. } => {
            s.push_str(&format!("(call {}", callee.name));
            for a in args {
                s.push(' ');
                expr_sexpr(a, s);
            }
            s.push(')');
        }
        Expr::RecordLit {
            type_name, fields, ..
        } => {
            s.push_str(&format!("(record-lit {}", type_name.name));
            for fi in fields {
                s.push_str(&format!(" ({} ", fi.name.name));
                expr_sexpr(&fi.value, s);
                s.push(')');
            }
            s.push(')');
        }
        Expr::Field { base, field, .. } => {
            s.push_str("(field ");
            expr_sexpr(base, s);
            s.push_str(&format!(" {})", field.name));
        }
        Expr::EnumCtor {
            enum_name,
            variant,
            args,
            ..
        } => {
            s.push_str(&format!("(enum-ctor {}::{}", enum_name.name, variant.name));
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
        Pattern::Int { value, .. } => s.push_str(&format!("(pat-int {value})")),
        Pattern::Bool { value, .. } => s.push_str(&format!("(pat-bool {value})")),
        Pattern::Str { value, .. } => s.push_str(&format!("(pat-str {value:?})")),
        Pattern::Float { value, .. } => s.push_str(&format!("(pat-float {value})")),
    }
}
