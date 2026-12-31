//! Compiler for the Milestone 0 subset of Pura-Lang.
//!
//! **M0.3 step 3: constant evaluation.** This module evaluates every `const` to a concrete value
//! at compile time — the **mandatory** evaluation required by MILESTONE_0 §5 (a `const` must have
//! a value), which is distinct from **constant folding** of ordinary expressions (an optional
//! optimization that is *not* implemented here and is deliberately deferred).
//!
//! Semantic equivalence (MILESTONE_0 §3): the evaluator reuses the shared scalar semantics in
//! [`pura_bytecode::ops`], so compile-time evaluation and the VM compute the same results
//! and raise the same kinds of error (checked integer overflow, division/remainder by zero,
//! IEEE-754 floats including `NaN`/`-0.0`), with no silent coercion. `&&`/`||` short-circuit and
//! left-to-right evaluation are honored. The evaluator assumes a **valid** semantic model (one is
//! produced by `pura_sema::analyze` only when there are no errors), so names/types are already
//! resolved; it never re-resolves them. Lowering to bytecode is step 4 (not here).

mod inline;
mod lower;
mod source_map;
#[doc(hidden)]
pub use inline::{set_closure_inlining_for_tests, set_inlining_for_tests};
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub use inline::{set_i6_force_scalar_for_tests, set_i6_rules_for_tests};
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub use inline::{take_closure_census_for_tests, take_closure_sites_for_tests};
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub use lower::set_coll_key_for_tests;
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub use lower::set_map_match_for_tests;
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub use lower::set_map_set_int_for_tests;
pub use lower::{lower_module, lower_module_with_budget, lower_program_with_budget, LowerResult};

/// One module of a whole program, as compilation consumes it: the modules come in canonical order (dependencies
/// first, the entry module last), exactly as semantic analysis received them.
///
/// **Caller precondition.** Lowering trusts its caller: the units must be the same modules, with the same canonical
/// names and in the same order, that produced the semantic model passed alongside them. Lowering does not re-check
/// that correspondence, and this API is not a boundary for untrusted input. A caller that passes other names (for
/// example, longer ones) can get an internal lowering error, after transient work that the declaration-name budget
/// of analysis did not account for. The command line always passes the units analysis received.
#[derive(Clone, Copy)]
pub struct CompileUnit<'a> {
    /// The canonical module name (`$entry`, `$app:a.b`, `lib#d:a.b`).
    pub canonical: &'a str,
    pub is_entry: bool,
    pub program: &'a Program,
}

impl<'a> CompileUnit<'a> {
    /// The entry module of a single-file program.
    #[must_use]
    pub fn entry(program: &'a Program) -> Self {
        CompileUnit {
            canonical: "$entry",
            is_entry: true,
            program,
        }
    }

    /// The program-wide name of a declaration of this module: bare in the entry module, otherwise
    /// `<canonical module name>.<name>`. It matches the names semantic analysis gives.
    #[must_use]
    pub fn decl_name(&self, name: &str) -> String {
        if self.is_entry {
            name.to_string()
        } else {
            pura_sema::qualified_decl_name(self.canonical, name)
        }
    }
}
pub use source_map::{FunctionSpans, SourceMap, SourceMapError};

// The compiler's admission limits and the bytecode's default admission limits are defined once in each layer; these
// compile-time checks keep them equal, so the compiler never produces a module its own loader rejects by default.
const _: () = {
    assert!(
        pura_sema::ClosureLimits::DEFAULT.max_captures_per_closure
            == pura_bytecode::DEFAULT_CAPTURES_PER_CLOSURE as usize
    );
    assert!(
        pura_sema::MAX_FUNCTION_TYPE_PARAMS == pura_bytecode::DEFAULT_FUNCTION_TYPE_PARAMS as usize
    );
    assert!(
        pura_sema::ClosureLimits::SUPPORTED.max_captures_per_closure
            == pura_bytecode::MAX_SUPPORTED_CAPTURES_PER_CLOSURE as usize
    );
};

/// The bytecode native registry of the language catalog without the collection natives (the language natives, plus
/// the test-only resource natives and handle types when `conformance` is set), derived from the native catalog: the
/// contracts of the natives a program calls by name.
#[must_use]
pub fn native_registry(conformance: bool) -> pura_bytecode::NativeRegistry {
    pura_bytecode::NativeRegistry::of_catalog(
        pura_natives::Catalog::language(conformance).without_collections(),
    )
}

use std::collections::HashMap;

use pura_ast::{BinOp, Block, ConstDecl, ElseBranch, Expr, Item, MatchBody, Program, Stmt, UnOp};
use pura_bytecode::ops::ArithError;
use pura_bytecode::{ops, CmpOp, Const, FloatBits, IntBitsOp, NumBinOp};
use pura_diagnostics::{Category, Diagnostic, Diagnostics, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_sema::{SemanticModel, SymbolId};
use pura_span::Span;

/// Stable diagnostic codes for constant evaluation. These are the compile-time manifestation of
/// the runtime controlled-panic conditions (MILESTONE_0 §3): the same *kind* of error, surfaced as
/// a diagnostic because a `const` is evaluated during compilation.
pub mod codes {
    /// Integer overflow during constant evaluation.
    pub const CONST_INT_OVERFLOW: &str = "E0023";
    /// Division by zero during constant evaluation.
    pub const CONST_DIV_BY_ZERO: &str = "E0024";
    /// Remainder by zero during constant evaluation.
    pub const CONST_REM_BY_ZERO: &str = "E0025";
    /// A shift count outside `0..=63` during constant evaluation (`<<`, `>>`, `>>>`).
    pub const CONST_SHIFT_COUNT: &str = "E0065";
    /// Internal: a function could not be lowered to bytecode. This is a guard so a valid M0
    /// program never silently produces an incomplete module (MILESTONE_0 step 5); it is not
    /// expected to occur for a program accepted by the semantic analysis.
    pub const LOWERING_FAILED: &str = "E0026";
}

/// The evaluated value of every `const`, keyed by its symbol, plus any constant-evaluation
/// diagnostics. A `const` whose evaluation failed (e.g. overflow) has no entry.
#[derive(Clone, Debug, Default)]
pub struct ConstValues {
    values: HashMap<SymbolId, Const>,
    pub diagnostics: Diagnostics,
}

impl ConstValues {
    #[must_use]
    pub fn get(&self, sym: SymbolId) -> Option<&Const> {
        self.values.get(&sym)
    }
    #[must_use]
    pub fn len(&self) -> usize {
        self.values.len()
    }
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}

/// Evaluates all constants (top-level first, in source order, then function-local), using the
/// resolved semantic model to look up references to other constants.
#[must_use]
pub fn evaluate_consts(program: &Program, model: &SemanticModel) -> ConstValues {
    evaluate_consts_with_budget(program, model, DEFAULT_DIAGNOSTIC_BUDGET)
}

/// Evaluates all constants under an explicit compilation-wide diagnostic budget.
///
/// The pipeline threads the **remaining** shared budget here so const-evaluation diagnostics draw on the
/// single compilation-wide budget together with the other stages. `evaluate_consts` is the
/// default-budget form.
#[must_use]
pub fn evaluate_consts_with_budget(
    program: &Program,
    model: &SemanticModel,
    budget: usize,
) -> ConstValues {
    evaluate_program_consts_with_budget(&[CompileUnit::entry(program)], model, budget)
}

/// Evaluates the constants of a whole program of one or more modules (A4), in canonical order.
#[must_use]
pub fn evaluate_program_consts_with_budget(
    units: &[CompileUnit<'_>],
    model: &SemanticModel,
    budget: usize,
) -> ConstValues {
    let mut ev = Evaluator {
        model,
        values: HashMap::new(),
        diags: Diagnostics::with_budget(budget),
    };
    // Modules in canonical order: a module's constants may name its dependencies' constants, evaluated first.
    for u in units {
        for item in &u.program.items {
            if let Item::Const(c) = item {
                ev.eval_const_decl(c);
            }
        }
    }
    for u in units {
        for (f, _) in u.program.functions() {
            ev.eval_block_consts(&f.body);
        }
    }
    ConstValues {
        values: ev.values,
        diagnostics: ev.diags,
    }
}

struct Evaluator<'a> {
    model: &'a SemanticModel,
    values: HashMap<SymbolId, Const>,
    diags: Diagnostics,
}

impl Evaluator<'_> {
    fn eval_const_decl(&mut self, c: &ConstDecl) {
        if let Some(v) = self.eval(&c.init) {
            if let Some(sym) = self.model.decl_symbol(c.name.id) {
                self.values.insert(sym, v);
            }
        }
    }

    fn eval_block_consts(&mut self, b: &Block) {
        for st in &b.stmts {
            self.eval_stmt_consts(st);
        }
    }

    fn eval_stmt_consts(&mut self, st: &Stmt) {
        match st {
            // A const initializer is a constant expression: it contains no closure.
            Stmt::Const(c) => self.eval_const_decl(c),
            Stmt::Binding { init: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return { value: Some(e), .. } => self.eval_nested_consts(e),
            Stmt::SetField { target, value, .. } => {
                self.eval_nested_consts(target);
                self.eval_nested_consts(value);
            }
            Stmt::If { .. } => {
                // An `else if` chain may be arbitrarily long: follow it with a loop, not recursion.
                let mut cur = st;
                while let Stmt::If {
                    cond,
                    then_block,
                    else_branch,
                    ..
                } = cur
                {
                    self.eval_nested_consts(cond);
                    self.eval_block_consts(then_block);
                    match else_branch.as_deref() {
                        None => break,
                        Some(ElseBranch::Block(b)) => {
                            self.eval_block_consts(b);
                            break;
                        }
                        Some(ElseBranch::If(s)) => cur = s,
                    }
                }
                if !matches!(cur, Stmt::If { .. }) {
                    self.eval_stmt_consts(cur);
                }
            }
            Stmt::While { cond, body, .. } => {
                self.eval_nested_consts(cond);
                self.eval_block_consts(body);
            }
            Stmt::Return { value: None, .. } => {}
            Stmt::Defer(d) => match &d.body {
                pura_ast::DeferBody::Block(b) => self.eval_block_consts(b),
                pura_ast::DeferBody::Expr(e) => self.eval_nested_consts(e),
            },
            Stmt::Using(u) => {
                self.eval_nested_consts(&u.init);
                self.eval_block_consts(&u.body);
            }
            Stmt::For(f) => {
                self.eval_nested_consts(&f.iterable);
                self.eval_block_consts(&f.body);
            }
            Stmt::SetIndex { target, value, .. } => {
                self.eval_nested_consts(target);
                self.eval_nested_consts(value);
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }

    /// Evaluates a constant expression to a value, or `None` if a sub-evaluation failed (a
    /// diagnostic has then already been recorded, or a referenced const failed earlier).
    fn eval(&mut self, e: &Expr) -> Option<Const> {
        if matches!(e, Expr::Binary { .. }) {
            return self.eval_spine(e);
        }
        match e {
            Expr::Int { value, .. } => Some(Const::Int(*value)),
            Expr::Float { value, .. } => Some(Const::Float(FloatBits::from_f64(*value))),
            Expr::Bool { value, .. } => Some(Const::Bool(*value)),
            Expr::Str { value, .. } => Some(Const::Str(value.clone())),
            Expr::Name(ident) => {
                let sym = self.model.use_symbol(ident.id)?;
                self.values.get(&sym).cloned()
            }
            Expr::Unary { op, expr, span, .. } => self.eval_unary(*op, expr, *span),
            Expr::Binary { .. } => unreachable!("binary chains are evaluated by `eval_spine`"),
            // A call (direct or through a function value) and a function value are not constant expressions
            // (sema rejects them, E0020); unreachable on a valid model.
            Expr::Call { .. } | Expr::Apply { .. } | Expr::GenericName { .. } => None,
            // Records, enums, and match are not constant expressions in this batch (sema rejects composite
            // and match expressions in a const context before const-eval).
            Expr::RecordLit { .. }
            | Expr::Field { .. }
            | Expr::EnumCtor { .. }
            | Expr::Match { .. } => None,
            // A closure is not a constant expression (sema rejects it, E0020).
            Expr::Closure(_) => None,
            // The `?` operator is not a constant expression (sema rejects it, E0020).
            Expr::Try { .. } => None,
            // Collection literals and index steps are not constant expressions (sema rejects them, E0020).
            Expr::ListLit { .. } | Expr::MapLit { .. } | Expr::Index { .. } => None,
        }
    }

    /// Evaluates the local constants declared inside every closure literal (and match-arm block) nested in the
    /// expression `e`. The expression is walked with an explicit stack, so a long operator or field chain is not
    /// followed recursively; entering a closure body recurses once per closure, bounded by the syntax-depth guard.
    fn eval_nested_consts(&mut self, e: &Expr) {
        let mut stack: Vec<&Expr> = vec![e];
        while let Some(x) = stack.pop() {
            match x {
                Expr::Int { .. }
                | Expr::Float { .. }
                | Expr::Bool { .. }
                | Expr::Str { .. }
                | Expr::Name(_)
                | Expr::GenericName { .. } => {}
                Expr::Unary { expr, .. } | Expr::Try { expr, .. } => stack.push(expr),
                Expr::Binary { lhs, rhs, .. } => {
                    stack.push(lhs);
                    stack.push(rhs);
                }
                Expr::Call { args, .. } | Expr::EnumCtor { args, .. } => stack.extend(args.iter()),
                Expr::Apply { callee, args, .. } => {
                    stack.push(callee);
                    stack.extend(args.iter());
                }
                Expr::RecordLit { fields, .. } => stack.extend(fields.iter().map(|f| &f.value)),
                Expr::Field { base, .. } => stack.push(base),
                Expr::ListLit { elems, .. } => stack.extend(elems.iter()),
                Expr::MapLit { entries, .. } => {
                    for en in entries.iter() {
                        stack.push(&en.key);
                        stack.push(&en.value);
                    }
                }
                Expr::Index { base, index, .. } => {
                    stack.push(base);
                    stack.push(index);
                }
                Expr::Match {
                    scrutinee, arms, ..
                } => {
                    stack.push(scrutinee);
                    for arm in arms {
                        match &arm.body {
                            MatchBody::Expr(b) => stack.push(b),
                            MatchBody::Block(b) => self.eval_block_consts(b),
                        }
                    }
                }
                Expr::Closure(c) => self.eval_block_consts(&c.body),
            }
        }
    }

    fn eval_unary(&mut self, op: UnOp, expr: &Expr, span: Span) -> Option<Const> {
        let v = self.eval(expr)?;
        match (op, v) {
            (UnOp::Neg, Const::Int(i)) => self.int_result(ops::int_neg(i), span),
            (UnOp::Neg, Const::Float(f)) => Some(Const::Float(FloatBits::from_f64(
                ops::float_neg(f.to_f64()),
            ))),
            (UnOp::Not, Const::Bool(b)) => Some(Const::Bool(!b)),
            // `~a` is `a ^ -1`, exactly the operation lowering emits for it.
            (UnOp::BitNot, Const::Int(i)) => {
                self.int_result(ops::int_bits(IntBitsOp::Xor, i, -1), span)
            }
            _ => None, // type-inconsistent: unreachable on a valid model
        }
    }

    /// Evaluates a left spine of binary operators (`a + b + …`, which may be arbitrarily long) **iteratively**:
    /// the innermost operand first, then each operator bottom-up with its right operand — the order of the
    /// recursive definition, so values, short-circuiting and diagnostics are unchanged.
    fn eval_spine(&mut self, top: &Expr) -> Option<Const> {
        let mut spine: Vec<&Expr> = Vec::new();
        let mut cur = top;
        while let Expr::Binary { lhs, .. } = cur {
            spine.push(cur);
            cur = lhs;
        }
        let mut v = self.eval(cur)?;
        for node in spine.iter().rev() {
            let Expr::Binary { op, rhs, span, .. } = node else {
                unreachable!("only binary links are collected")
            };
            v = self.eval_binary(*op, v, rhs, *span)?;
        }
        Some(v)
    }

    /// `l op rhs`, given the already-evaluated left operand `l` (see [`Self::eval_spine`]).
    fn eval_binary(&mut self, op: BinOp, l: Const, rhs: &Expr, span: Span) -> Option<Const> {
        // Short-circuit operators evaluate the right operand only when needed (left to right).
        if matches!(op, BinOp::And | BinOp::Or) {
            let Const::Bool(lb) = l else { return None };
            // `a && b` = if a then b else false ; `a || b` = if a then true else b.
            if op == BinOp::And && !lb {
                return Some(Const::Bool(false));
            }
            if op == BinOp::Or && lb {
                return Some(Const::Bool(true));
            }
            let r = self.eval(rhs)?;
            return match r {
                Const::Bool(rb) => Some(Const::Bool(rb)),
                _ => None,
            };
        }

        let r = self.eval(rhs)?;
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let nb = num_op(op);
                match (l, r) {
                    (Const::Int(a), Const::Int(b)) => {
                        self.int_result(ops::int_arith(nb, a, b), span)
                    }
                    (Const::Float(a), Const::Float(b)) => Some(Const::Float(FloatBits::from_f64(
                        ops::float_arith(nb, a.to_f64(), b.to_f64()),
                    ))),
                    _ => None,
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let c = cmp_op(op);
                match (l, r) {
                    (Const::Int(a), Const::Int(b)) => Some(Const::Bool(ops::int_cmp(c, a, b))),
                    (Const::Float(a), Const::Float(b)) => {
                        Some(Const::Bool(ops::float_cmp(c, a.to_f64(), b.to_f64())))
                    }
                    _ => None,
                }
            }
            BinOp::Eq | BinOp::Ne => {
                let equal = match (l, r) {
                    (Const::Int(a), Const::Int(b)) => a == b,
                    // IEEE-754 equality (NaN != NaN) via the raw f64 compare.
                    (Const::Float(a), Const::Float(b)) => a.to_f64() == b.to_f64(),
                    (Const::Bool(a), Const::Bool(b)) => a == b,
                    (Const::Str(a), Const::Str(b)) => a == b,
                    _ => return None,
                };
                Some(Const::Bool(if op == BinOp::Ne { !equal } else { equal }))
            }
            BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::UShr => match (l, r) {
                (Const::Int(a), Const::Int(b)) => {
                    self.int_result(ops::int_bits(bits_op(op), a, b), span)
                }
                _ => None,
            },
            BinOp::And | BinOp::Or => unreachable!("handled above"),
        }
    }

    fn int_result(&mut self, r: Result<i64, ArithError>, span: Span) -> Option<Const> {
        match r {
            Ok(i) => Some(Const::Int(i)),
            Err(e) => {
                let (code, msg) = match e {
                    ArithError::IntOverflow => (
                        codes::CONST_INT_OVERFLOW,
                        "integer overflow in constant evaluation",
                    ),
                    ArithError::DivByZero => (
                        codes::CONST_DIV_BY_ZERO,
                        "division by zero in constant evaluation",
                    ),
                    ArithError::RemByZero => (
                        codes::CONST_REM_BY_ZERO,
                        "remainder by zero in constant evaluation",
                    ),
                    ArithError::ShiftCount => (
                        codes::CONST_SHIFT_COUNT,
                        "shift count out of range (0 to 63) in constant evaluation",
                    ),
                };
                self.diags
                    .push(Diagnostic::error(Category::Semantic, code, msg, span));
                None
            }
        }
    }
}

pub(crate) fn num_op(op: BinOp) -> NumBinOp {
    match op {
        BinOp::Add => NumBinOp::Add,
        BinOp::Sub => NumBinOp::Sub,
        BinOp::Mul => NumBinOp::Mul,
        BinOp::Div => NumBinOp::Div,
        BinOp::Rem => NumBinOp::Rem,
        _ => unreachable!("num_op on a non-arithmetic operator"),
    }
}

/// The bytecode sub-operation of a bitwise or shift operator.
pub(crate) fn bits_op(op: BinOp) -> IntBitsOp {
    match op {
        BinOp::BitAnd => IntBitsOp::And,
        BinOp::BitOr => IntBitsOp::Or,
        BinOp::BitXor => IntBitsOp::Xor,
        BinOp::Shl => IntBitsOp::Shl,
        BinOp::Shr => IntBitsOp::Shr,
        BinOp::UShr => IntBitsOp::UShr,
        _ => unreachable!("bits_op on a non-bitwise operator"),
    }
}

pub(crate) fn cmp_op(op: BinOp) -> CmpOp {
    match op {
        BinOp::Lt => CmpOp::Lt,
        BinOp::Le => CmpOp::Le,
        BinOp::Gt => CmpOp::Gt,
        BinOp::Ge => CmpOp::Ge,
        _ => unreachable!("cmp_op on a non-comparison operator"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Evaluates all consts in `src`, returning `(ConstValues, model)`. Requires a valid program.
    fn eval(src: &str) -> (ConstValues, SemanticModel) {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "parse errors in test");
        let model = pura_sema::analyze(&parsed.program)
            .model
            .expect("valid program");
        let values = evaluate_consts(&parsed.program, &model);
        (values, model)
    }

    /// Looks up the value of a named top-level const.
    fn val(values: &ConstValues, model: &SemanticModel, name: &str) -> Option<Const> {
        let sym = model.symbols().iter().find(|s| s.name == name)?.id;
        values.get(sym).cloned()
    }

    fn err_codes(values: &ConstValues) -> Vec<String> {
        values.diagnostics.semantic_ids()
    }

    #[test]
    fn evaluates_int_and_reference() {
        let (v, m) = eval("const A = 2\nconst B = A + 1\nfn main() {}");
        assert_eq!(val(&v, &m, "A"), Some(Const::Int(2)));
        assert_eq!(val(&v, &m, "B"), Some(Const::Int(3)));
        assert!(!v.diagnostics.has_errors());
    }

    #[test]
    fn evaluates_float_and_bool() {
        let (v, m) = eval("const F = 1.5 + 0.5\nconst B = 1 < 2 && true\nfn main() {}");
        assert_eq!(
            val(&v, &m, "F"),
            Some(Const::Float(FloatBits::from_f64(2.0)))
        );
        assert_eq!(val(&v, &m, "B"), Some(Const::Bool(true)));
    }

    #[test]
    fn i64_min_literal_evaluates() {
        let (v, m) = eval("const M = -9223372036854775808\nfn main() {}");
        assert_eq!(val(&v, &m, "M"), Some(Const::Int(i64::MIN)));
    }

    #[test]
    fn integer_overflow_is_a_diagnostic() {
        let (v, _) = eval("const X = 9223372036854775807 + 1\nfn main() {}");
        assert_eq!(err_codes(&v), vec!["semantic:E0023".to_string()]);
    }

    #[test]
    fn min_div_minus_one_overflows() {
        let (v, _) = eval("const M = -9223372036854775808\nconst N = M / -1\nfn main() {}");
        assert!(err_codes(&v).contains(&"semantic:E0023".to_string()));
    }

    #[test]
    fn division_by_zero_is_a_diagnostic() {
        let (v, _) = eval("const D = 10 / 0\nfn main() {}");
        assert_eq!(err_codes(&v), vec!["semantic:E0024".to_string()]);
    }

    #[test]
    fn remainder_by_zero_is_a_diagnostic() {
        let (v, _) = eval("const R = 10 % 0\nfn main() {}");
        assert_eq!(err_codes(&v), vec!["semantic:E0025".to_string()]);
    }

    #[test]
    fn remainder_sign_follows_dividend() {
        let (v, m) = eval("const A = -7 % 3\nconst B = 7 % -3\nfn main() {}");
        assert_eq!(val(&v, &m, "A"), Some(Const::Int(-1)));
        assert_eq!(val(&v, &m, "B"), Some(Const::Int(1)));
    }

    #[test]
    fn negative_zero_is_preserved() {
        let (v, m) = eval("const Z = -0.0\nfn main() {}");
        let z = val(&v, &m, "Z").unwrap();
        assert_eq!(z, Const::Float(FloatBits((-0.0_f64).to_bits())));
        assert_ne!(z, Const::Float(FloatBits::from_f64(0.0)), "+0.0 vs -0.0");
    }

    #[test]
    fn short_circuit_skips_the_failing_operand() {
        // `false && (1 / 0 == 0)` must NOT evaluate the right operand, so no div-by-zero error.
        let (v, m) = eval("const S = false && (1 / 0 == 0)\nfn main() {}");
        assert!(
            !v.diagnostics.has_errors(),
            "short-circuit avoids the division"
        );
        assert_eq!(val(&v, &m, "S"), Some(Const::Bool(false)));
    }

    #[test]
    fn or_short_circuits_on_true() {
        let (v, m) = eval("const S = true || (1 / 0 == 0)\nfn main() {}");
        assert!(!v.diagnostics.has_errors());
        assert_eq!(val(&v, &m, "S"), Some(Const::Bool(true)));
    }

    #[test]
    fn nan_equality_is_false() {
        // (0.0/0.0) is NaN; NaN == NaN is false, so the const is false.
        let (v, m) = eval("const N = (0.0 / 0.0) == (0.0 / 0.0)\nfn main() {}");
        assert_eq!(val(&v, &m, "N"), Some(Const::Bool(false)));
    }

    // ---- local const evaluation (scope/shadowing/uncalled/unreachable) --------

    #[test]
    fn local_const_in_scopes_evaluates_with_shadowing() {
        // Two distinct local consts named `A` (shadowing) both evaluate to their own value.
        let (v, m) =
            eval("fn main() {\n  const A = 1\n  if true {\n    const A = 2\n    print(A)\n  }\n}");
        let a_syms: Vec<_> = m.symbols().iter().filter(|s| s.name == "A").collect();
        assert_eq!(a_syms.len(), 2, "two distinct `A` symbols");
        assert_eq!(v.get(a_syms[0].id), Some(&Const::Int(1)));
        assert_eq!(v.get(a_syms[1].id), Some(&Const::Int(2)));
    }

    #[test]
    fn const_in_uncalled_function_is_still_evaluated() {
        // `unused` is never called, but its const is still evaluated (and its overflow reported).
        let (v, _) = eval("fn unused() { const X = 9223372036854775807 + 1 }\nfn main() {}");
        assert!(v.diagnostics.has_errors());
        assert!(v
            .diagnostics
            .semantic_ids()
            .contains(&"semantic:E0023".to_string()));
    }

    #[test]
    fn const_in_unreachable_block_is_still_evaluated() {
        // Code after a `return` is unreachable (a warning), but a const there is still evaluated.
        let (v, _) = eval("fn main() {\n  return\n  const Y = 10 / 0\n}");
        assert!(v
            .diagnostics
            .semantic_ids()
            .contains(&"semantic:E0024".to_string()));
    }
}
