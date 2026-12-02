//! Lowering of the resolved AST to the bytecode model, with register allocation (M0.3 step 4).
//!
//! This lowers expressions and **straight-line** statements (`let`/`var`/`const`, assignment,
//! expression statements, `return`) into [`pura_bytecode`] instructions, allocating **frame-relative
//! registers in the compiler** (register allocation is the compiler's job, not the semantic
//! model's). Constants are evaluated beforehand (step 3) and interned into the module's constant
//! pool here.
//!
//! **Control flow (`if`/`while`, and `&&`/`||` short-circuit) and function calls are step 5** and
//! are not lowered here: a function that uses them is reported as not-yet-lowered
//! ([`LowerResult::lowered_all`] becomes false) and is omitted from the module, without failing.
//!
//! Register allocation strategy **[EI]**: a naive frame-relative allocator. Registers
//! `[0, num_locals)` hold parameters and live local bindings; temporaries are allocated above them
//! and reset after each statement. Register *reuse* beyond this (e.g. liveness-based coloring) is a
//! future optimization **[OF]**. A `Move` copies a value and is **not** an ownership transfer.

use std::collections::HashMap;

use pura_ast::{
    BinOp, Block, ElseBranch, Expr, FuncDecl, Ident, Item, MatchArm, MatchBody, Pattern, Program,
    Stmt, UnOp,
};
use pura_bytecode::{
    BytecodeModule, CmpOp, CodeOffset, Const, ConstPool, FloatBits, FuncIdx, FunctionChunk,
    InstanceEntry, Instr, NativeIdx, PrimTy, Reg, TypeExpr, TypeRef,
};
use pura_diagnostics::{Category, Diagnostic, Diagnostics, DEFAULT_DIAGNOSTIC_BUDGET};
use pura_sema::{Callable, SemanticModel, SymbolId, Ty};
use pura_span::Span;

use crate::source_map::{FunctionSpans, SourceMap};
use crate::{cmp_op, codes, num_op, ConstValues};

/// Map a resolved semantic type to its serialized bytecode signature tag (v2; ADR-0025).
///
/// Returns `None` for `Ty::Error` (the poison type, which never reaches a well-analyzed model) so a
/// caller bails rather than lowering an unrepresentable type. Future nominal/generic categories are
/// not representable in A1.0 and would return `None` here until their owning batch adds them.
/// Maps a resolved semantic type to a bytecode type tag. Composite types are module-local, referenced by
/// their type-def index (C02). The type-def section lists records first (indices `0..enum_offset`), then
/// enums, so an enum's tag index is `enum_offset + Ty::Enum(idx)`; `enum_offset` is the record count.
/// The module-local type-definition index of a non-generic composite `Ty` (records first, then enums).
fn composite_typedef_idx(ty: Ty, enum_offset: u32) -> Option<u32> {
    match ty {
        Ty::Record(idx) => Some(idx),
        Ty::Enum(idx) => Some(enum_offset + idx),
        _ => None,
    }
}

/// Converts a resolved **non-generic** `Ty` to a v4 open `TypeExpr` (a closed one in this subset): a
/// primitive leaf, or a zero-argument application `App(typedef_idx, [])` for a composite. A generic
/// instantiation / type parameter / open application is **not** emitted by the non-generic lowering path
/// (the non-generic lowering path keeps generics fail-closed): it returns `None`, and the caller reports a controlled error,
/// never a wrong type.
fn ty_to_type_expr(ty: Ty, enum_offset: u32) -> Option<TypeExpr> {
    match ty {
        Ty::Unit => Some(TypeExpr::Prim(PrimTy::Unit)),
        Ty::Bool => Some(TypeExpr::Prim(PrimTy::Bool)),
        Ty::Int => Some(TypeExpr::Prim(PrimTy::Int)),
        Ty::Float => Some(TypeExpr::Prim(PrimTy::Float)),
        Ty::Str => Some(TypeExpr::Prim(PrimTy::Str)),
        Ty::Record(_) | Ty::Enum(_) => {
            composite_typedef_idx(ty, enum_offset).map(|base| TypeExpr::App {
                base,
                args: Vec::new(),
            })
        }
        Ty::Instance(_) | Ty::Param(_) | Ty::OpenApp(_) | Ty::Error => None,
    }
}

/// The result of lowering a program: the bytecode module, the in-memory **source map** (optional
/// diagnostic metadata — not part of the bytecode, not serialized), and any lowering diagnostics. A
/// valid M0 program lowers completely; a lowering failure is reported explicitly (never a silently
/// incomplete module), via `semantic:E0026`. The source map always has exactly one `FunctionSpans`
/// per lowered function, aligned with `module.functions`.
pub struct LowerResult {
    pub module: BytecodeModule,
    pub source_map: SourceMap,
    pub diagnostics: Diagnostics,
}

/// Lowers every function of a (valid, const-evaluated) program to the bytecode model, building an
/// in-memory source map keyed by the logical `source` name (what the front end called the file —
/// never a machine-absolute path).
#[must_use]
pub fn lower_module(
    program: &Program,
    model: &SemanticModel,
    consts: &ConstValues,
    source: &str,
) -> LowerResult {
    lower_module_with_budget(program, model, consts, source, DEFAULT_DIAGNOSTIC_BUDGET)
}

/// Lowers a module under an explicit compilation-wide diagnostic budget (A1-R03).
///
/// The pipeline threads the **remaining** shared budget into the lowering collector so its diagnostics
/// draw on the single compilation-wide budget together with the other stages. `lower_module` is the
/// default-budget form.
#[must_use]
pub fn lower_module_with_budget(
    program: &Program,
    model: &SemanticModel,
    consts: &ConstValues,
    source: &str,
    budget: usize,
) -> LowerResult {
    let mut module = BytecodeModule::new();
    let mut source_map = SourceMap::new(source);
    let mut diagnostics = Diagnostics::with_budget(budget);
    // Build the v3 type-definition section from the resolved composite tables. Records come first, in
    // declaration order (so a record's index equals its `Ty::Record(index)` / `TypeTag::Composite(index)`),
    // then enums (so an enum's tag index is `enum_offset + Ty::Enum(index)`). `enum_offset` is the record
    // count; it is passed to `ty_to_tag` for every member type so composite references resolve correctly.
    let enum_offset = model.record_defs().len() as u32;
    for rd in model.record_defs() {
        let mut fields = Vec::with_capacity(rd.fields.len());
        for (fname, fty) in &rd.fields {
            match ty_to_type_expr(*fty, enum_offset) {
                Some(te) => fields.push((fname.clone(), te)),
                None => {
                    diagnostics.push(Diagnostic::error(
                        Category::Semantic,
                        codes::LOWERING_FAILED,
                        format!(
                            "internal: record `{}` field `{fname}` has no representable type",
                            rd.name
                        ),
                        Span::new(0, 0),
                    ));
                }
            }
        }
        module.type_defs.push(pura_bytecode::TypeDef::Record {
            name: rd.name.clone(),
            // Non-generic: no type parameters. (Generic records are a later checkpoint.)
            params: Vec::new(),
            fields,
        });
    }
    for ed in model.enum_defs() {
        let mut variants = Vec::with_capacity(ed.variants.len());
        for v in &ed.variants {
            let mut payloads = Vec::with_capacity(v.payloads.len());
            for pty in &v.payloads {
                match ty_to_type_expr(*pty, enum_offset) {
                    Some(te) => payloads.push(te),
                    None => {
                        diagnostics.push(Diagnostic::error(
                            Category::Semantic,
                            codes::LOWERING_FAILED,
                            format!(
                                "internal: enum `{}` variant `{}` has a payload with no representable type",
                                ed.name, v.name
                            ),
                            Span::new(0, 0),
                        ));
                    }
                }
            }
            variants.push(pura_bytecode::EnumVariant {
                name: v.name.clone(),
                payloads,
            });
        }
        module.type_defs.push(pura_bytecode::TypeDef::Enum {
            name: ed.name.clone(),
            params: Vec::new(),
            variants,
        });
    }

    // Module instance table (format v4): the non-generic frozen universe. Each composite type definition has
    // exactly one canonical instance `App(typedef_idx, [])`, emitted in type-def order, so a type
    // definition's index equals its `TypeInstanceId`. Constructions reference instances via
    // `TypeRef::Instance(typedef_idx)`. Generic instantiations (closure-generated) are a later checkpoint.
    for i in 0..module.type_defs.len() as u32 {
        module.instances.push(InstanceEntry {
            base: i,
            args: Vec::new(),
        });
    }
    for item in &program.items {
        if let Item::Func(f) = item {
            // A1.3: a generic function declaration is a template, not an emittable body — it is lowered
            // per concrete instantiation under the generics bytecode encoding (a later checkpoint), not as
            // a standalone function here. Skip it; a *call* to a generic function is fail-closed separately
            // (its result/arguments involve a generic type that the current format cannot encode).
            if !f.generic_params.is_empty() {
                continue;
            }
            let (lowered, lw_had_errors) = {
                let mut lw = Lowerer::new(model, consts, &mut module.consts);
                let c = lw.lower_function(f);
                let had_errors = lw.diags.has_errors();
                for d in lw.diags.items() {
                    diagnostics.push(d.clone());
                }
                (c, had_errors)
            };
            if let Some((chunk, spans)) = lowered {
                module.functions.push(chunk);
                source_map.push_function(FunctionSpans::new(spans));
            } else if !lw_had_errors {
                // Explicit diagnosis: never leave a valid program with a silently incomplete module.
                // (If the lowerer already recorded a specific diagnostic, that one suffices.)
                diagnostics.push(Diagnostic::error(
                    Category::Semantic,
                    codes::LOWERING_FAILED,
                    format!("internal: could not lower function `{}`", f.name.name),
                    f.name.span,
                ));
            }
        }
    }
    LowerResult {
        module,
        source_map,
        diagnostics,
    }
}

struct Lowerer<'a> {
    model: &'a SemanticModel,
    consts: &'a ConstValues,
    pool: &'a mut ConstPool,
    /// Register holding each parameter / `let` / `var` binding (consts are not registers).
    reg_of: HashMap<SymbolId, Reg>,
    /// Registers `[0, num_locals)` are reserved for parameters and live locals.
    num_locals: u32,
    /// Next temporary register (`>= num_locals`).
    temp_top: u32,
    /// High-water mark of registers used (the function's register-window size).
    max_reg: u32,
    code: Vec<Instr>,
    /// Source span attributed to each instruction, in lockstep with `code` (step 8). Kept parallel
    /// to `code` so every `code[i]` has a `spans[i]`; it feeds the source map, never the bytecode.
    spans: Vec<Span>,
    diags: Diagnostics,
}

impl<'a> Lowerer<'a> {
    fn new(model: &'a SemanticModel, consts: &'a ConstValues, pool: &'a mut ConstPool) -> Self {
        Lowerer {
            model,
            consts,
            pool,
            reg_of: HashMap::new(),
            num_locals: 0,
            temp_top: 0,
            max_reg: 0,
            code: Vec::new(),
            spans: Vec::new(),
            diags: Diagnostics::new(),
        }
    }

    fn bump_max(&mut self) {
        self.max_reg = self.max_reg.max(self.temp_top);
    }

    /// Current instruction index (a jump target).
    fn here(&self) -> CodeOffset {
        CodeOffset(self.code.len() as u32)
    }

    /// Emits an instruction with its source span, keeping `code` and `spans` in lockstep. Returns
    /// the instruction's index. Synthetic control-flow instructions take the span of the construct
    /// they implement (there is no one-to-one AST↔instruction correspondence).
    fn emit(&mut self, instr: Instr, span: Span) -> usize {
        let idx = self.code.len();
        self.code.push(instr);
        self.spans.push(span);
        idx
    }

    /// Emits a placeholder `JumpIfFalse` and returns its index for later patching.
    fn emit_jump_if_false(&mut self, cond: Reg, span: Span) -> usize {
        self.emit(
            Instr::JumpIfFalse {
                cond,
                target: CodeOffset(0),
            },
            span,
        )
    }

    /// Emits a placeholder `Jump` and returns its index for later patching.
    fn emit_jump(&mut self, span: Span) -> usize {
        self.emit(
            Instr::Jump {
                target: CodeOffset(0),
            },
            span,
        )
    }

    /// Patches a previously emitted jump at `idx` to point at `target`.
    fn patch(&mut self, idx: usize, target: CodeOffset) {
        match &mut self.code[idx] {
            Instr::Jump { target: t } | Instr::JumpIfFalse { target: t, .. } => *t = target,
            _ => unreachable!("patch target is not a jump"),
        }
    }

    fn alloc_local(&mut self) -> Reg {
        let r = Reg(self.num_locals);
        self.num_locals += 1;
        self.temp_top = self.num_locals;
        self.max_reg = self.max_reg.max(self.num_locals);
        r
    }

    fn alloc_temp(&mut self) -> Reg {
        let r = Reg(self.temp_top);
        self.temp_top += 1;
        self.max_reg = self.max_reg.max(self.temp_top);
        r
    }

    fn reset_temps(&mut self) {
        self.temp_top = self.num_locals;
    }

    fn lower_function(&mut self, f: &FuncDecl) -> Option<(FunctionChunk, Vec<Span>)> {
        for (i, p) in f.params.iter().enumerate() {
            let sym = self.model.decl_symbol(p.name.id)?;
            self.reg_of.insert(sym, Reg(i as u32));
        }
        self.num_locals = f.params.len() as u32;
        self.temp_top = self.num_locals;
        self.max_reg = self.num_locals;

        self.lower_block(&f.body)?;
        // A Unit function may fall off the end; ensure a trailing return. This is a synthetic
        // instruction with no direct source text, so it takes the function body's span.
        if !matches!(self.code.last(), Some(Instr::Return { .. })) {
            self.emit(Instr::Return { src: None }, f.body.span);
        }
        // v2 signature (ADR-0025): the authoritative parameter/return types come from the semantic
        // model (FuncInfo), never reconstructed from names. The model exists only for a
        // well-analyzed program, so types are concrete (never `Ty::Error`); `ty_to_tag` bails
        // defensively otherwise.
        let fid = self.model.func_decl(f.name.id)?;
        let sig = self.model.function(fid);
        let enum_offset = self.model.record_defs().len() as u32;
        // v4 signature: parameter/return types are open `TypeExpr`s (closed in this non-generic
        // path) from the semantic model, never reconstructed from names. This path lowers only non-generic
        // functions (generic ones are skipped above), so `generic_params`/`type_exprs` are empty.
        let mut params_ty = Vec::with_capacity(sig.params.len());
        for &pty in &sig.params {
            params_ty.push(ty_to_type_expr(pty, enum_offset)?);
        }
        let ret_ty = ty_to_type_expr(sig.ret, enum_offset)?;
        let chunk = FunctionChunk {
            name: f.name.name.clone(),
            arity: f.params.len() as u16,
            num_registers: self.max_reg,
            generic_params: Vec::new(),
            params_ty,
            ret_ty,
            type_exprs: Vec::new(),
            code: std::mem::take(&mut self.code),
        };
        Some((chunk, std::mem::take(&mut self.spans)))
    }

    /// Lowers a block in its own register scope: locals declared inside are freed on exit, so
    /// their registers can be reused by sibling/later code (the high-water mark is unchanged).
    fn lower_block(&mut self, b: &Block) -> Option<()> {
        let saved_locals = self.num_locals;
        for st in &b.stmts {
            self.reset_temps();
            self.lower_stmt(st)?;
        }
        self.num_locals = saved_locals;
        self.temp_top = self.num_locals;
        Some(())
    }

    fn lower_stmt(&mut self, st: &Stmt) -> Option<()> {
        match st {
            Stmt::Binding {
                name, init, span, ..
            } => {
                let sym = self.model.decl_symbol(name.id)?;
                let local = self.alloc_local();
                self.reg_of.insert(sym, local);
                let r = self.lower_expr(init)?;
                self.emit(Instr::Move { dst: local, src: r }, *span);
                Some(())
            }
            // A `const` is a compile-time value (step 3); it occupies no register and is loaded
            // from the constant pool at each use.
            Stmt::Const(_) => Some(()),
            Stmt::Assign {
                target,
                value,
                span,
            } => {
                let r = self.lower_expr(value)?;
                let sym = self.model.use_symbol(target.id)?;
                let dst = *self.reg_of.get(&sym)?;
                self.emit(Instr::Move { dst, src: r }, *span);
                Some(())
            }
            Stmt::SetField {
                target,
                value,
                span,
            } => self.lower_set_field(target, value, *span),
            Stmt::Return { value, span } => {
                let src = match value {
                    Some(e) => Some(self.lower_expr(e)?),
                    None => None,
                };
                self.emit(Instr::Return { src }, *span);
                Some(())
            }
            Stmt::Expr(e) => {
                self.lower_expr(e)?;
                Some(())
            }
            Stmt::If {
                cond,
                then_block,
                else_branch,
                span,
            } => {
                let rc = self.lower_expr(cond)?;
                // Synthetic control-flow jumps take the `if` statement's span.
                let jf = self.emit_jump_if_false(rc, *span);
                self.lower_block(then_block)?;
                match else_branch {
                    None => {
                        let end = self.here();
                        self.patch(jf, end);
                    }
                    Some(eb) => {
                        // Skip the "jump over else" only if the then-branch can fall through. When
                        // it ends in a `return`, that jump would be dead code and, if the else is
                        // the last code, its backpatched target would be one-past-the-end (an
                        // invalid target). So emit it only when the then-branch does not terminate.
                        let then_terminates =
                            matches!(self.code.last(), Some(Instr::Return { .. }));
                        let jend = if then_terminates {
                            None
                        } else {
                            Some(self.emit_jump(*span))
                        };
                        let else_start = self.here();
                        self.patch(jf, else_start);
                        match eb.as_ref() {
                            ElseBranch::Block(b) => self.lower_block(b)?,
                            ElseBranch::If(s) => self.lower_stmt(s)?,
                        }
                        if let Some(j) = jend {
                            let end = self.here();
                            self.patch(j, end);
                        }
                    }
                }
                Some(())
            }
            Stmt::While { cond, body, span } => {
                let loop_start = self.here();
                let rc = self.lower_expr(cond)?;
                let jf = self.emit_jump_if_false(rc, *span);
                self.lower_block(body)?;
                // The back edge is a synthetic jump: attribute it to the `while` statement.
                self.emit(Instr::Jump { target: loop_start }, *span);
                let end = self.here();
                self.patch(jf, end);
                Some(())
            }
        }
    }

    /// Lowers `e` into a register holding its value, or `None` if it uses a step-5 construct.
    fn lower_expr(&mut self, e: &Expr) -> Option<Reg> {
        match e {
            Expr::Int { value, span, .. } => self.load_const(Const::Int(*value), *span),
            Expr::Float { value, span, .. } => {
                self.load_const(Const::Float(FloatBits::from_f64(*value)), *span)
            }
            Expr::Bool { value, span, .. } => self.load_const(Const::Bool(*value), *span),
            Expr::Str { value, span, .. } => self.load_const(Const::Str(value.clone()), *span),
            Expr::Name(ident) => {
                let sym = self.model.use_symbol(ident.id)?;
                if let Some(&reg) = self.reg_of.get(&sym) {
                    // A parameter or local binding: read its register directly.
                    Some(reg)
                } else {
                    // A constant (global or local): load its evaluated value at the use site.
                    let c = self.consts.get(sym)?.clone();
                    self.load_const(c, ident.span)
                }
            }
            Expr::Unary { op, expr, span, .. } => {
                let a = self.lower_expr(expr)?;
                let ty = self.model.expr_type(expr.id())?;
                let dst = self.alloc_temp();
                let instr = match (op, ty) {
                    (UnOp::Neg, Ty::Int) => Instr::NegInt { dst, a },
                    (UnOp::Neg, Ty::Float) => Instr::NegFloat { dst, a },
                    (UnOp::Not, Ty::Bool) => Instr::Not { dst, a },
                    _ => return None,
                };
                self.emit(instr, *span);
                Some(dst)
            }
            Expr::Binary {
                op, lhs, rhs, span, ..
            } => {
                if matches!(op, BinOp::And | BinOp::Or) {
                    return self.lower_short_circuit(*op, lhs, rhs, *span);
                }
                let a = self.lower_expr(lhs)?;
                let b = self.lower_expr(rhs)?;
                let lty = self.model.expr_type(lhs.id())?;
                // `Unit` equality (`Unit` is Equatable). Both operands were evaluated
                // above, preserving evaluation order and side effects; the single `Unit` value makes the
                // result constant (`()==()` → true, `()!=()` → false), so load it directly — there is no
                // `Unit` comparison opcode and none is needed.
                if matches!(op, BinOp::Eq | BinOp::Ne) && lty == Ty::Unit {
                    let _ = (a, b);
                    return self.load_const(Const::Bool(matches!(op, BinOp::Eq)), *span);
                }
                let dst = self.alloc_temp();
                let instr = self.binary_instr(*op, lty, dst, a, b)?;
                self.emit(instr, *span);
                Some(dst)
            }
            Expr::Call { id, args, span, .. } => self.lower_call(*id, args, *span),
            Expr::RecordLit {
                id, fields, span, ..
            } => self.lower_record_lit(*id, fields, *span),
            Expr::Field {
                base, field, span, ..
            } => self.lower_field(base, field, *span),
            Expr::EnumCtor {
                id,
                variant,
                args,
                span,
                ..
            } => self.lower_enum_ctor(*id, variant, args, *span),
            Expr::Match {
                scrutinee,
                arms,
                span,
                ..
            } => self.lower_match(scrutinee, arms, *span),
        }
    }

    /// Lowers an enum constructor `EnumName::Variant(args)` to `NewEnum`. The enum's type-def index comes
    /// from the resolved semantic type (the type-def section lists enums after records, so the index is
    /// `record_count + Ty::Enum(idx)`); the variant tag is the variant's position in declaration order.
    /// Arguments are evaluated left to right.
    fn lower_enum_ctor(
        &mut self,
        id: pura_ast::NodeId,
        variant: &Ident,
        args: &[Expr],
        span: Span,
    ) -> Option<Reg> {
        let Ty::Enum(idx) = self.model.expr_type(id)? else {
            return None;
        };
        // The type-def index equals the canonical `TypeInstanceId` (one `App(idx, [])` per type def).
        let typedef = self.model.record_defs().len() as u32 + idx;
        let variant_tag = self.model.enum_defs()[idx as usize]
            .variants
            .iter()
            .position(|v| v.name == variant.name)? as u16;
        let mut arg_regs = Vec::with_capacity(args.len());
        for a in args {
            arg_regs.push(self.lower_expr(a)?);
        }
        let dst = self.alloc_temp();
        self.emit(
            Instr::NewEnum {
                dst,
                ty: TypeRef::Instance(typedef),
                variant: variant_tag,
                arg_regs,
            },
            span,
        );
        Some(dst)
    }

    /// Lowers a `match` expression. The scrutinee is evaluated **once** into a stable local. Arms are
    /// tested in source order (first-match semantics): each non-final arm emits its pattern test, and on
    /// failure jumps to the next arm; on success it binds, evaluates its body into the shared `result`
    /// register, and jumps to the end. The final arm is emitted **without a test** — semantic analysis has
    /// proven the match exhaustive, so any value reaching the last arm must match it (first-match +
    /// exhaustiveness) — which both preserves first-match semantics and guarantees `result` is written on
    /// every path reaching the end (no uninitialized read, no trap opcode needed).
    fn lower_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], span: Span) -> Option<Reg> {
        let scrut_ty = self.model.expr_type(scrutinee.id())?;
        // Evaluate the scrutinee once into a stable local (survives temp resets inside block arm bodies).
        let sv = self.lower_expr(scrutinee)?;
        let scrut = self.alloc_local();
        self.emit(
            Instr::Move {
                dst: scrut,
                src: sv,
            },
            span,
        );
        let result = self.alloc_local();
        let mut end_jumps: Vec<usize> = Vec::new();
        let n = arms.len();
        for (i, arm) in arms.iter().enumerate() {
            let saved_nl = self.num_locals;
            let saved_tt = self.temp_top;
            let is_last = i + 1 == n;
            let mut fail: Vec<usize> = Vec::new();
            if is_last {
                self.lower_pattern_bind(&arm.pattern, scrut, scrut_ty)?;
            } else {
                self.lower_pattern_test(&arm.pattern, scrut, scrut_ty, &mut fail)?;
            }
            self.lower_match_body(&arm.body, result)?;
            if !is_last {
                end_jumps.push(self.emit_jump(arm.span));
            }
            let next = self.here();
            for fj in fail {
                self.patch(fj, next);
            }
            // Free the arm's binding/payload locals for reuse by the next arm (scrut/result stay live).
            self.num_locals = saved_nl;
            self.temp_top = saved_tt;
        }
        let end = self.here();
        for ej in end_jumps {
            self.patch(ej, end);
        }
        Some(result)
    }

    fn lower_match_body(&mut self, body: &MatchBody, result: Reg) -> Option<()> {
        match body {
            MatchBody::Expr(e) => {
                let r = self.lower_expr(e)?;
                self.emit(
                    Instr::Move {
                        dst: result,
                        src: r,
                    },
                    e.span(),
                );
            }
            MatchBody::Block(b) => {
                // A block arm yields `Unit` (no block-as-value in this batch).
                self.lower_block(b)?;
                let u = self.load_const(Const::Unit, b.span)?;
                self.emit(
                    Instr::Move {
                        dst: result,
                        src: u,
                    },
                    b.span,
                );
            }
        }
        Some(())
    }

    /// Emits a refutable test of `pat` against the value in `val` (of type `val_ty`): on a non-match it
    /// jumps (the jump's patch index is pushed to `fail`, to be patched to the next arm); on a match it
    /// binds any binding sub-patterns and falls through. Payload extraction (`GetPayload`) is emitted only
    /// after the variant-tag test, so it never runs on a value of the wrong variant (its runtime guard).
    fn lower_pattern_test(
        &mut self,
        pat: &Pattern,
        val: Reg,
        val_ty: Ty,
        fail: &mut Vec<usize>,
    ) -> Option<()> {
        match pat {
            Pattern::Wildcard { .. } => Some(()),
            Pattern::Ident(ident) => {
                if let Some(tag) = self.model.pattern_variant_tag(ident.id) {
                    let fj = self.emit_tag_test(val, tag, ident.span)?;
                    fail.push(fj);
                    Some(())
                } else if let Some(csym) = self.model.pattern_const(ident.id) {
                    let cval = self.consts.get(csym)?.clone();
                    let k = self.load_const(cval, ident.span)?;
                    let cond = self.emit_value_eq(val_ty, val, k, ident.span)?;
                    fail.push(self.emit_jump_if_false(cond, ident.span));
                    Some(())
                } else {
                    self.bind_pattern_ident(ident, val);
                    Some(())
                }
            }
            Pattern::Variant {
                id,
                subpatterns,
                span,
                ..
            } => {
                let tag = self.model.pattern_variant_tag(*id)?;
                let fj = self.emit_tag_test(val, tag, *span)?;
                fail.push(fj);
                self.lower_variant_subpatterns(val, val_ty, tag, subpatterns, *span, Some(fail))
            }
            Pattern::Int { value, span } => {
                let k = self.load_const(Const::Int(*value), *span)?;
                let cond = self.emit_value_eq(val_ty, val, k, *span)?;
                fail.push(self.emit_jump_if_false(cond, *span));
                Some(())
            }
            Pattern::Bool { value, span } => {
                let k = self.load_const(Const::Bool(*value), *span)?;
                let cond = self.emit_value_eq(val_ty, val, k, *span)?;
                fail.push(self.emit_jump_if_false(cond, *span));
                Some(())
            }
            Pattern::Str { value, span } => {
                let k = self.load_const(Const::Str(value.clone()), *span)?;
                let cond = self.emit_value_eq(val_ty, val, k, *span)?;
                fail.push(self.emit_jump_if_false(cond, *span));
                Some(())
            }
            Pattern::Float { value, span } => {
                let k = self.load_const(Const::Float(FloatBits::from_f64(*value)), *span)?;
                let cond = self.emit_value_eq(val_ty, val, k, *span)?;
                fail.push(self.emit_jump_if_false(cond, *span));
                Some(())
            }
        }
    }

    /// Binds `pat` against `val` **without any test**, for the final (exhaustiveness-guaranteed) arm. Only
    /// binding patterns produce code (`GetPayload` for the payloads they reach); literal / variant-tag
    /// checks are omitted because the value is guaranteed to match.
    fn lower_pattern_bind(&mut self, pat: &Pattern, val: Reg, val_ty: Ty) -> Option<()> {
        match pat {
            Pattern::Wildcard { .. }
            | Pattern::Int { .. }
            | Pattern::Bool { .. }
            | Pattern::Str { .. }
            | Pattern::Float { .. } => Some(()),
            Pattern::Ident(ident) => {
                if self.model.pattern_variant_tag(ident.id).is_some()
                    || self.model.pattern_const(ident.id).is_some()
                {
                    Some(()) // a nullary variant or a constant binds nothing
                } else {
                    self.bind_pattern_ident(ident, val);
                    Some(())
                }
            }
            Pattern::Variant {
                id,
                subpatterns,
                span,
                ..
            } => {
                let tag = self.model.pattern_variant_tag(*id)?;
                self.lower_variant_subpatterns(val, val_ty, tag, subpatterns, *span, None)
            }
        }
    }

    /// Extracts each payload of variant `tag` from `val` into a stable local and recurses into the
    /// sub-pattern. `fail` selects the mode: `Some` → refutable test (sub-patterns may jump to the next
    /// arm); `None` → irrefutable bind (final arm). Called only where `val`'s variant is `tag` (after the
    /// tag test, or guaranteed by exhaustiveness), so `GetPayload`'s runtime variant guard always holds.
    fn lower_variant_subpatterns(
        &mut self,
        val: Reg,
        val_ty: Ty,
        tag: u16,
        subpatterns: &[Pattern],
        span: Span,
        mut fail: Option<&mut Vec<usize>>,
    ) -> Option<()> {
        let Ty::Enum(e) = val_ty else {
            return None;
        };
        let payload_tys = self.model.enum_defs()[e as usize].variants[tag as usize]
            .payloads
            .clone();
        for (i, sp) in subpatterns.iter().enumerate() {
            let pay = self.alloc_local();
            self.emit(
                Instr::GetPayload {
                    dst: pay,
                    src: val,
                    variant: tag,
                    slot: i as u16,
                },
                span,
            );
            match &mut fail {
                Some(f) => self.lower_pattern_test(sp, pay, payload_tys[i], f)?,
                None => self.lower_pattern_bind(sp, pay, payload_tys[i])?,
            }
        }
        Some(())
    }

    /// Binds a binding-pattern identifier to the register already holding its matched value. The value
    /// register is a stable local (the scrutinee local or a payload local), so the binding aliases it; the
    /// binding is immutable, so no copy is needed.
    fn bind_pattern_ident(&mut self, ident: &Ident, val: Reg) {
        if let Some(sym) = self.model.decl_symbol(ident.id) {
            self.reg_of.insert(sym, val);
        }
    }

    /// Emits `GetTag(val) == tag` and a `JumpIfFalse` on mismatch; returns the jump's patch index.
    fn emit_tag_test(&mut self, val: Reg, tag: u16, span: Span) -> Option<usize> {
        let tag_reg = self.alloc_temp();
        self.emit(
            Instr::GetTag {
                dst: tag_reg,
                src: val,
            },
            span,
        );
        let k = self.load_const(Const::Int(i64::from(tag)), span)?;
        let cond = self.alloc_temp();
        self.emit(
            Instr::IntCmp {
                op: CmpOp::Eq,
                dst: cond,
                a: tag_reg,
                b: k,
            },
            span,
        );
        Some(self.emit_jump_if_false(cond, span))
    }

    /// Emits a value-equality test for a primitive `ty`, returning the boolean result register. Literal
    /// and constant patterns only ever have primitive types (checked by sema), so a non-primitive type is
    /// an internal error (`None` → lowering failure).
    fn emit_value_eq(&mut self, ty: Ty, a: Reg, b: Reg, span: Span) -> Option<Reg> {
        let dst = self.alloc_temp();
        let instr = match ty {
            Ty::Int => Instr::IntCmp {
                op: CmpOp::Eq,
                dst,
                a,
                b,
            },
            Ty::Float => Instr::FloatCmp {
                op: CmpOp::Eq,
                dst,
                a,
                b,
            },
            Ty::Bool => Instr::BoolEq {
                ne: false,
                dst,
                a,
                b,
            },
            Ty::Str => Instr::StrEq {
                ne: false,
                dst,
                a,
                b,
            },
            _ => return None,
        };
        self.emit(instr, span);
        Some(dst)
    }

    /// Lowers a record literal to `NewRecord`. Field **values are evaluated in source (left-to-right)
    /// order** — the order the programmer wrote them — and only the *slots* are then arranged into
    /// declaration order so the object layout matches the type definition. (Evaluation order must not
    /// depend on the declaration order; CTO point.) Sema has already checked that every declared field
    /// is present exactly once with the right type.
    fn lower_record_lit(
        &mut self,
        id: pura_ast::NodeId,
        fields: &[pura_ast::FieldInit],
        span: Span,
    ) -> Option<Reg> {
        let Ty::Record(idx) = self.model.expr_type(id)? else {
            return None;
        };
        // (1) Evaluate each field value in SOURCE order, capturing name → register.
        let mut evaluated: Vec<(String, Reg)> = Vec::with_capacity(fields.len());
        for fi in fields {
            let r = self.lower_expr(&fi.value)?;
            evaluated.push((fi.name.name.clone(), r));
        }
        // (2) Arrange the registers into DECLARATION order for the record's slots.
        let decl_order: Vec<String> = self.model.record_defs()[idx as usize]
            .fields
            .iter()
            .map(|(n, _)| n.clone())
            .collect();
        let mut field_regs = Vec::with_capacity(decl_order.len());
        for dname in &decl_order {
            let r = evaluated
                .iter()
                .find(|(n, _)| n == dname)
                .map(|(_, r)| *r)?;
            field_regs.push(r);
        }
        let dst = self.alloc_temp();
        self.emit(
            Instr::NewRecord {
                dst,
                // A record's type-def index equals its canonical `TypeInstanceId` (records are first in
                // the type-def section, one `App(idx, [])` instance each).
                ty: TypeRef::Instance(idx),
                field_regs,
            },
            span,
        );
        Some(dst)
    }

    /// Lowers `target.field = value` with copy-on-write write-back along the field path.
    ///
    /// The new value is evaluated first (source order), then written into the lvalue. For a nested
    /// path `p.a.b = v`, the write propagates upward: `SetField` on each level copies that level
    /// (if shared) and the possibly-new object is written back into its own lvalue, so aliases of
    /// any outer object are left untouched. See [`Self::assign_into_lvalue`].
    fn lower_set_field(&mut self, target: &Expr, value: &Expr, span: Span) -> Option<()> {
        let value_reg = self.lower_expr(value)?;
        self.assign_into_lvalue(target, value_reg, span)
    }

    /// Writes `value_reg` into the lvalue `target`.
    ///
    /// - A leaf `Name` lvalue resolves to the variable's own register, so a redundant self-`Move`
    ///   is skipped; otherwise the value is moved into the variable's register.
    /// - A `Field` lvalue loads its base into a register, `SetField`s the resolved slot (which is
    ///   copy-on-write on that register), then recurses to write the possibly-new base back into
    ///   ITS lvalue. Recursion terminates at the leaf `Name`.
    fn assign_into_lvalue(&mut self, target: &Expr, value_reg: Reg, span: Span) -> Option<()> {
        match target {
            Expr::Name(ident) => {
                let sym = self.model.use_symbol(ident.id)?;
                let dst = *self.reg_of.get(&sym)?;
                if dst != value_reg {
                    self.emit(
                        Instr::Move {
                            dst,
                            src: value_reg,
                        },
                        span,
                    );
                }
                Some(())
            }
            Expr::Field { base, field, .. } => {
                let base_reg = self.lower_expr(base)?;
                let Ty::Record(idx) = self.model.expr_type(base.id())? else {
                    return None;
                };
                let slot = self.model.record_defs()[idx as usize]
                    .fields
                    .iter()
                    .position(|(n, _)| n == &field.name)? as u16;
                self.emit(
                    Instr::SetField {
                        target: base_reg,
                        field_idx: slot,
                        value: value_reg,
                    },
                    span,
                );
                self.assign_into_lvalue(base, base_reg, span)
            }
            _ => None,
        }
    }

    /// Lowers field access to `GetField`, resolving the field name to its declared slot index.
    fn lower_field(&mut self, base: &Expr, field: &Ident, span: Span) -> Option<Reg> {
        let src = self.lower_expr(base)?;
        let Ty::Record(idx) = self.model.expr_type(base.id())? else {
            return None;
        };
        let slot = self.model.record_defs()[idx as usize]
            .fields
            .iter()
            .position(|(n, _)| n == &field.name)?;
        let dst = self.alloc_temp();
        self.emit(
            Instr::GetField {
                dst,
                src,
                field_idx: slot as u16,
            },
            span,
        );
        Some(dst)
    }

    /// Lowers `&&`/`||` with **effective** short-circuit: the right operand is evaluated only on the
    /// path where it is needed, left to right. The result is a `Bool` in `dst`.
    ///
    /// `a && b` = if `a` then `b` else `false`; `a || b` = if `a` then `true` else `b`.
    fn lower_short_circuit(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
    ) -> Option<Reg> {
        let dst = self.alloc_temp();
        let la = self.lower_expr(lhs)?;
        // The branch and the result Moves are synthetic: attribute them to the whole `&&`/`||`
        // expression span.
        let jf = self.emit_jump_if_false(la, span);
        match op {
            BinOp::And => {
                // Fall-through (la true): result = rhs.
                let rb = self.lower_expr(rhs)?;
                self.emit(Instr::Move { dst, src: rb }, span);
                let jend = self.emit_jump(span);
                // jf target (la false): result = false (= la).
                let false_case = self.here();
                self.patch(jf, false_case);
                self.emit(Instr::Move { dst, src: la }, span);
                let end = self.here();
                self.patch(jend, end);
            }
            BinOp::Or => {
                // Fall-through (la true): result = true (= la).
                self.emit(Instr::Move { dst, src: la }, span);
                let jend = self.emit_jump(span);
                // jf target (la false): result = rhs.
                let eval_rhs = self.here();
                self.patch(jf, eval_rhs);
                let rb = self.lower_expr(rhs)?;
                self.emit(Instr::Move { dst, src: rb }, span);
                let end = self.here();
                self.patch(jend, end);
            }
            _ => unreachable!("lower_short_circuit on a non-logical operator"),
        }
        Some(dst)
    }

    /// Lowers a call. Arguments are evaluated left to right into consecutive registers
    /// `[base, base + argc)` (the calling convention); evaluating one argument (including a nested
    /// call) never clobbers an already-filled argument slot, because argument evaluation uses
    /// registers above the argument block. The result is written to `base`. The callee identity
    /// comes from the semantic model (`Func` vs `Native`) — no re-resolution.
    fn lower_call(&mut self, call_id: pura_ast::NodeId, args: &[Expr], span: Span) -> Option<Reg> {
        let callable = self.model.call_target(call_id)?;
        // Controlled limit (not a silent truncation): the calling convention encodes the argument
        // count in a u16. A call exceeding that is reported, failing this function's lowering.
        if args.len() > u16::MAX as usize {
            let diag_span = args.first().map_or(span, Expr::span);
            self.diags.push(Diagnostic::error(
                Category::Semantic,
                codes::LOWERING_FAILED,
                "too many call arguments (exceeds the bytecode argument-count limit)",
                diag_span,
            ));
            return None;
        }
        let argc = args.len() as u32;
        let base = self.temp_top;
        for (i, arg) in args.iter().enumerate() {
            // Argument evaluation uses registers above the [base, base+argc) block, so earlier
            // arguments and nested-call arguments stay intact.
            self.temp_top = base + argc;
            self.bump_max();
            let r = self.lower_expr(arg)?;
            // The argument move is attributed to the argument expression.
            self.emit(
                Instr::Move {
                    dst: Reg(base + i as u32),
                    src: r,
                },
                arg.span(),
            );
        }
        // The result occupies `base` (arguments are consumed by the call).
        self.temp_top = base;
        let dst = self.alloc_temp();
        let instr = match callable {
            Callable::Func(fid) => Instr::Call {
                func: FuncIdx(fid.0),
                base: Reg(base),
                argc: argc as u16,
                dst,
                // Non-generic call: no type arguments (generic calls are a later checkpoint).
                targs: Vec::new(),
            },
            Callable::Native(nid) => Instr::CallNative {
                native: NativeIdx(nid.0),
                base: Reg(base),
                argc: argc as u16,
                dst,
            },
        };
        // The call instruction is attributed to the whole call expression.
        self.emit(instr, span);
        Some(dst)
    }

    fn load_const(&mut self, c: Const, span: Span) -> Option<Reg> {
        let k = self.pool.intern(c);
        let dst = self.alloc_temp();
        self.emit(Instr::LoadConst { dst, k }, span);
        Some(dst)
    }

    fn binary_instr(&self, op: BinOp, lty: Ty, dst: Reg, a: Reg, b: Reg) -> Option<Instr> {
        let instr = match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let nb = num_op(op);
                match lty {
                    Ty::Int => Instr::IntArith { op: nb, dst, a, b },
                    Ty::Float => Instr::FloatArith { op: nb, dst, a, b },
                    _ => return None,
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let c = cmp_op(op);
                match lty {
                    Ty::Int => Instr::IntCmp { op: c, dst, a, b },
                    Ty::Float => Instr::FloatCmp { op: c, dst, a, b },
                    _ => return None,
                }
            }
            BinOp::Eq | BinOp::Ne => {
                let ne = op == BinOp::Ne;
                let cmp = if ne { CmpOp::Ne } else { CmpOp::Eq };
                match lty {
                    Ty::Int => Instr::IntCmp { op: cmp, dst, a, b },
                    Ty::Float => Instr::FloatCmp { op: cmp, dst, a, b },
                    Ty::Bool => Instr::BoolEq { ne, dst, a, b },
                    Ty::Str => Instr::StrEq { ne, dst, a, b },
                    // Composite structural equality (A1.2 / CP6): the fallible, resource-bounded engine.
                    Ty::Record(_) | Ty::Enum(_) => Instr::CompositeEq { ne, dst, a, b },
                    _ => return None,
                }
            }
            BinOp::And | BinOp::Or => return None,
        };
        Some(instr)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pura_bytecode::{FuncIdx, NumBinOp};

    fn lower(src: &str) -> LowerResult {
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "parse errors");
        let model = pura_sema::analyze(&parsed.program).model.expect("valid");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        assert!(!consts.diagnostics.has_errors(), "const-eval errors");
        lower_module(&parsed.program, &model, &consts, "t.pr")
    }

    #[test]
    fn lowers_arithmetic_binding() {
        let r = lower("fn main() { let x = 1 + 2 }");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert_eq!(f.name, "main");
        assert!(f.code.iter().any(|i| matches!(
            i,
            Instr::IntArith {
                op: NumBinOp::Add,
                ..
            }
        )));
        assert!(matches!(f.code.last(), Some(Instr::Return { src: None })));
        // 1 and 2 are interned.
        assert!(r.module.consts.len() >= 2);
    }

    #[test]
    fn unit_equality_lowers_to_a_constant_bool() {
        // `() == ()` lowers end-to-end (no E0026): both operands are evaluated (the two calls to `u`),
        // then the constant result is loaded — there is no Unit comparison opcode.
        let r = lower("fn u() {}\nfn main() { let b = u() == u(); }");
        assert!(
            !r.diagnostics.has_errors(),
            "unexpected: {:?}",
            r.diagnostics
        );
        let main = (0..)
            .map_while(|i| r.module.function(FuncIdx(i)))
            .find(|f| f.name == "main")
            .expect("main");
        // Both operands evaluated: two calls to `u`.
        assert_eq!(
            main.code
                .iter()
                .filter(|i| matches!(i, Instr::Call { .. }))
                .count(),
            2,
            "both Unit operands must be evaluated (side effects preserved): {:?}",
            main.code
        );
        // Result is a loaded constant, not a comparison opcode.
        assert!(
            main.code
                .iter()
                .any(|i| matches!(i, Instr::LoadConst { .. })),
            "Unit `==` loads a constant Bool: {:?}",
            main.code
        );
    }

    #[test]
    fn generic_instance_construction_fails_closed_at_lowering() {
        // Audit (fail-closed lowering): a generic program type-checks at sema but the generics bytecode
        // encoding is a later checkpoint, so lowering MUST fail closed (E0026) — never silently emit a
        // wrong or partial body for an unrepresentable generic type.
        let r =
            lower("record Box<T> { v: T }\nfn f(b: Box<Int>) -> Int { return b.v }\nfn main() {}");
        assert!(
            r.diagnostics
                .semantic_ids()
                .iter()
                .any(|id| id == "semantic:E0026"),
            "a generic instance must fail closed at lowering: {:?}",
            r.diagnostics.semantic_ids()
        );
    }

    #[test]
    fn generic_function_call_fails_closed_at_lowering() {
        // A call to a generic function (even over all-primitive / Unit arguments) is fail-closed at
        // lowering, consistent with E0026 for every generic category — not a silent miscompile.
        let r = lower(
            "fn u() {}\nfn eq<T: Equatable>(a: T, b: T) -> Bool { return a == b }\n\
             fn main() { let r = eq::<Unit>(u(), u()) }",
        );
        assert!(
            r.diagnostics
                .semantic_ids()
                .iter()
                .any(|id| id == "semantic:E0026"),
            "a generic call must fail closed at lowering: {:?}",
            r.diagnostics.semantic_ids()
        );
    }

    #[test]
    fn params_occupy_leading_registers_and_return_value() {
        let r = lower("fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() {}");
        assert!(!r.diagnostics.has_errors());
        let add = r.module.function(FuncIdx(0)).unwrap();
        assert_eq!(add.arity, 2);
        // a=Reg0, b=Reg1 read directly; result returned.
        assert!(add.code.iter().any(|i| matches!(
            i,
            Instr::IntArith {
                a: Reg(0),
                b: Reg(1),
                ..
            }
        )));
        assert!(matches!(
            add.code.last(),
            Some(Instr::Return { src: Some(_) })
        ));
    }

    #[test]
    fn global_const_reference_is_loaded_from_pool() {
        let r = lower("const K = 5\nfn main() { let x = K }");
        assert!(!r.diagnostics.has_errors());
        assert!(r.module.consts.entries().contains(&Const::Int(5)));
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f.code.iter().any(|i| matches!(i, Instr::LoadConst { .. })));
    }

    #[test]
    fn comparison_and_string_equality_select_typed_opcodes() {
        let r = lower(
            "fn main() {\n  let a = 1 < 2\n  let b = \"x\" == \"y\"\n  let c = true == false\n}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f.code.iter().any(|i| matches!(i, Instr::IntCmp { .. })));
        assert!(f.code.iter().any(|i| matches!(i, Instr::StrEq { .. })));
        assert!(f.code.iter().any(|i| matches!(i, Instr::BoolEq { .. })));
    }

    #[test]
    fn var_assignment_moves_into_binding_register() {
        let r = lower("fn main() {\n  var a = 1\n  a = 2\n}");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        // At least two Moves: init and reassignment.
        let moves = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::Move { .. }))
            .count();
        assert!(moves >= 2, "code: {:?}", f.code);
    }

    #[test]
    fn field_assignment_lowers_to_single_setfield_writing_the_binding() {
        // `var p = Point{..}; p.x = 50` — a direct field write is one COW `SetField` on the
        // binding's own register; the leaf write-back is the identity register, so no self-`Move`.
        let r = lower(
            "record Point { x: Int, y: Int }\nfn main() {\n  var p = Point { x: 10, y: 20 }\n  p.x = 50\n}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        let setfields: Vec<_> = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::SetField { .. }))
            .collect();
        assert_eq!(setfields.len(), 1, "code: {:?}", f.code);
        assert!(
            matches!(setfields[0], Instr::SetField { field_idx: 0, .. }),
            "slot of `x` is 0: {:?}",
            setfields[0]
        );
    }

    #[test]
    fn nested_field_assignment_lowers_to_setfield_writeback_chain() {
        // `o.inner.v = 99` propagates copy-on-write upward: load `o.inner` (GetField), `SetField`
        // its `v`, then `SetField` the (possibly new) inner back into `o` — two writes, no stray
        // `Move` of the inner over the outer binding.
        let r = lower(
            "record Inner { v: Int }\nrecord Outer { inner: Inner }\nfn main() {\n  var o = Outer { inner: Inner { v: 1 } }\n  o.inner.v = 99\n}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        let setfields = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::SetField { .. }))
            .count();
        assert_eq!(
            setfields, 2,
            "write-back chain is two SetFields: {:?}",
            f.code
        );
        assert!(
            f.code.iter().any(|i| matches!(i, Instr::GetField { .. })),
            "the inner base is loaded with GetField: {:?}",
            f.code
        );
    }

    #[test]
    fn enum_constructor_lowers_to_newenum_with_variant_tag_and_offset_typedef() {
        // One record + one enum: the enum's type-def index is `record_count + Ty::Enum(idx)` = 1, and the
        // variant tag is the variant's declaration position (Online = 1). The payload reg is passed through.
        let r = lower(
            "record R { x: Int }\nenum Status { Offline, Online(Int) }\nfn main() {\n  let a = Status::Offline\n  let b = Status::Online(7)\n}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        let news: Vec<_> = f
            .code
            .iter()
            .filter_map(|i| match i {
                // v4: NewEnum carries a TypeRef; non-generic construction uses Instance(id), and the
                // instance id equals the enum's type-def index (one App(idx, []) per type def).
                Instr::NewEnum {
                    ty: pura_bytecode::TypeRef::Instance(idx),
                    variant,
                    ..
                } => Some((*idx, *variant)),
                _ => None,
            })
            .collect();
        // Offline → (instance 1, variant 0); Online → (instance 1, variant 1).
        assert_eq!(news, vec![(1, 0), (1, 1)], "code: {:?}", f.code);
        // Two enum type-defs? No — one record then one enum, so the enum is type-def index 1.
        assert!(matches!(
            r.module.type_defs.get(1),
            Some(pura_bytecode::TypeDef::Enum { .. })
        ));
    }

    #[test]
    fn match_lowers_to_tag_test_payload_extract_and_branches() {
        // A two-arm enum match: the first (non-final) arm emits a GetTag + IntCmp + JumpIfFalse; the
        // payload binding arm (final) extracts via GetPayload with no further tag test.
        let r = lower(
            "enum Status { Offline, Online(Int) }\nfn f(s: Status) -> Int {\n  return match s {\n    Offline => 0,\n    Online(n) => n\n  }\n}\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            f.code.iter().any(|i| matches!(i, Instr::GetTag { .. })),
            "a variant arm tests the tag: {:?}",
            f.code
        );
        assert!(
            f.code
                .iter()
                .any(|i| matches!(i, Instr::JumpIfFalse { .. })),
            "a non-final arm branches on mismatch: {:?}",
            f.code
        );
        assert!(
            f.code.iter().any(|i| matches!(i, Instr::GetPayload { .. })),
            "the payload binding is extracted: {:?}",
            f.code
        );
        // The final arm emits no trailing tag test for itself: exactly one GetTag (for the first arm).
        let tags = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::GetTag { .. }))
            .count();
        assert_eq!(tags, 1, "only the non-final arm tests a tag: {:?}", f.code);
    }

    #[test]
    fn composite_equality_lowers_to_compositeeq() {
        // `a == b` / `a != b` on records (or enums) lower to the CompositeEq opcode, carrying `ne`.
        let r = lower(
            "record P { x: Int }\nfn f(a: P, b: P) -> Bool { return a == b }\nfn g(a: P, b: P) -> Bool { return a != b }\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            f.code
                .iter()
                .any(|i| matches!(i, Instr::CompositeEq { ne: false, .. })),
            "`==` → CompositeEq{{ne:false}}: {:?}",
            f.code
        );
        let g = r.module.function(FuncIdx(1)).unwrap();
        assert!(
            g.code
                .iter()
                .any(|i| matches!(i, Instr::CompositeEq { ne: true, .. })),
            "`!=` → CompositeEq{{ne:true}}: {:?}",
            g.code
        );
    }

    #[test]
    fn register_window_counts_locals() {
        let r = lower("fn main() {\n  let a = 1\n  let b = 2\n  let c = 3\n}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f.num_registers >= 3, "at least 3 locals");
    }

    // ---- step 5: control flow + calls ------------------------------------------------

    #[test]
    fn if_else_lowers_with_jumps() {
        // A non-returning if/else: the then-branch falls through, so a skip-else Jump is emitted
        // (when both branches return, that jump is dead and correctly omitted — see
        // `if_else_both_return_has_no_dead_jump`).
        let r = lower("fn main() {\n  var x = 0\n  if true { x = 1 } else { x = 2 }\n}");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f
            .code
            .iter()
            .any(|i| matches!(i, Instr::JumpIfFalse { .. })));
        assert!(f.code.iter().any(|i| matches!(i, Instr::Jump { .. })));
        for t in jump_targets(&f.code) {
            assert!(t < f.code.len(), "resolved target in range");
        }
    }

    #[test]
    fn if_else_both_return_has_no_dead_jump() {
        // When the then-branch returns, the skip-else Jump would be dead and its target would be
        // one-past-the-end; it is correctly omitted, so there is no out-of-range jump.
        let r = lower(
            "fn f(n: Int) -> Int {\n  if n < 0 { return 0 } else { return n }\n}\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            !f.code.iter().any(|i| matches!(i, Instr::Jump { .. })),
            "no dead skip-else jump: {:?}",
            f.code
        );
        for t in jump_targets(&f.code) {
            assert!(t < f.code.len(), "no one-past-the-end target");
        }
    }

    #[test]
    fn while_lowers_with_backedge() {
        let r = lower("fn main() {\n  var n = 3\n  while n > 0 { n = n - 1 }\n}");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        // A back edge: an unconditional Jump to an earlier instruction.
        let jump_back = f
            .code
            .iter()
            .enumerate()
            .any(|(idx, i)| matches!(i, Instr::Jump { target } if (target.0 as usize) < idx));
        assert!(jump_back, "while must emit a back edge: {:?}", f.code);
        assert!(f
            .code
            .iter()
            .any(|i| matches!(i, Instr::JumpIfFalse { .. })));
    }

    #[test]
    fn short_circuit_and_uses_conditional_branch() {
        let r = lower("fn main() { let b = true && false }");
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        // The right operand is evaluated under a conditional branch.
        assert!(f
            .code
            .iter()
            .any(|i| matches!(i, Instr::JumpIfFalse { .. })));
    }

    #[test]
    fn pura_call_resolves_to_funcidx() {
        // `main` (FuncIdx 0) calls `g` (FuncIdx 1) — a forward reference.
        let r = lower("fn main() { g() }\nfn g() {}");
        assert!(!r.diagnostics.has_errors());
        let main = r.module.function(FuncIdx(0)).unwrap();
        assert!(main.code.iter().any(|i| matches!(
            i,
            Instr::Call {
                func: FuncIdx(1),
                argc: 0,
                ..
            }
        )));
    }

    #[test]
    fn native_call_is_distinguished_from_pura_call() {
        let r = lower("fn main() {\n  print(1)\n  g()\n}\nfn g() {}");
        assert!(!r.diagnostics.has_errors());
        let main = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            main.code
                .iter()
                .any(|i| matches!(i, Instr::CallNative { .. })),
            "print"
        );
        assert!(
            main.code.iter().any(|i| matches!(i, Instr::Call { .. })),
            "g"
        );
    }

    #[test]
    fn recursive_call_targets_itself() {
        let r = lower(
            "fn f(n: Int) -> Int {\n  if n < 1 { return 0 }\n  return f(n - 1)\n}\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(f.code.iter().any(|i| matches!(
            i,
            Instr::Call {
                func: FuncIdx(0),
                ..
            }
        )));
    }

    #[test]
    fn nested_call_preserves_argument_slots() {
        // `add(add(1, 2), 3)`: the outer call's first argument slot must survive evaluation of its
        // own nested call (which uses higher registers). Lowering succeeds and emits two Calls.
        let r = lower(
            "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { let x = add(add(1, 2), 3) }",
        );
        assert!(!r.diagnostics.has_errors());
        let main = r.module.function(FuncIdx(1)).unwrap();
        let calls = main
            .code
            .iter()
            .filter(|i| matches!(i, Instr::Call { .. }))
            .count();
        assert_eq!(calls, 2, "two Calls for the nested invocation");
    }

    #[test]
    fn lowering_is_deterministic() {
        let src = "fn main() {\n  var n = 2\n  while n > 0 { n = n - 1 }\n  print(n)\n}";
        let a = lower(src);
        let b = lower(src);
        let fa = a.module.function(FuncIdx(0)).unwrap();
        let fb = b.module.function(FuncIdx(0)).unwrap();
        assert_eq!(fa.code, fb.code, "same input lowers to identical bytecode");
        assert_eq!(fa.num_registers, fb.num_registers);
    }

    #[test]
    fn whole_valid_program_lowers_without_diagnostics() {
        // A program exercising control flow + calls lowers completely (no E0026, no omission).
        let r = lower(
            "fn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() {\n  var i = 0\n  while i < 3 {\n    print(fact(i))\n    i = i + 1\n  }\n}",
        );
        assert!(
            !r.diagnostics.has_errors(),
            "diags: {:?}",
            r.diagnostics.semantic_ids()
        );
        assert_eq!(r.module.functions.len(), 2, "both functions lowered");
    }

    // ---- VP3–VP7 complementary review: structural inspection -------------------------

    fn regs_of(i: &Instr) -> Vec<u32> {
        match *i {
            Instr::LoadConst { dst, .. } => vec![dst.0],
            Instr::Move { dst, src } => vec![dst.0, src.0],
            Instr::IntArith { dst, a, b, .. }
            | Instr::FloatArith { dst, a, b, .. }
            | Instr::IntCmp { dst, a, b, .. }
            | Instr::FloatCmp { dst, a, b, .. }
            | Instr::BoolEq { dst, a, b, .. }
            | Instr::StrEq { dst, a, b, .. } => vec![dst.0, a.0, b.0],
            Instr::NegInt { dst, a } | Instr::NegFloat { dst, a } | Instr::Not { dst, a } => {
                vec![dst.0, a.0]
            }
            Instr::Jump { .. } => vec![],
            Instr::JumpIfFalse { cond, .. } => vec![cond.0],
            Instr::Call {
                base, argc, dst, ..
            }
            | Instr::CallNative {
                base, argc, dst, ..
            } => {
                let mut v = vec![dst.0];
                for k in 0..u32::from(argc) {
                    v.push(base.0 + k);
                }
                v
            }
            Instr::Return { src } => src.map_or_else(Vec::new, |r| vec![r.0]),
            // Composite ops (v3) are not produced by the current lowering (records/enums step); this
            // structural test helper ignores them.
            _ => vec![],
        }
    }

    fn max_reg_used(code: &[Instr]) -> u32 {
        code.iter().flat_map(regs_of).max().unwrap_or(0)
    }

    fn jump_targets(code: &[Instr]) -> Vec<usize> {
        code.iter()
            .filter_map(|i| match i {
                Instr::Jump { target } | Instr::JumpIfFalse { target, .. } => {
                    Some(target.0 as usize)
                }
                _ => None,
            })
            .collect()
    }

    #[test]
    fn num_registers_covers_all_used_registers() {
        for src in [
            "fn main() { let x = 1 + 2 * 3 }",
            "fn f(a: Int, b: Int) -> Int { return a + b }\nfn main() {}",
            "fn main() {\n  var n = 3\n  while n > 0 { n = n - 1 }\n}",
            "fn f(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * f(n - 1)\n}\nfn main() {}",
        ] {
            let r = lower(src);
            assert!(!r.diagnostics.has_errors(), "{src}");
            for f in &r.module.functions {
                if f.code.iter().any(|i| !regs_of(i).is_empty()) {
                    assert!(
                        max_reg_used(&f.code) < f.num_registers,
                        "{}: max used {} must be < num_registers {}",
                        f.name,
                        max_reg_used(&f.code),
                        f.num_registers
                    );
                }
            }
        }
    }

    #[test]
    fn temporaries_do_not_clobber_parameters() {
        let r = lower("fn f(a: Int, b: Int) -> Int { return a + b + 1 }\nfn main() {}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        for i in &f.code {
            if let Instr::IntArith { dst, .. } = i {
                assert!(dst.0 >= 2, "temp dst {} overwrites a parameter", dst.0);
            }
        }
    }

    #[test]
    fn sequential_statements_reuse_temporaries() {
        let r = lower("fn main() {\n  let a = 1 + 2\n  let b = 3 + 4\n  let c = 5 + 6\n}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert!(
            f.num_registers <= 7,
            "temps should be reused, got {}",
            f.num_registers
        );
    }

    #[test]
    fn all_jump_targets_are_in_range() {
        for src in [
            "fn f(n: Int) -> Int { if n < 0 { return 0 } else { return n } }\nfn main() {}",
            "fn f(n: Int) -> Int { if n > 0 { return 1 }\n return 0 }\nfn main() {}",
            "fn main() {\n  var n = 3\n  while n > 0 {\n    if n == 2 { n = n - 1 }\n    n = n - 1\n  }\n}",
            "fn main() { let b = (true && false) || true }",
        ] {
            let r = lower(src);
            assert!(!r.diagnostics.has_errors(), "{src}");
            for f in &r.module.functions {
                for t in jump_targets(&f.code) {
                    assert!(
                        t < f.code.len(),
                        "{}: jump target {} out of range (len {})",
                        f.name,
                        t,
                        f.code.len()
                    );
                }
            }
        }
    }

    #[test]
    fn if_without_else_targets_following_code() {
        let r =
            lower("fn f(n: Int) -> Int {\n  if n > 0 { return 1 }\n  return 0\n}\nfn main() {}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        let (idx, target) = f
            .code
            .iter()
            .enumerate()
            .find_map(|(idx, i)| match i {
                Instr::JumpIfFalse { target, .. } => Some((idx, target.0 as usize)),
                _ => None,
            })
            .unwrap();
        assert!(target > idx && target < f.code.len());
    }

    #[test]
    fn implicit_unit_return_is_appended() {
        let r = lower("fn main() {}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        assert_eq!(f.code.len(), 1);
        assert!(matches!(f.code[0], Instr::Return { src: None }));
    }

    #[test]
    fn early_return_emits_multiple_returns() {
        let r =
            lower("fn f(n: Int) -> Int {\n  if n < 0 { return 0 }\n  return n\n}\nfn main() {}");
        let f = r.module.function(FuncIdx(0)).unwrap();
        let returns = f
            .code
            .iter()
            .filter(|i| matches!(i, Instr::Return { .. }))
            .count();
        assert_eq!(returns, 2);
    }

    #[test]
    fn short_circuit_and_guards_right_operand() {
        let r = lower("fn g() -> Bool { return true }\nfn main() { let b = false && g() }");
        assert!(!r.diagnostics.has_errors());
        let main = r.module.function(FuncIdx(1)).unwrap();
        let call = main
            .code
            .iter()
            .position(|i| matches!(i, Instr::Call { .. }))
            .expect("call to g");
        let guarded = main.code.iter().enumerate().any(|(idx, i)| {
            matches!(i, Instr::JumpIfFalse { target, .. } if idx < call && (target.0 as usize) > call)
        });
        assert!(guarded, "right operand must be guarded: {:?}", main.code);
    }

    #[test]
    fn short_circuit_or_guards_right_operand() {
        let r = lower("fn g() -> Bool { return true }\nfn main() { let b = true || g() }");
        let main = r.module.function(FuncIdx(1)).unwrap();
        let call = main
            .code
            .iter()
            .position(|i| matches!(i, Instr::Call { .. }))
            .expect("call to g");
        let guarded = main.code.iter().enumerate().any(|(idx, i)| {
            matches!(i, Instr::Jump { target } if idx < call && (target.0 as usize) > call)
        });
        assert!(guarded, "right operand must be guarded: {:?}", main.code);
    }

    #[test]
    fn nested_calls_use_disjoint_argument_blocks() {
        let r = lower(
            "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { let x = add(add(1, 2), 3) }",
        );
        let main = r.module.function(FuncIdx(1)).unwrap();
        let calls: Vec<_> = main
            .code
            .iter()
            .filter_map(|i| match i {
                Instr::Call { base, argc, .. } => Some((base.0, u32::from(*argc))),
                _ => None,
            })
            .collect();
        assert_eq!(calls.len(), 2);
        let (inner_base, _) = calls[0];
        let (outer_base, outer_argc) = calls[1];
        assert!(
            inner_base >= outer_base + outer_argc,
            "inner base {inner_base} must be above outer block {outer_base}+{outer_argc}"
        );
    }

    #[test]
    fn funcidx_matches_callee_position() {
        let r = lower("fn main() { h() }\nfn g() {}\nfn h() {}");
        let main = r.module.function(FuncIdx(0)).unwrap();
        let callee = main
            .code
            .iter()
            .find_map(|i| match i {
                Instr::Call { func, .. } => Some(func.0),
                _ => None,
            })
            .unwrap();
        assert_eq!(r.module.functions[callee as usize].name, "h");
    }

    #[test]
    fn indirect_recursion_resolves_both_directions() {
        let r = lower(
            "fn a(n: Int) -> Int {\n  if n < 1 { return 0 }\n  return b(n - 1)\n}\nfn b(n: Int) -> Int { return a(n - 1) }\nfn main() {}",
        );
        assert!(!r.diagnostics.has_errors());
        let fa = r.module.function(FuncIdx(0)).unwrap();
        let fb = r.module.function(FuncIdx(1)).unwrap();
        assert!(fa
            .code
            .iter()
            .any(|i| matches!(i, Instr::Call { func, .. } if func.0 == 1)));
        assert!(fb
            .code
            .iter()
            .any(|i| matches!(i, Instr::Call { func, .. } if func.0 == 0)));
    }

    #[test]
    fn module_wide_determinism() {
        let src = "const K = 7\nfn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() {\n  var i = 0\n  while i < K {\n    print(fact(i))\n    i = i + 1\n  }\n}";
        let a = lower(src);
        let b = lower(src);
        assert!(!a.diagnostics.has_errors());
        assert_eq!(a.module.consts.entries(), b.module.consts.entries());
        assert_eq!(a.module.functions.len(), b.module.functions.len());
        for (fa, fb) in a.module.functions.iter().zip(b.module.functions.iter()) {
            assert_eq!(fa.name, fb.name);
            assert_eq!(fa.code, fb.code);
            assert_eq!(fa.num_registers, fb.num_registers);
        }
    }
}
