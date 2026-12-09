//! Finished syntax-tree lists hold no spare capacity: lists are built by pushing, and the tree is kept for the whole
//! compilation, so spare capacity would be retained memory proportional to the program.
//!
//! The check is exact (capacity equal to length): `Vec::shrink_to_fit` makes it so with the global allocator this
//! workspace uses, although the standard library only promises a capacity "as close as possible" to the length. If a
//! toolchain ever keeps more, this test fails and says which list.

use super::*;
use pura_ast::{ElseBranch, FnTypeRef, ImportKind, MatchBody};

fn exact<T>(what: &str, v: &[T], cap: usize) {
    assert_eq!(
        cap,
        v.len(),
        "{what}: capacity {cap} for {} elements",
        v.len()
    );
}

fn check_type(t: &TypeRef) {
    exact("type arguments", &t.args, t.args.capacity());
    t.args.iter().for_each(check_type);
    if let Some(f) = &t.func {
        let FnTypeRef { params, ret } = &**f;
        exact("function type parameters", params, params.capacity());
        params.iter().for_each(check_type);
        check_type(ret);
    }
}

fn check_block(b: &Block) {
    exact("statements", &b.stmts, b.stmts.capacity());
    b.stmts.iter().for_each(check_stmt);
}

fn check_stmt(s: &Stmt) {
    match s {
        Stmt::Binding { ty, init, .. } => {
            ty.iter().for_each(check_type);
            check_expr(init);
        }
        Stmt::Return { value, .. } => value.iter().for_each(check_expr),
        Stmt::Expr(e) => check_expr(e),
        Stmt::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            check_expr(cond);
            check_block(then_block);
            match else_branch.as_deref() {
                Some(ElseBranch::Block(b)) => check_block(b),
                Some(ElseBranch::If(s)) => check_stmt(s),
                None => {}
            }
        }
        Stmt::While { cond, body, .. } => {
            check_expr(cond);
            check_block(body);
        }
        _ => {}
    }
}

fn check_pattern(p: &Pattern) {
    if let Pattern::Variant { subpatterns, .. } = p {
        exact("subpatterns", subpatterns, subpatterns.capacity());
        subpatterns.iter().for_each(check_pattern);
    }
}

fn check_expr(e: &Expr) {
    match e {
        Expr::Call {
            type_args, args, ..
        } => {
            exact("call type arguments", type_args, type_args.capacity());
            exact("call arguments", args, args.capacity());
            args.iter().for_each(check_expr);
        }
        Expr::EnumCtor {
            type_args, args, ..
        } => {
            exact(
                "constructor type arguments",
                type_args,
                type_args.capacity(),
            );
            exact("constructor arguments", args, args.capacity());
            args.iter().for_each(check_expr);
        }
        Expr::RecordLit { fields, .. } => {
            exact("field initializers", fields, fields.capacity());
            fields.iter().for_each(|f| check_expr(&f.value));
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            check_expr(scrutinee);
            exact("match arms", arms, arms.capacity());
            for a in arms {
                check_pattern(&a.pattern);
                match &a.body {
                    MatchBody::Expr(e) => check_expr(e),
                    MatchBody::Block(b) => check_block(b),
                }
            }
        }
        Expr::Apply { callee, args, .. } => {
            check_expr(callee);
            exact("applied arguments", args, args.capacity());
            args.iter().for_each(check_expr);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_expr(lhs);
            check_expr(rhs);
        }
        Expr::Closure(c) => {
            exact("closure parameters", &c.params, c.params.capacity());
            c.params.iter().for_each(|p| check_type(&p.ty));
            check_block(&c.body);
        }
        _ => {}
    }
}

#[test]
fn finished_syntax_lists_hold_no_spare_capacity() {
    let src = "from geo.shapes import Point, area as a,\n\
               record R<T> { x: T }\n\
               enum E { A(Int), B }\n\
               fn pick<T: Eq>(x: E, f: fn(Int) -> Int, r: R<Int>) -> Int {\n\
                   let y: Int = f(1)\n\
                   if y > 0 {\n\
                       return y\n\
                   } else {\n\
                       print(add(y, 1))\n\
                   }\n\
                   while false {\n\
                       print(1)\n\
                   }\n\
                   let g = fn(k: Int) -> Int { return k }\n\
                   let z = g(2)\n\
                   let s = R { x: 1 }\n\
                   let e = E::A(3)\n\
                   return match x {\n\
                       A(n) => n,\n\
                       B => 2,\n\
                   }\n\
               }\n";
    let (_, parsed) = parse_source("t.pr", src);
    assert!(
        !parsed.diagnostics.has_errors(),
        "{:?}",
        parsed.diagnostics.semantic_ids()
    );
    let p = &parsed.program;
    exact("imports", &p.imports, p.imports.capacity());
    exact("items", &p.items, p.items.capacity());
    let mut seen = 0;
    for i in &p.imports {
        let segments = &i.path.segments;
        exact("module path segments", segments, segments.capacity());
        if let ImportKind::Selective(items) = &i.kind {
            exact("imported names", items, items.capacity());
            seen += 1;
        }
    }
    for item in &p.items {
        match item {
            Item::Record(r) => {
                exact(
                    "record type parameters",
                    &r.generic_params,
                    r.generic_params.capacity(),
                );
                exact("record fields", &r.fields, r.fields.capacity());
                r.fields.iter().for_each(|f| check_type(&f.ty));
                seen += 1;
            }
            Item::Enum(e) => {
                exact("variants", &e.variants, e.variants.capacity());
                for v in &e.variants {
                    exact("variant payloads", &v.payloads, v.payloads.capacity());
                }
                seen += 1;
            }
            Item::Func(f) => {
                exact(
                    "type parameters",
                    &f.generic_params,
                    f.generic_params.capacity(),
                );
                for g in &f.generic_params {
                    exact("bounds", &g.bounds, g.bounds.capacity());
                }
                exact("parameters", &f.params, f.params.capacity());
                f.params.iter().for_each(|p| check_type(&p.ty));
                f.ret.iter().for_each(check_type);
                check_block(&f.body);
                seen += 1;
            }
            Item::Const(_) => {}
        }
    }
    assert_eq!(seen, 4, "every list-bearing form of the sample was checked");
}
