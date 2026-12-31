//! Generic code with function values: open function types, function values and closures under type arguments that
//! mention type parameters, `LoadSelf` in generic functions, and the per-instance signature identities execution
//! looks up.

use super::*;

fn param(k: u16) -> TypeExpr {
    TypeExpr::Param(k)
}

fn call(func: u32, base: u32, argc: u16, dst: u32, targs: Vec<TypeExpr>) -> Instr {
    Instr::Call {
        func: FuncIdx(func),
        base: Reg(base),
        argc,
        dst: Reg(dst),
        targs,
    }
}

fn load(dst: u32, k: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(dst),
        k: ConstIdx(k),
    }
}

fn generic(mut f: FunctionChunk, n: usize) -> FunctionChunk {
    f.generic_params = vec![CapabilityBits::empty(); n];
    f
}

/// `id<T>(x: T) -> T { return x }`.
fn id() -> FunctionChunk {
    generic(plain("id", vec![param(0)], param(0), 1, vec![ret(0)]), 1)
}

fn verified_with(m: &BytecodeModule, f: impl FnOnce(&Verified<'_>)) {
    let reg = natives();
    let v = verify(m, &reg).expect("verifies");
    f(&v);
}

fn int_arg() -> ClosedArg {
    ClosedArg::Prim(PrimTy::Int)
}
fn bool_arg() -> ClosedArg {
    ClosedArg::Prim(PrimTy::Bool)
}

#[test]
fn an_indirect_call_through_an_open_function_type_is_typed_by_identity() {
    // ap<T>(f: fn(T) -> T, x: T) -> T { return f(x) }: the argument and the result are the abstract `T`.
    let body = vec![
        Instr::Move {
            dst: Reg(2),
            src: Reg(0),
        },
        Instr::Move {
            dst: Reg(3),
            src: Reg(1),
        },
        call_ind(3, 1, 2),
        ret(3),
    ];
    let ap = generic(
        plain(
            "ap",
            vec![fty(vec![param(0)], param(0)), param(0)],
            param(0),
            4,
            body,
        ),
        1,
    );
    // main: ap::<Int>(inc, 5).
    let main = plain(
        "main",
        vec![],
        unit(),
        2,
        vec![
            make_func(0, 2, vec![]),
            load(1, 0),
            call(1, 0, 2, 0, vec![int()]),
            ret_unit(),
        ],
    );
    let mut m = module(vec![], vec![], vec![main, ap.clone(), inc()]);
    m.consts.intern(Const::Int(5));
    ok(&m);
    // The argument passed through `fn(T) -> T` must be a `T`: an `Int` constant is not, in the shared body.
    let mut bad = ap.clone();
    bad.code[1] = load(3, 0);
    let mut m2 = module(vec![], vec![], vec![m.functions[0].clone(), bad, inc()]);
    m2.consts.intern(Const::Int(5));
    assert!(
        matches!(err(&m2), VerifyError::CallArgTypeMismatch { arg: 0, .. }),
        "{:?}",
        err(&m2)
    );
    // A value of type `T` is not callable.
    let mut nc = ap;
    nc.code[0] = Instr::Move {
        dst: Reg(2),
        src: Reg(1),
    };
    let mut m3 = module(vec![], vec![], vec![m.functions[0].clone(), nc, inc()]);
    m3.consts.intern(Const::Int(5));
    let e = err(&m3);
    assert!(
        matches!(
            e,
            VerifyError::TypeMismatch {
                expected: "function",
                ..
            }
        ),
        "{e:?}"
    );
}

#[test]
fn a_function_value_with_open_type_arguments_has_an_identity_per_executable_instance() {
    // outer<T>() -> fn(T) -> T { return id::<T> }; main calls outer::<Int> and outer::<Bool>. Each executable instance
    // of `outer` makes a value of a different instance of `id`, so both identities exist; no other instance does.
    let outer = generic(
        plain(
            "outer",
            vec![],
            fty(vec![param(0)], param(0)),
            1,
            vec![make_func(0, 2, vec![param(0)]), ret(0)],
        ),
        1,
    );
    let main = plain(
        "main",
        vec![],
        unit(),
        1,
        vec![
            call(1, 0, 0, 0, vec![int()]),
            call(1, 0, 0, 0, vec![boolean()]),
            ret_unit(),
        ],
    );
    let m = module(vec![], vec![], vec![main, outer, id()]);
    verified_with(&m, |v| {
        let si = v.instance_sig(FuncIdx(2), &[int_arg()]).expect("id::<Int>");
        let sb = v
            .instance_sig(FuncIdx(2), &[bool_arg()])
            .expect("id::<Bool>");
        assert_eq!(v.func_type(si), Some((&[ValTy::Int][..], ValTy::Int)));
        assert_eq!(v.func_type(sb), Some((&[ValTy::Bool][..], ValTy::Bool)));
        assert_eq!(
            v.instance_sig(FuncIdx(2), &[ClosedArg::Prim(PrimTy::Str)]),
            None
        );
        // `outer` is never made a value and does not use `LoadSelf`: it has no identity.
        assert_eq!(v.instance_sig(FuncIdx(1), &[int_arg()]), None);
    });
}

#[test]
fn load_self_in_a_generic_function_is_typed_abstractly_and_identified_per_instance() {
    // me<T>(x: T) -> fn(T) -> fn(T) -> T... is not expressible without recursion in the type, so `me` returns its own
    // value as an opaque `fn(T) -> T`-typed... instead: me<T>(x: T) -> T { let s = LoadSelf; return s(x) }.
    let me = generic(
        plain(
            "me",
            vec![param(0)],
            param(0),
            3,
            vec![
                Instr::LoadSelf { dst: Reg(1) },
                Instr::Move {
                    dst: Reg(2),
                    src: Reg(0),
                },
                call_ind(2, 1, 1),
                ret(2),
            ],
        ),
        1,
    );
    let main = plain(
        "main",
        vec![],
        unit(),
        1,
        vec![load(0, 0), call(1, 0, 1, 0, vec![int()]), ret_unit()],
    );
    let mut m = module(vec![], vec![], vec![main, me.clone()]);
    m.consts.intern(Const::Int(1));
    verified_with(&m, |v| {
        let s = v
            .instance_sig(FuncIdx(1), &[int_arg()])
            .expect("the identity of the instance using LoadSelf");
        assert_eq!(v.func_type(s), Some((&[ValTy::Int][..], ValTy::Int)));
        assert_eq!(v.instance_sig(FuncIdx(1), &[bool_arg()]), None);
    });
    // Never instantiated: verified once, abstractly; no identity is interned.
    let m2 = module(
        vec![],
        vec![],
        vec![
            plain("main", vec![], unit(), 1, vec![ret_unit()]),
            me.clone(),
        ],
    );
    verified_with(&m2, |v| {
        assert_eq!(v.instance_sig(FuncIdx(1), &[int_arg()]), None)
    });
    // The active callee has the function's own type over its parameters: passing it a `T` is the only valid call.
    let mut bad = me;
    bad.code[1] = Instr::Move {
        dst: Reg(2),
        src: Reg(1),
    };
    let m3 = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), bad],
    );
    assert!(matches!(err(&m3), VerifyError::CallArgTypeMismatch { .. }));
}

/// body<T>: a closure body capturing one value of type `T` and returning it.
fn capture_body() -> FunctionChunk {
    let mut b = generic(
        plain(
            "body",
            vec![],
            param(0),
            1,
            vec![
                Instr::GetCapture {
                    dst: Reg(0),
                    idx: 0,
                },
                ret(0),
            ],
        ),
        1,
    );
    b.kind = FunctionKind::ClosureBody;
    b.captures = vec![CaptureSlot {
        kind: CaptureKind::Value,
        ty: param(0),
    }];
    b
}

fn make_closure(dst: u32, func: u32, targs: Vec<TypeExpr>, caps: Vec<u32>) -> Instr {
    Instr::MakeClosure {
        dst: Reg(dst),
        func: FuncIdx(func),
        targs,
        caps: caps.into_iter().map(Reg).collect(),
    }
}

#[test]
fn a_generic_closure_body_is_an_executable_instance_per_creation_environment() {
    // outer<T>(x: T) -> fn() -> T { return body::<T>{x} }; main calls outer::<Int>.
    let outer = generic(
        plain(
            "outer",
            vec![param(0)],
            fty(vec![], param(0)),
            2,
            vec![make_closure(1, 2, vec![param(0)], vec![0]), ret(1)],
        ),
        1,
    );
    let main = plain(
        "main",
        vec![],
        unit(),
        1,
        vec![load(0, 0), call(1, 0, 1, 0, vec![int()]), ret_unit()],
    );
    let mut m = module(
        vec![],
        vec![],
        vec![main.clone(), outer.clone(), capture_body()],
    );
    m.consts.intern(Const::Int(1));
    verified_with(&m, |v| {
        let s = v
            .instance_sig(FuncIdx(2), &[int_arg()])
            .expect("Sig(body, Int)");
        assert_eq!(v.func_type(s), Some((&[][..], ValTy::Int)));
    });
    // The capture operand must have the slot's type under the creation's type arguments.
    let mut wrong = outer.clone();
    wrong.code[0] = make_closure(1, 2, vec![int()], vec![0]);
    let mut m2 = module(vec![], vec![], vec![main.clone(), wrong, capture_body()]);
    m2.consts.intern(Const::Int(1));
    assert!(matches!(
        err(&m2),
        VerifyError::ClosureContract {
            what: "capture operand type != capture slot type",
            ..
        }
    ));
    // The creation's type arguments must satisfy the body's bounds, like a call's.
    let mut bounded = capture_body();
    bounded.generic_params = vec![CapabilityBits::HASHABLE];
    let mut m3 = module(vec![], vec![], vec![main, outer, bounded]);
    m3.consts.intern(Const::Int(1));
    assert!(matches!(err(&m3), VerifyError::BoundNotSatisfied { .. }));
}

#[test]
fn closure_creation_edges_join_the_growth_check() {
    // grow<U>() (a closure body) creates grow::<Box<U>>: an unbounded instantiation chain through `MakeClosure`
    // alone, rejected by the growth check before the closure is built — not by an instantiation budget.
    let boxdef = TypeDef::Record {
        name: "Box".into(),
        params: vec![CapabilityBits::empty()],
        fields: vec![("v".into(), param(0))],
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    };
    let mut grow = generic(
        plain(
            "grow",
            vec![],
            unit(),
            1,
            vec![
                make_closure(0, 1, vec![app(0, vec![param(0)])], vec![]),
                ret_unit(),
            ],
        ),
        1,
    );
    grow.kind = FunctionKind::ClosureBody;
    let main = plain(
        "main",
        vec![],
        unit(),
        1,
        vec![make_closure(0, 1, vec![int()], vec![]), ret_unit()],
    );
    let m = module(vec![boxdef], vec![], vec![main, grow]);
    assert!(matches!(
        err(&m),
        VerifyError::ExpandingInstantiation { .. }
    ));
}

#[test]
fn generic_closure_body_instances_count_toward_l6_exactly() {
    // main creates body::<Int>{1} and body::<Bool>{true}: two generic executable instances, nothing else generic.
    let main = plain(
        "main",
        vec![],
        unit(),
        2,
        vec![
            load(0, 0),
            make_closure(1, 1, vec![int()], vec![0]),
            load(0, 1),
            make_closure(1, 1, vec![boolean()], vec![0]),
            ret_unit(),
        ],
    );
    let mut m = module(vec![], vec![], vec![main, capture_body()]);
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Bool(true));
    let lim = |n: u32| VerifyLimits {
        max_function_instantiations: n,
        ..VerifyLimits::default()
    };
    assert_eq!(run(&m, &lim(2)).0, Ok(()));
    assert_eq!(
        run(&m, &lim(1)).0,
        Err(VerifyError::FunctionInstantiationBudget)
    );
}

#[test]
fn symbolic_function_types_are_interned_once_per_scope() {
    // g0<T>(x: T), g1<T>(x: T, f: fn(T) -> T) and g2<T>(x: T, f: fn(T) -> T, h: fn(T) -> T), never called. The first
    // `fn(T) -> T` costs its serialized nodes (L5 3, L10 Func 3 + Param 3 + Param 3 = 9) plus one symbolic node of the
    // function's scope (L5 1 + 2 parameter components = 3; L10 3 + 3 + 3 = 9); the second, structurally equal, costs
    // only its serialized nodes: the symbolic node is shared.
    let g = |n: usize| {
        let mut ps = vec![param(0)];
        ps.extend((0..n).map(|_| fty(vec![param(0)], param(0))));
        let regs = ps.len() as u32;
        generic(plain("g", ps, unit(), regs, vec![ret_unit()]), 1)
    };
    let stats = |n: usize| {
        let m = module(
            vec![],
            vec![],
            vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), g(n)],
        );
        let (r, st) = run(&m, &VerifyLimits::default());
        assert_eq!(r, Ok(()));
        (st.l5, st.l10)
    };
    let (a, b, c) = (stats(0), stats(1), stats(2));
    assert_eq!((b.0 - a.0, b.1 - a.1), (3 + 3, 9 + 9));
    assert_eq!((c.0 - b.0, c.1 - b.1), (3, 9));
}

/// `Bₖ` over a type parameter: `B₀ = T`, `Bₖ₊₁ = fn(Bₖ, Bₖ) -> Bₖ` (a serialized tree of `(3^(k+1) − 1) / 2` nodes).
fn b_open(k: u32) -> TypeExpr {
    let mut t = param(0);
    for _ in 0..k {
        t = fty(vec![t.clone(), t.clone()], t);
    }
    t
}

#[test]
fn a_shared_subterm_function_type_family_is_charged_exactly_at_the_node_limit() {
    // g<T>(f: Bₖ) is never called. Its L5 charge is the serialized tree (s(k) nodes) plus the scope's symbolic nodes,
    // one per distinct structure — `B₁` (1 + 3 parameter leaves) and `B₂ … Bₖ` (1 each, every component a shared
    // node) — so the accounting is exact: accepted with exactly the module's charge, rejected with one node less.
    let k = 9u32;
    let s = (3u64.pow(k + 1) - 1) / 2;
    let m = module(
        vec![],
        vec![],
        vec![
            plain("main", vec![], unit(), 1, vec![ret_unit()]),
            generic(plain("g", vec![b_open(k)], unit(), 1, vec![ret_unit()]), 1),
        ],
    );
    let (r, st) = run(&m, &VerifyLimits::default());
    assert_eq!(r, Ok(()));
    // main's and g's `Unit` returns are 1 node each.
    assert_eq!(st.l5, s + 2 + (4 + u64::from(k - 1)));
    let lim = |n: u64| VerifyLimits {
        max_type_expr_nodes: n,
        ..VerifyLimits::default()
    };
    assert_eq!(run(&m, &lim(st.l5)).0, Ok(()));
    assert_eq!(run(&m, &lim(st.l5 - 1)).0, Err(VerifyError::TypeExprBudget));
}

#[test]
fn a_cell_of_an_open_element_type_is_not_function_free() {
    // In a generic function a cell's element type may be closed (`Int`); a type parameter — or anything mentioning
    // one — may stand for a function type and is rejected, for a `CellNew` and for a cell capture slot alike.
    let cell_fn = |elem: TypeExpr| {
        let mut g = generic(
            plain(
                "g",
                vec![elem.clone()],
                unit(),
                2,
                vec![
                    Instr::CellNew {
                        dst: Reg(1),
                        src: Reg(0),
                        ty: TypeRef::Open(0),
                    },
                    ret_unit(),
                ],
            ),
            1,
        );
        g.type_exprs = vec![elem];
        module(
            vec![TypeDef::Record {
                name: "Box".into(),
                params: vec![CapabilityBits::empty()],
                fields: vec![("v".into(), param(0))],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            }],
            vec![],
            vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), g],
        )
    };
    // A closed element type is function-free in a generic function too.
    ok(&cell_fn(int()));
    for elem in [
        param(0),
        app(0, vec![param(0)]),
        fty(vec![param(0)], param(0)),
    ] {
        assert!(
            matches!(
                err(&cell_fn(elem.clone())),
                VerifyError::CellNotFunctionFree { pc: 0, .. }
            ),
            "{elem:?}"
        );
    }
    let mut body = generic(closure_body(vec![]), 1);
    body.captures = vec![CaptureSlot {
        kind: CaptureKind::Cell,
        ty: param(0),
    }];
    let m = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), body],
    );
    assert!(matches!(
        err(&m),
        VerifyError::CellSlotNotFunctionFree { slot: 0, .. }
    ));
}

#[test]
fn an_open_function_type_provides_equality_and_printing_only() {
    // eq<T>(f: fn(T) -> T, g: fn(T) -> T) -> Bool { return f == g }: function types are Equatable; ordering them is
    // rejected (not Comparable), whatever their components.
    let f = |instr: Instr| {
        generic(
            plain(
                "eq",
                vec![fty(vec![param(0)], param(0)), fty(vec![param(0)], param(0))],
                boolean(),
                3,
                vec![instr, ret(2)],
            ),
            1,
        )
    };
    let main = || plain("main", vec![], unit(), 1, vec![ret_unit()]);
    ok(&module(
        vec![],
        vec![],
        vec![
            main(),
            f(Instr::ValueEq {
                ne: false,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            }),
        ],
    ));
    let e = err(&module(
        vec![],
        vec![],
        vec![
            main(),
            f(Instr::ValueCmp {
                op: CmpOp::Lt,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            }),
        ],
    ));
    assert!(
        matches!(e, VerifyError::CapabilityNotAvailable { what: "ValueCmp" }),
        "{e:?}"
    );
}

#[test]
fn a_closed_function_type_has_one_representation_in_a_generic_scope() {
    // g<T>(f: fn(Int) -> Int) passes `f` — and a value of `inc` made in its body — to the non-generic
    // apply(f: fn(Int) -> Int). A closed function type is the frozen entry in a generic scope too, so both arguments
    // have exactly the parameter's type.
    let apply = plain(
        "apply",
        vec![fty(vec![int()], int()), int()],
        int(),
        2,
        vec![call_ind(1, 1, 0), ret(1)],
    );
    let g = generic(
        plain(
            "g",
            vec![fty(vec![int()], int())],
            unit(),
            3,
            vec![
                Instr::Move {
                    dst: Reg(1),
                    src: Reg(0),
                },
                load(2, 0),
                call(1, 1, 2, 1, vec![]),
                make_func(1, 3, vec![]),
                load(2, 0),
                call(1, 1, 2, 1, vec![]),
                ret_unit(),
            ],
        ),
        1,
    );
    let mut m = module(
        vec![],
        vec![],
        vec![
            plain("main", vec![], unit(), 1, vec![ret_unit()]),
            apply,
            g,
            inc(),
        ],
    );
    m.consts.intern(Const::Int(1));
    assert_eq!(run(&m, &VerifyLimits::default()).0, Ok(()));
}
