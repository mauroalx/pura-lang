//! Runtime tests for generic (bytecode v4) execution: per-activation type environments, lookup-only
//! resolution against the verified frozen universe, `ValueEq`/`ValueCmp`, and the L13 / global-step
//! accounting. Every module is hand-built, verified, then executed; expected values and work counts are
//! derived by hand from the semantics and the documented accounting units (the derivation sits next to each
//! assertion).

use std::io::Write;

use pura_bytecode::{
    verify, BytecodeModule, CapabilityBits, ClosedArg, CmpOp, CodeOffset, Const, ConstIdx,
    EnumVariant, FloatBits, FuncIdx, FunctionChunk, InstanceEntry, Instr, NativeIdx, NumBinOp,
    PrimTy, Reg, TypeDef, TypeExpr, TypeRef, TypeResolver, ValTy, Verified,
};

use crate::error::VmError;
use crate::exec::{resolve_arg, ResolveMeter};
use crate::limits::Limits;
use crate::native::NativeHost;
use crate::value::Value;

// ---- builders --------------------------------------------------------------------------------

const NONE: CapabilityBits = CapabilityBits(0);
const EQ: CapabilityBits = CapabilityBits::EQUATABLE;
const CMP: CapabilityBits = CapabilityBits::COMPARABLE;
const PRINT: CapabilityBits = CapabilityBits::PRINTABLE;

fn p(k: u16) -> TypeExpr {
    TypeExpr::Param(k)
}
fn prim(t: PrimTy) -> TypeExpr {
    TypeExpr::Prim(t)
}
fn app(base: u32, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::App { base, args }
}

/// `Box<T>{v: T}` (definition 0 in every module below).
fn box_def() -> TypeDef {
    TypeDef::Record {
        name: "Box".into(),
        params: vec![NONE],
        fields: vec![("v".into(), p(0))],
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    }
}

fn func(
    name: &str,
    gp: Vec<CapabilityBits>,
    params: Vec<TypeExpr>,
    ret: TypeExpr,
    nreg: u32,
    code: Vec<Instr>,
) -> FunctionChunk {
    FunctionChunk {
        name: name.into(),
        arity: params.len() as u16,
        num_registers: nreg,
        kind: pura_bytecode::FunctionKind::Plain,
        generic_params: gp,
        params_ty: params,
        ret_ty: ret,
        type_exprs: Vec::new(),
        captures: Vec::new(),
        code,
    }
}

fn call(f: u32, base: u32, argc: u16, dst: u32, targs: Vec<TypeExpr>) -> Instr {
    Instr::Call {
        func: FuncIdx(f),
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
fn ret(r: u32) -> Instr {
    Instr::Return { src: Some(Reg(r)) }
}

/// `mk<T>(x: T) -> Box<T> { r1 := Box<T>{x}; return r1 }` — one open construction.
fn mk_fn() -> FunctionChunk {
    let mut f = func(
        "mk",
        vec![NONE],
        vec![p(0)],
        app(0, vec![p(0)]),
        2,
        vec![
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            },
            ret(1),
        ],
    );
    f.type_exprs = vec![app(0, vec![p(0)])];
    f
}

/// `id<T>(x: T) -> T { return x }`.
fn id_fn() -> FunctionChunk {
    func("id", vec![NONE], vec![p(0)], p(0), 1, vec![ret(0)])
}

fn module(defs: Vec<TypeDef>, funcs: Vec<FunctionChunk>, consts: Vec<Const>) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.type_defs = defs;
    m.functions = funcs;
    for c in consts {
        m.consts.intern(c);
    }
    m
}

/// Verify against the standard host registry, then execute function `entry` with `args`.
fn exec_with(
    m: &BytecodeModule,
    entry: u32,
    args: &[Value],
    limits: &Limits,
) -> (Result<Value, VmError>, String) {
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp1 = crate::test_imported(m, &reg);
    let v = verify(&__imp1, &reg).expect("the module verifies");
    let mut out: Vec<u8> = Vec::new();
    // A heap-valued result is inspected before teardown (only inline values are exported from a run); these tests
    // check success, failure and charges, so a heap result is reported as `Unit` here (test seam only).
    let r = crate::exec::test_hooks::capture(
        || crate::exec::execute_value(&v, &host, FuncIdx(entry), args, &mut out, limits),
        |v, _| v.inline_copy().unwrap_or(Value::Unit),
    );
    out.flush().ok();
    (r, String::from_utf8(out).expect("utf-8 output"))
}

fn exec(m: &BytecodeModule, entry: u32) -> Result<Value, VmError> {
    exec_with(m, entry, &[], &Limits::default()).0
}

/// The frozen-universe id of `base<args…>` for a module verified with the standard registry.
fn id_of(m: &BytecodeModule, base: u32, args: Vec<ClosedArg>) -> u32 {
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp2 = crate::test_imported(m, &reg);
    let v: Verified = verify(&__imp2, &reg).expect("the module verifies");
    v.type_resolver()
        .lookup(&pura_bytecode::ClosedEntry::Instance(InstanceEntry {
            base,
            args,
        }))
        .expect("instance present in the frozen universe")
}

/// The type identity and inline field 0 of the composite the run returns (inspected before teardown: only inline
/// values leave a run).
fn composite_of(m: &BytecodeModule, entry: u32) -> (u32, Value) {
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp3 = crate::test_imported(m, &reg);
    let v = verify(&__imp3, &reg).expect("the module verifies");
    crate::exec::test_hooks::capture(
        || {
            crate::exec::execute_value(
                &v,
                &host,
                FuncIdx(entry),
                &[],
                &mut std::io::sink(),
                &Limits::default(),
            )
        },
        |v, st| {
            let (ti, _, fields) = v.as_composite(&st.heap).expect("a composite");
            (ti, fields[0].inline_copy().expect("an inline field"))
        },
    )
    .expect("runs")
}

// ---- generic calls, environments, identity ---------------------------------------------------

#[test]
fn generic_functions_run_at_primitive_and_composite_instantiations() {
    // f0 id<T>; f1 mk<T>; f2 t_int() -> Int { id::<Int>(7) }; f3 t_box() -> Box<Int> { id::<Box<Int>>(mk::<Int>(7)) }.
    let t_int = func(
        "t_int",
        vec![],
        vec![],
        prim(PrimTy::Int),
        2,
        vec![
            load(0, 0),
            call(0, 0, 1, 1, vec![prim(PrimTy::Int)]),
            ret(1),
        ],
    );
    let t_box = func(
        "t_box",
        vec![],
        vec![],
        app(0, vec![prim(PrimTy::Int)]),
        3,
        vec![
            load(0, 0),
            call(1, 0, 1, 1, vec![prim(PrimTy::Int)]),
            call(0, 1, 1, 2, vec![app(0, vec![prim(PrimTy::Int)])]),
            ret(2),
        ],
    );
    let m = module(
        vec![box_def()],
        vec![id_fn(), mk_fn(), t_int, t_box],
        vec![Const::Int(7)],
    );
    assert_eq!(exec(&m, 2), Ok(Value::Int(7)));
    let box_int = id_of(&m, 0, vec![ClosedArg::Prim(PrimTy::Int)]);
    assert_eq!(composite_of(&m, 3), (box_int, Value::Int(7)));
}

#[test]
fn activation_environments_are_isolated_across_nested_calls() {
    // outer<T>(x: T) -> Box<T> { b := Box<T>{x}; inner::<Box<T>>(b); r := Box<T>{x}; return r }. The nested
    // activation runs with T' = Box<Int>; after it returns, outer's second construction must still resolve
    // Box<T> under outer's own environment (T = Int) — a leaked environment would build Box<Box<Int>> and
    // fail outer's return check.
    let inner = func("inner", vec![NONE], vec![p(0)], p(0), 1, vec![ret(0)]);
    let mut outer = func(
        "outer",
        vec![NONE],
        vec![p(0)],
        app(0, vec![p(0)]),
        4,
        vec![
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            },
            call(0, 1, 1, 2, vec![app(0, vec![p(0)])]),
            Instr::NewRecord {
                dst: Reg(3),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            },
            ret(3),
        ],
    );
    outer.type_exprs = vec![app(0, vec![p(0)])];
    let entry = func(
        "entry",
        vec![],
        vec![],
        app(0, vec![prim(PrimTy::Int)]),
        2,
        vec![
            load(0, 0),
            call(1, 0, 1, 1, vec![prim(PrimTy::Int)]),
            ret(1),
        ],
    );
    let m = module(
        vec![box_def()],
        vec![inner, outer, entry],
        vec![Const::Int(7)],
    );
    assert_eq!(
        composite_of(&m, 2),
        (
            id_of(&m, 0, vec![ClosedArg::Prim(PrimTy::Int)]),
            Value::Int(7)
        )
    );
}

#[test]
fn recursive_generic_activations_keep_their_own_environment() {
    // rec<T>(x: T, n: Int) -> Box<T>: if n == 0 return Box<T>{x}; otherwise run other::<Bool>(true) (which
    // builds a Box<Bool>), recurse rec::<T>(x, n-1), then build and return Box<T>{x}. Three recursion levels
    // interleaved with another instantiation; every level's construction must use its own T = Int.
    let mut other = func(
        "other",
        vec![NONE],
        vec![p(0)],
        app(0, vec![p(0)]),
        2,
        vec![
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            },
            ret(1),
        ],
    );
    other.type_exprs = vec![app(0, vec![p(0)])];
    let mut rec = func(
        "rec",
        vec![NONE],
        vec![p(0), prim(PrimTy::Int)],
        app(0, vec![p(0)]),
        13,
        vec![
            load(2, 0), // 0: r2 := 0
            Instr::IntCmp {
                op: CmpOp::Eq,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            }, // 1
            Instr::JumpIfFalse {
                cond: Reg(3),
                target: CodeOffset(5),
            }, // 2
            Instr::NewRecord {
                dst: Reg(4),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            }, // 3
            ret(4),     // 4
            load(5, 1), // 5: r5 := true
            call(0, 5, 1, 6, vec![prim(PrimTy::Bool)]), // 6: other::<Bool>(true)
            load(7, 2), // 7: r7 := 1
            Instr::IntArith {
                op: NumBinOp::Sub,
                dst: Reg(8),
                a: Reg(1),
                b: Reg(7),
            }, // 8
            Instr::Move {
                dst: Reg(9),
                src: Reg(0),
            }, // 9
            Instr::Move {
                dst: Reg(10),
                src: Reg(8),
            }, // 10
            call(1, 9, 2, 11, vec![p(0)]), // 11: rec::<T>(x, n - 1)
            Instr::NewRecord {
                dst: Reg(12),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            }, // 12
            ret(12),    // 13
        ],
    );
    rec.type_exprs = vec![app(0, vec![p(0)])];
    let entry = func(
        "entry",
        vec![],
        vec![],
        app(0, vec![prim(PrimTy::Int)]),
        3,
        vec![
            load(0, 3),
            load(1, 4),
            call(1, 0, 2, 2, vec![prim(PrimTy::Int)]),
            ret(2),
        ],
    );
    let m = module(
        vec![box_def()],
        vec![other, rec, entry],
        vec![
            Const::Int(0),
            Const::Bool(true),
            Const::Int(1),
            Const::Int(7),
            Const::Int(3),
        ],
    );
    assert_eq!(
        composite_of(&m, 2),
        (
            id_of(&m, 0, vec![ClosedArg::Prim(PrimTy::Int)]),
            Value::Int(7)
        )
    );
}

/// `Wrapper<T>{w: Box<T>}` is definition 1; only `Wrapper<Int>` is serialized, so `Box<Int>` is generated by
/// the verifier's closure. `build() -> Bool` builds `Box<Int>` at runtime through `mk::<Int>`, wraps it, reads
/// it back, and compares it with a second `mk::<Int>(7)` result.
fn identity_module() -> BytecodeModule {
    let wrapper = TypeDef::Record {
        name: "Wrapper".into(),
        params: vec![NONE],
        fields: vec![("w".into(), app(0, vec![p(0)]))],
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    };
    let build = func(
        "build",
        vec![],
        vec![],
        prim(PrimTy::Bool),
        6,
        vec![
            load(0, 0),
            call(0, 0, 1, 1, vec![prim(PrimTy::Int)]),
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(1)],
            },
            Instr::GetField {
                dst: Reg(3),
                src: Reg(2),
                field_idx: 0,
            },
            // v7: the first call invalidated its argument window r0, and a second window at r0 would invalidate r3
            // (needed below); the second call's window is r4, above every value that must survive it.
            load(4, 0),
            call(0, 4, 1, 4, vec![prim(PrimTy::Int)]),
            Instr::ValueEq {
                ne: false,
                dst: Reg(5),
                a: Reg(3),
                b: Reg(4),
            },
            ret(5),
        ],
    );
    let mut m = module(
        vec![box_def(), wrapper],
        vec![mk_fn(), build],
        vec![Const::Int(7)],
    );
    m.closed = (vec![InstanceEntry {
        base: 1,
        args: vec![ClosedArg::Prim(PrimTy::Int)],
    }])
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    m
}

#[test]
fn serialized_and_generated_instances_share_one_identity() {
    let m = identity_module();
    // Box<Int> is generated (id 1, after the serialized Wrapper<Int> at id 0).
    assert_eq!(id_of(&m, 0, vec![ClosedArg::Prim(PrimTy::Int)]), 1);
    assert_eq!(exec(&m, 1), Ok(Value::Bool(true)));
    // When Box<Int> is serialized instead, runtime resolution returns that serialized id.
    let mut ser = module(
        vec![box_def()],
        vec![
            mk_fn(),
            func(
                "e",
                vec![],
                vec![],
                app(0, vec![prim(PrimTy::Int)]),
                2,
                vec![
                    load(0, 0),
                    call(0, 0, 1, 1, vec![prim(PrimTy::Int)]),
                    ret(1),
                ],
            ),
        ],
        vec![Const::Int(7)],
    );
    ser.closed = (vec![InstanceEntry {
        base: 0,
        args: vec![ClosedArg::Prim(PrimTy::Int)],
    }])
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    assert_eq!(composite_of(&ser, 1).0, 0);
}

#[test]
fn printing_a_generated_instance_uses_the_frozen_universe() {
    // print(mk::<Int>(5)): the value's type id names a generated instance, which the formatter must find.
    let entry = func(
        "entry",
        vec![],
        vec![],
        prim(PrimTy::Unit),
        3,
        vec![
            load(0, 0),
            call(0, 0, 1, 1, vec![prim(PrimTy::Int)]),
            Instr::CallNative {
                native: NativeIdx(0),
                base: Reg(1),
                argc: 1,
                dst: Reg(2),
            },
            Instr::Return { src: None },
        ],
    );
    let m = module(vec![box_def()], vec![mk_fn(), entry], vec![Const::Int(5)]);
    let (r, out) = exec_with(&m, 1, &[], &Limits::default());
    assert_eq!(r, Ok(Value::Unit));
    assert_eq!(out, "Box { v: 5 }\n");
}

#[test]
fn printing_through_a_printable_type_parameter() {
    // pr<T: Printable>(x: T) { print(x) } at Int and at Box<Int>.
    let pr = func(
        "pr",
        vec![PRINT],
        vec![p(0)],
        prim(PrimTy::Unit),
        2,
        vec![
            Instr::CallNative {
                native: NativeIdx(0),
                base: Reg(0),
                argc: 1,
                dst: Reg(1),
            },
            Instr::Return { src: None },
        ],
    );
    let entry = func(
        "entry",
        vec![],
        vec![],
        prim(PrimTy::Unit),
        3,
        vec![
            // v7: the first call invalidated its argument window r0; reload it for the second. The third call's argument
            // is the second's result (r1), valid after its call.
            load(0, 0),
            call(1, 0, 1, 1, vec![prim(PrimTy::Int)]),
            load(0, 0),
            call(0, 0, 1, 1, vec![prim(PrimTy::Int)]),
            call(1, 1, 1, 2, vec![app(0, vec![prim(PrimTy::Int)])]),
            Instr::Return { src: None },
        ],
    );
    let m = module(
        vec![box_def()],
        vec![mk_fn(), pr, entry],
        vec![Const::Int(7)],
    );
    let (r, out) = exec_with(&m, 2, &[], &Limits::default());
    assert_eq!(r, Ok(Value::Unit));
    assert_eq!(out, "7\nBox { v: 7 }\n");
}

#[test]
fn generic_enum_construction_and_match() {
    // Opt<T> = None() | Some(T) (definition 1). some<T>(x) -> Opt<T>; none<T>() -> Opt<T>;
    // unwrap_or<T>(o: Opt<T>, d: T) -> T { match o { Some(v) => v, _ => d } }.
    let opt = TypeDef::Enum {
        name: "Opt".into(),
        params: vec![NONE],
        variants: vec![
            EnumVariant {
                name: "None".into(),
                payloads: vec![],
            },
            EnumVariant {
                name: "Some".into(),
                payloads: vec![p(0)],
            },
        ],
        intrinsic: None,
    };
    let opt_t = app(1, vec![p(0)]);
    let mut some = func(
        "some",
        vec![NONE],
        vec![p(0)],
        opt_t.clone(),
        2,
        vec![
            Instr::NewEnum {
                dst: Reg(1),
                ty: TypeRef::Open(0),
                variant: 1,
                arg_regs: vec![Reg(0)],
            },
            ret(1),
        ],
    );
    some.type_exprs = vec![opt_t.clone()];
    let mut none = func(
        "none",
        vec![NONE],
        vec![],
        opt_t.clone(),
        1,
        vec![
            Instr::NewEnum {
                dst: Reg(0),
                ty: TypeRef::Open(0),
                variant: 0,
                arg_regs: vec![],
            },
            ret(0),
        ],
    );
    none.type_exprs = vec![opt_t.clone()];
    let unwrap_or = func(
        "unwrap_or",
        vec![NONE],
        vec![opt_t, p(0)],
        p(0),
        3,
        vec![
            Instr::MatchDispatch {
                scrutinee: Reg(0),
                arms: vec![(1, CodeOffset(1))],
                default: CodeOffset(3),
            },
            Instr::GetPayload {
                dst: Reg(2),
                src: Reg(0),
                variant: 1,
                slot: 0,
            },
            ret(2),
            ret(1),
        ],
    );
    let int = prim(PrimTy::Int);
    let with_some = func(
        "with_some",
        vec![],
        vec![],
        int.clone(),
        4,
        vec![
            load(0, 0),
            call(0, 0, 1, 1, vec![int.clone()]),
            load(2, 1),
            call(2, 1, 2, 3, vec![int.clone()]),
            ret(3),
        ],
    );
    let with_none = func(
        "with_none",
        vec![],
        vec![],
        int.clone(),
        4,
        vec![
            call(1, 0, 0, 1, vec![int.clone()]),
            load(2, 1),
            call(2, 1, 2, 3, vec![int]),
            ret(3),
        ],
    );
    let m = module(
        vec![box_def(), opt],
        vec![some, none, unwrap_or, with_some, with_none],
        vec![Const::Int(7), Const::Int(9)],
    );
    assert_eq!(exec(&m, 3), Ok(Value::Int(7)));
    assert_eq!(exec(&m, 4), Ok(Value::Int(9)));
}

// ---- ValueEq / ValueCmp semantics ----------------------------------------------------------------

/// `eq<T: Equatable>(a, b) -> Bool { a == b }` (f0, with `ne` selecting `!=`) and an entry that loads two
/// constants and calls `eq::<t>` (f1), or applies `ValueEq` directly (f2).
fn value_eq_module(t: PrimTy, a: Const, b: Const, ne: bool) -> BytecodeModule {
    // The pool deduplicates equal constants, so load the indices it returns.
    let mut pool = pura_bytecode::ConstPool::new();
    let (ka, kb) = (pool.intern(a).0, pool.intern(b).0);
    let op = Instr::ValueEq {
        ne,
        dst: Reg(2),
        a: Reg(0),
        b: Reg(1),
    };
    let eq = func(
        "eq",
        vec![EQ],
        vec![p(0), p(0)],
        prim(PrimTy::Bool),
        3,
        vec![op.clone(), ret(2)],
    );
    let via_generic = func(
        "via_generic",
        vec![],
        vec![],
        prim(PrimTy::Bool),
        3,
        vec![
            load(0, ka),
            load(1, kb),
            call(0, 0, 2, 2, vec![prim(t)]),
            ret(2),
        ],
    );
    let direct = func(
        "direct",
        vec![],
        vec![],
        prim(PrimTy::Bool),
        3,
        vec![load(0, ka), load(1, kb), op, ret(2)],
    );
    let mut m = module(vec![], vec![eq, via_generic, direct], vec![]);
    // Intern positionally (the pool deduplicates equal constants, which would shift indices).
    m.consts = pool;
    m
}

fn f(x: f64) -> Const {
    Const::Float(FloatBits::from_f64(x))
}

#[test]
fn value_eq_primitive_semantics() {
    let cases: Vec<(PrimTy, Const, Const, bool, bool)> = vec![
        (PrimTy::Int, Const::Int(1), Const::Int(1), false, true),
        (PrimTy::Int, Const::Int(1), Const::Int(2), false, false),
        (PrimTy::Int, Const::Int(1), Const::Int(2), true, true),
        (PrimTy::Float, f(f64::NAN), f(f64::NAN), false, false), // NaN ≠ NaN
        (PrimTy::Float, f(f64::NAN), f(f64::NAN), true, true),
        (PrimTy::Float, f(0.0), f(-0.0), false, true), // IEEE: 0.0 == -0.0
        (
            PrimTy::Str,
            Const::Str("a".into()),
            Const::Str("a".into()),
            false,
            true,
        ),
        (
            PrimTy::Str,
            Const::Str("a".into()),
            Const::Str("b".into()),
            false,
            false,
        ),
        (
            PrimTy::Bool,
            Const::Bool(true),
            Const::Bool(true),
            false,
            true,
        ),
        (
            PrimTy::Bool,
            Const::Bool(true),
            Const::Bool(false),
            false,
            false,
        ),
        (PrimTy::Unit, Const::Unit, Const::Unit, false, true),
        (PrimTy::Unit, Const::Unit, Const::Unit, true, false),
    ];
    for (t, a, b, ne, expected) in cases {
        let m = value_eq_module(t, a.clone(), b.clone(), ne);
        assert_eq!(
            exec(&m, 1),
            Ok(Value::Bool(expected)),
            "generic {a:?} {b:?} ne={ne}"
        );
        assert_eq!(
            exec(&m, 2),
            Ok(Value::Bool(expected)),
            "direct {a:?} {b:?} ne={ne}"
        );
    }
}

#[test]
fn value_eq_composite_semantics_and_budget() {
    // eq<T: Eq>(a, b) at Box<Int> / Box<Float>: structural, nominal, no allocation-identity shortcut.
    let eq = func(
        "eq",
        vec![EQ],
        vec![p(0), p(0)],
        prim(PrimTy::Bool),
        3,
        vec![
            Instr::ValueEq {
                ne: false,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            ret(2),
        ],
    );
    // entry(t): b1 := mk::<t>(k0); b2 := mk::<t>(k1); eq::<Box<t>>(b1, b2)  — or (b1, b1) when `same`.
    let entry = |t: PrimTy, same: bool, ka: u32, kb: u32| {
        func(
            "entry",
            vec![],
            vec![],
            prim(PrimTy::Bool),
            6,
            // v7: each call's argument window is invalidated by the call, so every window sits above the values
            // that must survive it: b1 lands in r0 (below the second window r2), b2 in r1 (below the third, r3).
            vec![
                load(1, ka),
                call(0, 1, 1, 0, vec![prim(t)]),
                load(2, kb),
                call(0, 2, 1, 1, vec![prim(t)]),
                Instr::Move {
                    dst: Reg(3),
                    src: Reg(0),
                },
                Instr::Move {
                    dst: Reg(4),
                    src: Reg(if same { 0 } else { 1 }),
                },
                call(1, 3, 2, 5, vec![app(0, vec![prim(t)])]),
                ret(5),
            ],
        )
    };
    let build = |t: PrimTy, a: Const, b: Const, same: bool| {
        let mut pool = pura_bytecode::ConstPool::new();
        let (ka, kb) = (pool.intern(a).0, pool.intern(b).0);
        let mut m = module(
            vec![box_def()],
            vec![mk_fn(), eq.clone(), entry(t, same, ka, kb)],
            vec![],
        );
        m.consts = pool;
        m
    };
    assert_eq!(
        exec(&build(PrimTy::Int, Const::Int(1), Const::Int(1), false), 2),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        exec(&build(PrimTy::Int, Const::Int(1), Const::Int(2), false), 2),
        Ok(Value::Bool(false))
    );
    // The same Box<Float>{NaN} object on both sides is still unequal (NaN field; no identity shortcut).
    assert_eq!(
        exec(&build(PrimTy::Float, f(f64::NAN), f(1.0), true), 2),
        Ok(Value::Bool(false))
    );
    // Equality work is bounded: Box vs Box costs 2 units (the pair + its field) — 1 is a controlled error.
    let m = build(PrimTy::Int, Const::Int(1), Const::Int(1), false);
    let (r, _) = exec_with(
        &m,
        2,
        &[],
        &Limits {
            max_eq_work: 1,
            ..Limits::default()
        },
    );
    assert_eq!(r, Err(VmError::EqLimitExceeded { func: 1, pc: 0 }));
    let (r, _) = exec_with(
        &m,
        2,
        &[],
        &Limits {
            max_eq_work: 2,
            ..Limits::default()
        },
    );
    assert_eq!(r, Ok(Value::Bool(true)));
}

/// `cmp<T: Comparable>(a, b) -> Bool { a <op> b }` (f0) with a generic entry (f1) and a direct one (f2).
fn value_cmp_module(t: PrimTy, op: CmpOp, a: Const, b: Const) -> BytecodeModule {
    // The pool deduplicates equal constants, so load the indices it returns.
    let mut pool = pura_bytecode::ConstPool::new();
    let (ka, kb) = (pool.intern(a).0, pool.intern(b).0);
    let instr = Instr::ValueCmp {
        op,
        dst: Reg(2),
        a: Reg(0),
        b: Reg(1),
    };
    let cmp = func(
        "cmp",
        vec![CMP],
        vec![p(0), p(0)],
        prim(PrimTy::Bool),
        3,
        vec![instr.clone(), ret(2)],
    );
    let via_generic = func(
        "via_generic",
        vec![],
        vec![],
        prim(PrimTy::Bool),
        3,
        vec![
            load(0, ka),
            load(1, kb),
            call(0, 0, 2, 2, vec![prim(t)]),
            ret(2),
        ],
    );
    let direct = func(
        "direct",
        vec![],
        vec![],
        prim(PrimTy::Bool),
        3,
        vec![load(0, ka), load(1, kb), instr, ret(2)],
    );
    let mut m = module(vec![], vec![cmp, via_generic, direct], vec![]);
    m.consts = pool;
    m
}

#[test]
fn value_cmp_semantics() {
    use CmpOp::{Eq as E, Ge, Gt, Le, Lt, Ne};
    let s = |x: &str| Const::Str(x.into());
    let cases: Vec<(PrimTy, CmpOp, Const, Const, bool)> = vec![
        // Int: signed.
        (PrimTy::Int, Lt, Const::Int(-1), Const::Int(1), true),
        (PrimTy::Int, Lt, Const::Int(1), Const::Int(-1), false),
        (
            PrimTy::Int,
            Ge,
            Const::Int(i64::MIN),
            Const::Int(i64::MAX),
            false,
        ),
        (PrimTy::Int, Le, Const::Int(3), Const::Int(3), true),
        // Float: IEEE — every ordered comparison with NaN is false; NaN != x is true.
        (PrimTy::Float, Lt, f(f64::NAN), f(1.0), false),
        (PrimTy::Float, Le, f(f64::NAN), f(1.0), false),
        (PrimTy::Float, Gt, f(f64::NAN), f(1.0), false),
        (PrimTy::Float, Ge, f(f64::NAN), f(f64::NAN), false),
        (PrimTy::Float, E, f(f64::NAN), f(f64::NAN), false),
        (PrimTy::Float, Ne, f(f64::NAN), f(f64::NAN), true),
        (PrimTy::Float, Lt, f(1.5), f(2.5), true),
        (PrimTy::Float, Le, f(-0.0), f(0.0), true),
        // String: lexicographic by Unicode scalar value.
        (PrimTy::Str, Lt, s("a"), s("b"), true),
        (PrimTy::Str, Lt, s("Z"), s("a"), true), // U+005A < U+0061
        (PrimTy::Str, Lt, s("z"), s("é"), true), // U+007A < U+00E9
        (PrimTy::Str, Lt, s("\u{FF}"), s("\u{100}"), true), // 2-byte scalars keep scalar order
        (PrimTy::Str, Lt, s("ab"), s("abc"), true), // a proper prefix is smaller
        (PrimTy::Str, Lt, s(""), s("a"), true),
        (PrimTy::Str, Gt, s("b"), s("a"), true),
        (PrimTy::Str, Ge, s("a"), s("a"), true),
        (PrimTy::Str, Ne, s("a"), s("a"), false),
    ];
    for (t, op, a, b, expected) in cases {
        let m = value_cmp_module(t, op, a.clone(), b.clone());
        assert_eq!(
            exec(&m, 1),
            Ok(Value::Bool(expected)),
            "generic {a:?} {op:?} {b:?}"
        );
        assert_eq!(
            exec(&m, 2),
            Ok(Value::Bool(expected)),
            "direct {a:?} {op:?} {b:?}"
        );
    }
}

// ---- L13 and the finite step budget -----------------------------------------------------------------

/// `entry() -> Box<Int>` calling `mk::<Int>(7)` `calls` times, returning the last result.
fn mk_calls(calls: usize) -> BytecodeModule {
    // v7: each call's argument window (r0) is invalidated by the call, so the argument is reloaded before every call
    // (the first call stays at pc 1).
    let mut code = vec![];
    for _ in 0..calls {
        code.push(load(0, 0));
        code.push(call(0, 0, 1, 1, vec![prim(PrimTy::Int)]));
    }
    code.push(ret(1));
    module(
        vec![box_def()],
        vec![
            mk_fn(),
            func(
                "entry",
                vec![],
                vec![],
                app(0, vec![prim(PrimTy::Int)]),
                2,
                code,
            ),
        ],
        vec![Const::Int(7)],
    )
}

#[test]
fn l13_bounds_each_resolution_site_exactly() {
    // Resolution sites (unit = one node substituted, or one frozen-table lookup):
    //   entry's call mk::<Int>: type argument `Int` (1) + mk's parameter type `T` under [Int] (1)      = 2
    //   mk's NewRecord Open(Box<T>): `Box` node 1 + `T` node 1 + lookup 1                               = 3
    //   mk's Return, declared Box<T>: 1 + 1 + 1                                                         = 3
    // The largest single site needs 3. The sites total 8, yet L13 = 3 suffices: the budget is per site.
    let m = mk_calls(1);
    let lim = |n: u64| Limits {
        max_resolve_work: n,
        ..Limits::default()
    };
    assert!(exec_with(&m, 1, &[], &lim(3)).0.is_ok());
    assert_eq!(
        exec_with(&m, 1, &[], &lim(2)).0,
        Err(VmError::ResolveLimitExceeded {
            func: 0,
            pc: 0,
            max: 2
        })
    );
    assert_eq!(
        exec_with(&m, 1, &[], &lim(1)).0,
        Err(VmError::ResolveLimitExceeded {
            func: 1,
            pc: 1,
            max: 1
        })
    );
    // Ten executions of the same sites still fit in L13 = 3 (it does not accumulate across executions).
    assert!(exec_with(&mk_calls(10), 1, &[], &lim(3)).0.is_ok());
}

#[test]
fn resolution_work_is_charged_to_the_global_step_budget() {
    // Steps for mk_calls(1) (one per dispatched instruction, plus the call argument window, plus every
    // resolution unit):
    //   entry LoadConst 1; Call 1 + argc 1 + resolution 2; mk NewRecord 1 + 3; mk Return 1 + 3;
    //   entry Return 1 (non-generic: its return type is the verified signature's) = 14
    // Without resolution charging it would be 6; so a finite budget of 13 failing proves the 8 units are charged.
    let lim = |n: u64| Limits {
        steps: crate::StepPolicy::finite(n).expect("supported step budget"),
        ..Limits::default()
    };
    let one = mk_calls(1);
    assert!(exec_with(&one, 1, &[], &lim(14)).0.is_ok());
    assert_eq!(
        exec_with(&one, 1, &[], &lim(13)).0,
        Err(VmError::StepBudgetExceeded { max: 13 })
    );
    // Repeated resolution accumulates globally: two calls, each after reloading its argument (v7) =
    // 2×(1 + 4 + 8) + 1 = 27.
    let two = mk_calls(2);
    assert!(exec_with(&two, 1, &[], &lim(27)).0.is_ok());
    assert_eq!(
        exec_with(&two, 1, &[], &lim(26)).0,
        Err(VmError::StepBudgetExceeded { max: 26 })
    );
}

// ---- lookup-only resolution / frozen universe ---------------------------------------------------------

#[test]
fn runtime_resolution_never_expands_the_universe() {
    // A resolver over a table that lacks Box<Int>: resolving it is a controlled miss — every time (nothing is
    // inserted by a failed lookup), and a parameter outside the environment is the same controlled miss.
    let mut m = BytecodeModule::new();
    m.type_defs = vec![box_def()];
    m.closed = (vec![InstanceEntry {
        base: 0,
        args: vec![ClosedArg::Prim(PrimTy::Bool)],
    }])
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    let resolver = TypeResolver::new(&m);
    let box_int = InstanceEntry {
        base: 0,
        args: vec![ClosedArg::Prim(PrimTy::Int)],
    };
    // Finite accounting: the units charged below are counted on the global step counter (ordinary mode counts none).
    let limits = Limits {
        steps: crate::StepPolicy::finite(1_000).expect("supported step budget"),
        ..Limits::default()
    };
    let mut steps = 0u64;
    for _ in 0..2 {
        let mut meter = ResolveMeter::new(0, 0);
        let r = resolve_arg(
            &app(0, vec![prim(PrimTy::Int)]),
            &[],
            &resolver,
            &mut meter,
            &mut steps,
            &limits,
        );
        assert_eq!(r, Err(VmError::InstanceNotFound { func: 0, pc: 0 }));
        assert_eq!(
            resolver.lookup(&pura_bytecode::ClosedEntry::Instance(box_int.clone())),
            None
        );
    }
    let mut meter = ResolveMeter::new(0, 0);
    assert_eq!(
        resolve_arg(
            &p(3),
            &[ClosedArg::Prim(PrimTy::Int)],
            &resolver,
            &mut meter,
            &mut steps,
            &limits
        ),
        Err(VmError::InstanceNotFound { func: 0, pc: 0 })
    );
    // A present structure resolves to its existing id (Box<Bool> is id 0).
    let mut meter = ResolveMeter::new(0, 0);
    assert_eq!(
        resolve_arg(
            &app(0, vec![p(0)]),
            &[ClosedArg::Prim(PrimTy::Bool)],
            &resolver,
            &mut meter,
            &mut steps,
            &limits
        ),
        Ok(ClosedArg::Ref(0))
    );
    // Units charged: 2 failed resolutions × (Box 1 + Int 1 + lookup 1) + the out-of-scope parameter 1
    // + the successful resolution (Box 1 + T 1 + lookup 1) = 10, all on the global counter.
    assert_eq!(steps, 10);
}

#[test]
fn obligation_checks_on_generated_types_use_the_frozen_universe() {
    // entry(c: Bool) { r := if c { mk::<Int>(7) } else { mk::<Bool>(true) }; show(r) } with
    // show(x: Box<Int>). The join makes r's type unknown statically, so the verifier leaves the argument
    // check to the VM. Box<Int> and Box<Bool> are both closure-generated: the runtime check must resolve
    // show's parameter type in the frozen universe (a serialized-table-only resolver would skip it).
    let show = func(
        "show",
        vec![],
        vec![app(0, vec![prim(PrimTy::Int)])],
        prim(PrimTy::Unit),
        1,
        vec![Instr::Return { src: None }],
    );
    let entry = func(
        "entry",
        vec![],
        vec![prim(PrimTy::Bool)],
        prim(PrimTy::Unit),
        5,
        vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(4),
            }, // 0
            load(1, 0),                                // 1
            call(0, 1, 1, 2, vec![prim(PrimTy::Int)]), // 2
            Instr::Jump {
                target: CodeOffset(6),
            }, // 3
            load(3, 1),                                // 4
            call(0, 3, 1, 2, vec![prim(PrimTy::Bool)]), // 5
            call(1, 2, 1, 4, vec![]),                  // 6: show(r)
            Instr::Return { src: None },               // 7
        ],
    );
    let m = module(
        vec![box_def()],
        vec![mk_fn(), show, entry],
        vec![Const::Int(7), Const::Bool(true)],
    );
    assert_eq!(
        exec_with(&m, 2, &[Value::Bool(true)], &Limits::default()).0,
        Ok(Value::Unit)
    );
    let box_int = id_of(&m, 0, vec![ClosedArg::Prim(PrimTy::Int)]);
    let box_bool = id_of(&m, 0, vec![ClosedArg::Prim(PrimTy::Bool)]);
    assert_eq!(
        exec_with(&m, 2, &[Value::Bool(false)], &Limits::default()).0,
        Err(VmError::ArgTypeMismatch {
            func: 2,
            pc: 6,
            arg: 0,
            expected: ValTy::Composite(box_int),
            found: ValTy::Composite(box_bool),
        })
    );
}

// ---- decoder / verifier / VM acceptance contract (hand-built modules) ------------------------------

/// A module with `n` empty non-generic records and a trivial `main`.
fn many_defs(n: u32, params_each: usize) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.type_defs = (0..n)
        .map(|i| TypeDef::Record {
            name: format!("R{i}"),
            params: vec![NONE; params_each],
            fields: vec![],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        })
        .collect();
    let mut main = FunctionChunk::new("main", 0);
    main.num_registers = 1;
    main.code = vec![Instr::Return { src: None }];
    m.functions = vec![main];
    m
}

#[test]
fn decoder_load_limits_are_not_verifier_admissibility_limits() {
    // 65 537 definitions exceed the decoder's default `max_type_defs` (65 536): the decoder rejects the bytes.
    // The verifier bounds its own work, not input size, so the same module built in memory is verified and runs.
    let m = many_defs(65_537, 0);
    let bytes = pura_bytecode::encode(&m).expect("encodes");
    assert_eq!(
        pura_bytecode::decode(&bytes).unwrap_err(),
        pura_bytecode::DecodeError::LimitExceeded {
            what: "type-definition count"
        }
    );
    let host = NativeHost::with_print();
    let reg = host.registry();
    let __imp4 = crate::test_imported(&m, &reg);
    let v = verify(&__imp4, &reg).expect("the verifier accepts it");
    let mut out = Vec::new();
    assert_eq!(
        crate::exec::run(&v, &host, &mut out, &Limits::default()),
        Ok(Value::Unit)
    );
}

#[test]
fn super_linear_verifier_work_over_many_definitions_is_budgeted_first() {
    // 70 000 generic definitions with 16 parameters each: the growth graph would need 1 120 000 vertices. The
    // vertex count is charged to L7 (default and supported ceiling 1 048 576) BEFORE the distance table is
    // allocated: a controlled rejection. 60 000 definitions (960 000 vertices) fit and verify. A configuration above
    // the ceiling is not a way around the budget: it is rejected before the module is examined.
    let m = many_defs(70_000, 16);
    let reg = NativeHost::with_print().registry();
    assert_eq!(
        verify(&crate::test_imported(&m, &reg), &reg).unwrap_err(),
        pura_bytecode::VerifyError::SubstitutionBudget
    );
    assert!(verify(&crate::test_imported(&many_defs(60_000, 16), &reg), &reg).is_ok());
    let limits = pura_bytecode::VerifyLimits {
        max_substitution_work: 2_000_000,
        ..pura_bytecode::VerifyLimits::default()
    };
    assert_eq!(
        pura_bytecode::verify_with_limits(&crate::test_imported(&m, &reg), &reg, &limits)
            .unwrap_err(),
        pura_bytecode::VerifyError::UnsupportedLimit {
            what: "max_substitution_work",
            configured: 2_000_000,
            supported_max: 1 << 20,
        }
    );
}

#[test]
fn malformed_hand_built_references_are_controlled_verifier_errors() {
    let reg = NativeHost::with_print().registry();
    // An instance whose base is out of range.
    let mut m = many_defs(1, 0);
    m.closed = (vec![InstanceEntry {
        base: 7,
        args: vec![],
    }])
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    assert_eq!(
        verify(&crate::test_imported(&m, &reg), &reg).unwrap_err(),
        pura_bytecode::VerifyError::InstanceMalformed {
            what: "instance base out of range"
        }
    );
    // A construction naming a serialized instance that does not exist.
    let mut m = many_defs(1, 0);
    m.functions[0].code = vec![
        Instr::NewRecord {
            dst: Reg(0),
            ty: TypeRef::Instance(3),
            field_regs: vec![],
        },
        Instr::Return { src: None },
    ];
    assert_eq!(
        verify(&crate::test_imported(&m, &reg), &reg).unwrap_err(),
        pura_bytecode::VerifyError::CompositeContract {
            func: 0,
            pc: 0,
            what: "construction instance index out of range"
        }
    );
    // A call with type arguments to a function that does not exist.
    let mut m = many_defs(1, 0);
    m.functions[0].code = vec![
        call(9, 0, 0, 0, vec![prim(PrimTy::Int)]),
        Instr::Return { src: None },
    ];
    assert_eq!(
        verify(&crate::test_imported(&m, &reg), &reg).unwrap_err(),
        pura_bytecode::VerifyError::FuncIndexOutOfRange { func: 0, pc: 0 }
    );
}

// ---- repeated expensive comparisons: the ratified per-operation and step accounting -----------------

/// `main` running `n` iterations of `r6 := op(r0, r1)` where `r0`/`r1` hold the constants `a`/`b`:
///   0..4  LoadConst r0=a, r1=b, r2=0, r3=n, r4=1
///   5     IntCmp Lt r5 = r2 < r3
///   6     JumpIfFalse r5 -> 10
///   7     op (ValueEq / ValueCmp / StrEq) r6 = r0 ? r1
///   8     IntArith Add r2 = r2 + r4
///   9     Jump 5
///   10    Return
/// Steps (one per dispatched instruction): 5 + 5n + 3 (the final IntCmp, JumpIfFalse and Return).
fn compare_loop(a: Const, b: Const, n: i64, op: Instr) -> BytecodeModule {
    let mut pool = pura_bytecode::ConstPool::new();
    let ka = pool.intern(a).0;
    let kb = pool.intern(b).0;
    let k0 = pool.intern(Const::Int(0)).0;
    let kn = pool.intern(Const::Int(n)).0;
    let k1 = pool.intern(Const::Int(1)).0;
    let main = func(
        "main",
        vec![],
        vec![],
        prim(PrimTy::Unit),
        7,
        vec![
            load(0, ka),
            load(1, kb),
            load(2, k0),
            load(3, kn),
            load(4, k1),
            Instr::IntCmp {
                op: CmpOp::Lt,
                dst: Reg(5),
                a: Reg(2),
                b: Reg(3),
            },
            Instr::JumpIfFalse {
                cond: Reg(5),
                target: CodeOffset(10),
            },
            op,
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(2),
                a: Reg(2),
                b: Reg(4),
            },
            Instr::Jump {
                target: CodeOffset(5),
            },
            Instr::Return { src: None },
        ],
    );
    let mut m = module(vec![], vec![main], vec![]);
    m.consts = pool;
    m
}

fn value_eq_op() -> Instr {
    Instr::ValueEq {
        ne: false,
        dst: Reg(6),
        a: Reg(0),
        b: Reg(1),
    }
}

#[test]
fn repeated_value_eq_resets_the_per_operation_budget_and_is_bounded_by_steps() {
    // Two equal strings of length L: one comparison costs 1 (the pair) + L (the characters) = L + 1 units.
    let l = 1000usize;
    let s = Const::Str("x".repeat(l));
    let m = compare_loop(s.clone(), s, 3, value_eq_op());
    let lim = |eq: u64, steps: u64| Limits {
        max_eq_work: eq,
        steps: crate::StepPolicy::finite(steps).expect("supported step budget"),
        ..Limits::default()
    };
    // Per operation: L + 1 suffices for every one of the 3 comparisons (3·(L+1) in total — the budget is
    // reset per comparison, as ratified for structural equality); L is a controlled error on the first one.
    assert!(exec_with(&m, 0, &[], &lim(l as u64 + 1, 1_000)).0.is_ok());
    assert_eq!(
        exec_with(&m, 0, &[], &lim(l as u64, 1_000)).0,
        Err(VmError::EqLimitExceeded { func: 0, pc: 7 })
    );
    // Under a finite policy, repetition is bounded by the step budget, which also carries the comparison work (D-CMP):
    // each comparison of 1001 units costs ceil(1001 / 64) = 16 steps, so a loop iteration costs
    // 4 + 16 = 20 and the run 5 + 3·20 + 3 = 68 steps.
    assert!(exec_with(&m, 0, &[], &lim(l as u64 + 1, 68)).0.is_ok());
    assert_eq!(
        exec_with(&m, 0, &[], &lim(l as u64 + 1, 67)).0,
        Err(VmError::StepBudgetExceeded { max: 67 })
    );
}

/// Steps of a `compare_loop` of `n` iterations whose comparison instruction costs `c` steps.
fn loop_steps(n: u64, c: u64) -> u64 {
    5 + n * (4 + c) + 3
}

/// Runs `m` with a finite step budget of `exact` (must succeed) and `exact - 1` (must be the step-budget error).
fn assert_exact_steps(m: &BytecodeModule, exact: u64, what: &str) {
    let lim = |steps: u64| Limits {
        steps: crate::StepPolicy::finite(steps).expect("supported step budget"),
        ..Limits::default()
    };
    assert!(
        exec_with(m, 0, &[], &lim(exact)).0.is_ok(),
        "{what}: {exact}"
    );
    assert_eq!(
        exec_with(m, 0, &[], &lim(exact - 1)).0,
        Err(VmError::StepBudgetExceeded { max: exact - 1 }),
        "{what}"
    );
}

#[test]
fn string_comparison_work_is_charged_to_the_step_budget_exactly() {
    // D-CMP: a string pair is 1 + min(len_a, len_b) work units and an instruction costs ceil(units / 64)
    // steps. Equal-length strings differing at the last byte (`a…a` vs `a…b`):
    //   len 1 → 2 units → 1 step;  len 63 → 64 units → 1 step;  len 64 → 65 units → 2 steps;
    //   len 100,000 → 100,001 units → ceil(100,001 / 64) = 1,563 steps.
    // `ValueCmp` and `StrEq` are charged identically, and `ValueEq` on the same strings too (the
    // structural engine uses the same unit).
    for (len, steps) in [(1usize, 1u64), (63, 1), (64, 2), (100_000, 1563)] {
        let a = Const::Str("a".repeat(len));
        let b = Const::Str(format!("{}b", "a".repeat(len - 1)));
        let ops = [
            Instr::ValueCmp {
                op: CmpOp::Lt,
                dst: Reg(6),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::StrEq {
                ne: false,
                dst: Reg(6),
                a: Reg(0),
                b: Reg(1),
            },
            value_eq_op(),
        ];
        for op in ops {
            let name = format!("{op:?} len {len}");
            assert_exact_steps(
                &compare_loop(a.clone(), b.clone(), 3, op),
                loop_steps(3, steps),
                &name,
            );
        }
    }
}

#[test]
fn string_comparison_units_use_the_shorter_length() {
    // "a" against a 100,000-byte string: 1 + min(1, 100,000) = 2 units → 1 step for both instructions.
    let short = Const::Str("a".into());
    let long = Const::Str("a".repeat(100_000));
    for op in [
        Instr::StrEq {
            ne: true,
            dst: Reg(6),
            a: Reg(0),
            b: Reg(1),
        },
        Instr::ValueCmp {
            op: CmpOp::Le,
            dst: Reg(6),
            a: Reg(0),
            b: Reg(1),
        },
    ] {
        assert_exact_steps(
            &compare_loop(short.clone(), long.clone(), 3, op),
            loop_steps(3, 1),
            "shorter length",
        );
    }
}

#[test]
fn scalar_comparisons_keep_a_single_step() {
    // Int and Float pairs are one unit: one step, whatever the values (NaN included).
    for (a, b) in [
        (Const::Int(i64::MIN), Const::Int(i64::MAX)),
        (
            Const::Float(FloatBits::from_f64(f64::NAN)),
            Const::Float(FloatBits::from_f64(1.0)),
        ),
    ] {
        let op = Instr::ValueCmp {
            op: CmpOp::Ge,
            dst: Reg(6),
            a: Reg(0),
            b: Reg(1),
        };
        assert_exact_steps(&compare_loop(a, b, 3, op), loop_steps(3, 1), "scalar");
    }
}

/// `record R { f0 … f{nf-1}: Int }` (definition 0, instance 0). `main` builds two `R` values — equal, or
/// differing at field `differ_at` — then runs `n` iterations of `op` (`CompositeEq` or `ValueEq`) on them.
/// Steps: `nf` loads + 1 `NewRecord` (+ 1 load when differing) + 1 `NewRecord` + 3 loop loads, then
/// `n` iterations of `4 + c`, then the final `IntCmp`, `JumpIfFalse`, `Return`.
fn composite_compare_loop(
    nf: u32,
    differ_at: Option<u32>,
    n: i64,
    value_eq: bool,
) -> BytecodeModule {
    let mut pool = pura_bytecode::ConstPool::new();
    let k0 = pool.intern(Const::Int(0)).0;
    let k1 = pool.intern(Const::Int(1)).0;
    let kn = pool.intern(Const::Int(n)).0;
    let (ra, rb, ri, rn, r1, rc, rd) = (nf, nf + 1, nf + 2, nf + 3, nf + 4, nf + 5, nf + 6);
    let fields: Vec<Reg> = (0..nf).map(Reg).collect();
    let mut code: Vec<Instr> = (0..nf).map(|i| load(i, k0)).collect();
    code.push(Instr::NewRecord {
        dst: Reg(ra),
        ty: TypeRef::Instance(0),
        field_regs: fields.clone(),
    });
    if let Some(k) = differ_at {
        code.push(load(k, k1));
    }
    code.push(Instr::NewRecord {
        dst: Reg(rb),
        ty: TypeRef::Instance(0),
        field_regs: fields,
    });
    let head = code.len() as u32 + 3;
    code.extend([load(ri, k0), load(rn, kn), load(r1, k1)]);
    let op = if value_eq {
        Instr::ValueEq {
            ne: false,
            dst: Reg(rd),
            a: Reg(ra),
            b: Reg(rb),
        }
    } else {
        Instr::CompositeEq {
            ne: false,
            dst: Reg(rd),
            a: Reg(ra),
            b: Reg(rb),
        }
    };
    code.extend([
        Instr::IntCmp {
            op: CmpOp::Lt,
            dst: Reg(rc),
            a: Reg(ri),
            b: Reg(rn),
        },
        Instr::JumpIfFalse {
            cond: Reg(rc),
            target: CodeOffset(head + 5),
        },
        op,
        Instr::IntArith {
            op: NumBinOp::Add,
            dst: Reg(ri),
            a: Reg(ri),
            b: Reg(r1),
        },
        Instr::Jump {
            target: CodeOffset(head),
        },
        Instr::Return { src: None },
    ]);
    let mut m = BytecodeModule::new();
    m.consts = pool;
    m.type_defs = vec![TypeDef::Record {
        name: "R".into(),
        params: vec![],
        fields: (0..nf)
            .map(|i| (format!("f{i}"), prim(PrimTy::Int)))
            .collect(),
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    }];
    m.closed = (vec![InstanceEntry {
        base: 0,
        args: vec![],
    }])
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    m.functions = vec![func(
        "main",
        vec![],
        vec![],
        prim(PrimTy::Unit),
        nf + 7,
        code,
    )];
    m
}

#[test]
fn structural_comparison_work_is_charged_to_the_step_budget_exactly() {
    // Equal records of nf Int fields: 1 (record pair) + nf (field pairs) units.
    //   nf 63 → 64 units → 1 step;  nf 64 → 65 units → 2 steps;  nf 1000 → 1001 units → 16 steps.
    // Prefix: nf loads + 2 NewRecord + 3 loads = nf + 5; loop of 3 iterations; suffix 3.
    for value_eq in [false, true] {
        for (nf, c) in [(63u32, 1u64), (64, 2), (1000, 16)] {
            let m = composite_compare_loop(nf, None, 3, value_eq);
            let exact = u64::from(nf) + 5 + 3 * (4 + c) + 3;
            assert_exact_steps(&m, exact, &format!("nf {nf} value_eq {value_eq}"));
        }
    }
}

#[test]
fn structural_comparison_stops_charging_at_the_first_difference() {
    // A 1000-field record differing at field 0: the record pair and the first field pair are visited
    // (2 units → 1 step); the remaining 999 fields are never compared nor charged. Prefix has one more
    // load (the differing field).
    for value_eq in [false, true] {
        let m = composite_compare_loop(1000, Some(0), 3, value_eq);
        let exact = 1000 + 6 + 3 * (4 + 1) + 3;
        assert_exact_steps(&m, exact, &format!("early exit value_eq {value_eq}"));
    }
}

#[test]
fn equality_budget_is_checked_before_the_step_budget() {
    // `ValueEq` on two equal 1000-byte strings: the engine charges 1 (the pair), then 1000 (the bytes) in a
    // single charge. With max_eq_work = 1000 and no step room left after the instruction's base step, that
    // one charge exceeds both budgets: the per-operation budget is checked first (EqLimitExceeded).
    // Steps up to and including the comparison's base step: 5 loads + IntCmp + JumpIfFalse + 1 = 8.
    let s = Const::Str("x".repeat(1000));
    let m = compare_loop(s.clone(), s, 1, value_eq_op());
    let lim = |eq: u64, steps: u64| Limits {
        max_eq_work: eq,
        steps: crate::StepPolicy::finite(steps).expect("supported step budget"),
        ..Limits::default()
    };
    assert_eq!(
        exec_with(&m, 0, &[], &lim(1000, 8)).0,
        Err(VmError::EqLimitExceeded { func: 0, pc: 7 })
    );
    // With the default equality budget, the comparison needs ceil(1001 / 64) = 16 steps (15 beyond its
    // base step): 14 of room is the step error, at the comparison, before it runs.
    assert_eq!(
        exec_with(&m, 0, &[], &lim(Limits::default().max_eq_work, 8 + 14)).0,
        Err(VmError::StepBudgetExceeded { max: 22 })
    );
    // n = 1 run in full: 5 + (4 + 16) + 3 = 28 steps.
    assert_exact_steps(&m, loop_steps(1, 16), "single comparison");
}

// ---- L3 counts applications of generic definitions only (default limits) ----------------------------

/// Definition 0 is `Box<T>`; definitions `1..=n_records` are field-less non-generic records `R{i}`. The
/// instance table holds the trivial `App(1 + i, [])` of every record (id `i`) followed by `Box<R{i}>` for
/// the first `n_boxes` records. `main` optionally calls `mk<T>` (function 1) once per record index in
/// `generated`, which makes the verifier's closure generate `Box<R{k}>` (not serialized).
fn l3_module(n_records: u32, n_boxes: u32, generated: &[u32]) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.type_defs = std::iter::once(box_def())
        .chain((0..n_records).map(|i| TypeDef::Record {
            name: format!("R{i}"),
            params: vec![],
            fields: vec![],
            visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
        }))
        .collect();
    m.closed = ((0..n_records)
        .map(|i| InstanceEntry {
            base: 1 + i,
            args: vec![],
        })
        .chain((0..n_boxes).map(|i| InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Ref(i)],
        }))
        .collect::<Vec<InstanceEntry>>())
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    let mut code = Vec::new();
    for &k in generated {
        code.push(Instr::NewRecord {
            dst: Reg(0),
            ty: TypeRef::Instance(k),
            field_regs: vec![],
        });
        code.push(call(1, 0, 1, 1, vec![app(1 + k, vec![])]));
    }
    code.push(Instr::Return { src: None });
    let main = func("main", vec![], vec![], prim(PrimTy::Unit), 2, code);
    m.functions = vec![main, mk_fn()];
    m
}

/// Verify + run in memory, and decode + verify + run from bytes; both paths must agree.
fn l3_outcome(m: &BytecodeModule) -> (Result<(), String>, Result<(), String>) {
    let host = NativeHost::with_print();
    let reg = host.registry();
    let run_it = |m: &BytecodeModule| -> Result<(), String> {
        let __imp5 = crate::test_imported(m, &reg);
        let v = verify(&__imp5, &reg).map_err(|e| format!("verify: {e:?}"))?;
        crate::run(&v, &host, &mut std::io::sink(), &Limits::default())
            .map(|_| ())
            .map_err(|e| format!("run: {e:?}"))
    };
    let in_memory = run_it(m);
    let bytes = pura_bytecode::encode(m).expect("encodes");
    let decoded = match pura_bytecode::decode(&bytes) {
        Ok(d) => {
            assert_eq!(pura_bytecode::encode(&d).unwrap(), bytes, "deterministic");
            run_it(&d)
        }
        Err(e) => Err(format!("decode: {e:?}")),
    };
    (in_memory, decoded)
}

#[test]
fn l3_at_default_limit_counts_only_generic_applications() {
    // 4,097 non-generic definitions (their 4,097 trivial entries do not count) plus exactly 4,096 serialized
    // `Box<R{i}>`: 8,193 entries in all, accepted by decoder, verifier and runtime. One more `Box` exceeds
    // L3 = 4,096 on both paths.
    let ok = l3_module(4097, 4096, &[]);
    assert_eq!(ok.closed.len(), 8193);
    assert_eq!(l3_outcome(&ok), (Ok(()), Ok(())));
    let over = l3_module(4097, 4097, &[]);
    assert_eq!(
        l3_outcome(&over),
        (
            Err("verify: InstantiationBudget".into()),
            Err("decode: InstantiationBudget".into())
        )
    );
}

#[test]
fn l3_closure_generated_generic_instances_share_the_count() {
    // 4,095 serialized `Box<R{i}>` plus one closure-generated `Box<R4095>` reach exactly 4,096; a second
    // generated `Box<R4096>` is the 4,097th. The decoder only sees the serialized 4,095 (accepted); the
    // verifier rejects the aggregate on both paths.
    let ok = l3_module(4097, 4095, &[4095]);
    assert_eq!(l3_outcome(&ok), (Ok(()), Ok(())));
    let over = l3_module(4097, 4095, &[4095, 4096]);
    assert_eq!(
        l3_outcome(&over),
        (
            Err("verify: InstantiationBudget".into()),
            Err("verify: InstantiationBudget".into())
        )
    );
    // Re-generating an already-serialized instance costs nothing: 4,096 serialized + a call for `Box<R0>`.
    assert_eq!(l3_outcome(&l3_module(4097, 4096, &[0])), (Ok(()), Ok(())));
}

// ---- Supported maximum configured application depth (L4): stack safety ---------------------------

/// `App` chain of `d` applications of `Box` (definition 0) around `leaf`, built iteratively.
fn box_chain(d: u32, leaf: TypeExpr) -> TypeExpr {
    (0..d).fold(leaf, |t, _| app(0, vec![t]))
}

/// The deepest structures a module may hold at a configured L4 of `d`: a serialized instance chain of
/// depth `d`, `d` nested values built at run time, a generic call whose type argument has depth `d`
/// (resolved at run time), and an uncalled generic signature with a depth-`d` symbolic type.
fn deep_module(d: u32) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.type_defs = vec![box_def()];
    m.closed = ((0..d)
        .map(|i| InstanceEntry {
            base: 0,
            args: vec![if i == 0 {
                ClosedArg::Prim(PrimTy::Int)
            } else {
                ClosedArg::Ref(i - 1)
            }],
        })
        .collect::<Vec<InstanceEntry>>())
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    let k = m.consts.intern(Const::Int(1));
    let mut code = vec![
        load(2, k.0),
        Instr::NewRecord {
            dst: Reg(0),
            ty: TypeRef::Instance(0),
            field_regs: vec![Reg(2)],
        },
    ];
    for i in 1..d {
        code.push(Instr::NewRecord {
            dst: Reg(i % 2),
            ty: TypeRef::Instance(i),
            field_regs: vec![Reg((i - 1) % 2)],
        });
    }
    code.push(call(
        1,
        (d - 1) % 2,
        1,
        2,
        vec![box_chain(d, prim(PrimTy::Int))],
    ));
    code.push(Instr::Return { src: None });
    let main = func("main", vec![], vec![], prim(PrimTy::Unit), 3, code);
    let h = func(
        "h",
        vec![NONE],
        vec![box_chain(d, p(0))],
        prim(PrimTy::Unit),
        1,
        vec![Instr::Return { src: None }],
    );
    m.functions = vec![main, id_fn(), h];
    m
}

/// Runs every recursive path at the supported maximum configured L4 on a thread with `stack` bytes:
/// encode, decode, verify (closure and symbolic validation), runtime resolution, value construction, and
/// the derived Clone/Eq/Hash/Debug/Drop of a depth-L4 type expression. Default budgets otherwise.
fn deep_paths_on(stack: usize) -> Result<(), String> {
    let d = pura_bytecode::MAX_SUPPORTED_INSTANTIATION_DEPTH;
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(move || -> Result<(), String> {
            let m = deep_module(d);
            let bytes = pura_bytecode::encode(&m).map_err(|e| format!("{e:?}"))?;
            let dl = pura_bytecode::DecodeLimits {
                max_instantiation_depth: d,
                ..pura_bytecode::DecodeLimits::default()
            };
            let decoded =
                pura_bytecode::decode_with_limits(&bytes, &dl).map_err(|e| format!("{e:?}"))?;
            let host = NativeHost::with_print();
            let reg = host.registry();
            let vl = pura_bytecode::VerifyLimits {
                max_instantiation_depth: d,
                ..pura_bytecode::VerifyLimits::default()
            };
            let __imp6 = crate::test_imported(&decoded, &reg);
            let v = pura_bytecode::verify_with_limits(&__imp6, &reg, &vl)
                .map_err(|e| format!("{e:?}"))?;
            crate::run(&v, &host, &mut std::io::sink(), &Limits::default())
                .map_err(|e| format!("{e:?}"))?;
            drop(v);
            let deep = box_chain(d, prim(PrimTy::Int));
            let copy = deep.clone();
            assert!(copy == deep);
            let mut h = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(&deep, &mut h);
            assert!(format!("{deep:?}").len() > d as usize);
            drop((deep, copy, decoded, m));
            Ok(())
        })
        .expect("spawn")
        .join()
        .expect("no panic or overflow")
}

#[test]
fn supported_maximum_depth_is_stack_safe_on_a_2_mib_thread() {
    // 2 MiB is the documented supported minimum thread stack (debug and release builds).
    assert_eq!(deep_paths_on(2 * 1024 * 1024), Ok(()));
}

#[test]
fn supported_maximum_depth_is_stack_safe_on_a_1_mib_thread() {
    // The margin the ceiling was ratified on: the same paths also complete with 1 MiB of stack.
    assert_eq!(deep_paths_on(1024 * 1024), Ok(()));
}

#[test]
fn depth_one_past_the_supported_maximum_is_a_controlled_error() {
    // At the supported maximum configured L4, one level deeper is the controlled depth error at decode and
    // at verify, never a crash.
    let d = pura_bytecode::MAX_SUPPORTED_INSTANTIATION_DEPTH;
    let over = deep_module(d + 1);
    let bytes = pura_bytecode::encode(&over).unwrap();
    let dl = pura_bytecode::DecodeLimits {
        max_instantiation_depth: d,
        ..pura_bytecode::DecodeLimits::default()
    };
    assert_eq!(
        pura_bytecode::decode_with_limits(&bytes, &dl).err(),
        Some(pura_bytecode::DecodeError::InstantiationTooDeep)
    );
    let host = NativeHost::with_print();
    let reg = host.registry();
    let vl = pura_bytecode::VerifyLimits {
        max_instantiation_depth: d,
        ..pura_bytecode::VerifyLimits::default()
    };
    assert_eq!(
        pura_bytecode::verify_with_limits(&crate::test_imported(&over, &reg), &reg, &vl).err(),
        Some(pura_bytecode::VerifyError::InstantiationTooDeep)
    );
}

/// Dismantles a type expression without recursion (so a test can drop a chain far deeper than any
/// supported configuration).
fn drop_iteratively(t: TypeExpr) {
    let mut stack = vec![t];
    while let Some(mut t) = stack.pop() {
        if let TypeExpr::App { args, .. } = &mut t {
            stack.append(args);
        }
    }
}

#[test]
fn verifier_rejects_an_over_deep_in_memory_type_without_recursing() {
    // A host can build a module in memory, bypassing the decoder. A 100,000-level parameter type is
    // rejected by the verifier's iterative structural pre-pass (InstantiationTooDeep) on a 2 MiB thread,
    // before any recursive pass sees it.
    let outcome = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut m = BytecodeModule::new();
            m.type_defs = vec![box_def()];
            let deep = box_chain(100_000, prim(PrimTy::Int));
            m.functions = vec![func(
                "f",
                vec![],
                vec![deep],
                prim(PrimTy::Unit),
                1,
                vec![Instr::Return { src: None }],
            )];
            let host = NativeHost::with_print();
            let reg = host.registry();
            let __imp7 = crate::test_imported(&m, &reg);
            let r = verify(&__imp7, &reg).err();
            drop_iteratively(m.functions[0].params_ty.pop().unwrap());
            r
        })
        .expect("spawn")
        .join()
        .expect("no overflow");
    assert_eq!(
        outcome,
        Some(pura_bytecode::VerifyError::InstantiationTooDeep)
    );
}

#[test]
fn empty_string_comparisons_cost_one_step() {
    // Two empty strings: 1 + min(0, 0) = 1 unit → max(1, ceil(1 / 64)) = 1 step, for every comparison
    // instruction, with the IEEE/Unicode results unchanged ("" == "", not "" < "").
    let e = Const::Str(String::new());
    for op in [
        Instr::StrEq {
            ne: false,
            dst: Reg(6),
            a: Reg(0),
            b: Reg(1),
        },
        Instr::ValueCmp {
            op: CmpOp::Lt,
            dst: Reg(6),
            a: Reg(0),
            b: Reg(1),
        },
        value_eq_op(),
    ] {
        assert_exact_steps(
            &compare_loop(e.clone(), e.clone(), 3, op),
            loop_steps(3, 1),
            "empty strings",
        );
    }
}

#[test]
fn step_room_stops_a_structural_comparison_before_the_equality_budget() {
    // A 1000-field record comparison needs 1001 units; with max_eq_work = 1000 the equality budget would be
    // exhausted at the last field. With no step room after the comparison's base step, the step budget
    // caps the comparison at 64 units — long before — so the step error is reported, in debug and release
    // alike (it does not rely on a debug assertion).
    let m = composite_compare_loop(1000, None, 1, false);
    let through_base = 1000 + 5 + 3; // prefix + IntCmp + JumpIfFalse + the comparison's base step
    let lim = Limits {
        max_eq_work: 1000,
        steps: crate::StepPolicy::finite(through_base).expect("supported step budget"),
        ..Limits::default()
    };
    assert_eq!(
        exec_with(&m, 0, &[], &lim).0,
        Err(VmError::StepBudgetExceeded { max: through_base })
    );
}

// ---- Non-generic call boundaries use the verified signatures (no per-call resolution) --------------

/// `Pair<A, B>{a: A, b: B}` and the serialized chain `P0 = Pair<Int, Int>`, `P(i) = Pair<P(i-1), P(i-1)>`
/// (`k` entries). The non-generic `f(x: P(k-1)) -> P(k-1)` (identity) — each closed type expands to
/// `2^(k+1) - 1` nodes — is called in an endless loop by `main` (function 1); `k = 0` gives `f(x: Int) -> Int`
/// as the control.
fn shared_signature_loop(k: u32) -> BytecodeModule {
    fn chain(k: u32) -> TypeExpr {
        (0..k).fold(prim(PrimTy::Int), |t, _| app(0, vec![t.clone(), t]))
    }
    let mut m = BytecodeModule::new();
    m.type_defs = vec![TypeDef::Record {
        name: "Pair".into(),
        params: vec![NONE, NONE],
        fields: vec![("a".into(), p(0)), ("b".into(), p(1))],
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    }];
    m.closed = ((0..k)
        .map(|i| {
            let a = if i == 0 {
                ClosedArg::Prim(PrimTy::Int)
            } else {
                ClosedArg::Ref(i - 1)
            };
            InstanceEntry {
                base: 0,
                args: vec![a.clone(), a],
            }
        })
        .collect::<Vec<InstanceEntry>>())
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    let one = m.consts.intern(Const::Int(1));
    let f = func("f", vec![], vec![chain(k)], chain(k), 1, vec![ret(0)]);
    let mut code = vec![load(0, one.0)];
    for i in 0..k {
        code.push(Instr::NewRecord {
            dst: Reg(i + 1),
            ty: TypeRef::Instance(i),
            field_regs: vec![Reg(i), Reg(i)],
        });
    }
    // v7: the loop passes a copy of the top record in its own argument register (k + 1), so the record in r(k)
    // survives every call.
    let top = code.len() as u32;
    code.push(Instr::Move {
        dst: Reg(k + 1),
        src: Reg(k),
    });
    code.push(call(0, k + 1, 1, k + 2, vec![]));
    code.push(Instr::Jump {
        target: CodeOffset(top),
    });
    let main = func("main", vec![], vec![], prim(PrimTy::Unit), k + 3, code);
    m.functions = vec![f, main];
    m
}

#[test]
fn verified_signature_matches_the_frozen_universe_resolution() {
    // The witness's concrete signature of a non-generic function is exactly what resolving its closed types
    // in the frozen universe gives; a generic function has none.
    let m = shared_signature_loop(13);
    let host = NativeHost::new();
    let reg = host.registry();
    let __imp8 = crate::test_imported(&m, &reg);
    let v = verify(&__imp8, &reg).expect("verifies");
    let resolver = v.type_resolver();
    let (params, ret) = v.closed_signature(FuncIdx(0)).expect("non-generic");
    assert_eq!(
        params,
        &[resolver.resolve(&m.functions[0].params_ty[0]).unwrap()][..]
    );
    assert_eq!(params, &[ValTy::Composite(12)][..]);
    assert_eq!(ret, ValTy::Composite(12));
    let g = BytecodeModule {
        functions: vec![id_fn()],
        ..BytecodeModule::new()
    };
    let __imp9 = crate::test_imported(&g, &reg);
    let vg = verify(&__imp9, &reg).expect("verifies");
    assert_eq!(vg.closed_signature(FuncIdx(0)), None);
    assert_eq!(vg.closed_signature(FuncIdx(7)), None);
}

#[test]
fn non_generic_call_cost_does_not_grow_with_signature_size() {
    // Repeated calls of a non-generic function whose parameter and return types are 16,383-node closed types
    // (k = 13) do the same per-step work as calls of `f(x: Int) -> Int`: the boundary check compares against the verified signature
    // instead of re-resolving the closed type at every call and return. Both runs stop at the same step
    // budget; before the fix the large signature took thousands of times longer for the same steps. The
    // bound below (20×) leaves ample room for timing noise.
    let host = NativeHost::new();
    let reg = host.registry();
    let lim = Limits {
        steps: crate::StepPolicy::finite(100_000).expect("supported step budget"),
        ..Limits::default()
    };
    let time = |k: u32| {
        let m = shared_signature_loop(k);
        let __imp10 = crate::test_imported(&m, &reg);
        let v = verify(&__imp10, &reg).expect("verifies");
        let t = std::time::Instant::now();
        let r = crate::run(&v, &host, &mut std::io::sink(), &lim);
        assert_eq!(r.err(), Some(VmError::StepBudgetExceeded { max: 100_000 }));
        t.elapsed()
    };
    let control = time(0).max(std::time::Duration::from_millis(5));
    let large = time(13);
    assert!(
        large < control * 20,
        "large signature {large:?} vs control {control:?}"
    );
}
