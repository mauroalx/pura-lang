//! Format v6 verifier tests: the cleanup-shape analysis (underflow, pending entries at return, path agreement, the
//! depth limit and its configuration), cleanup entry typing (closure bodies, disposal operands, run contexts, error
//! aggregation), the native catalog's consistency, the intrinsic `Option`/`Result` definitions, module-relative native
//! return resolution, and transitive handle confinement — every confinement rule on directly constructed modules
//! **and** on the same modules after an encode/decode round trip.

use crate::verify::{verify_impl, PhaseStats};
use crate::*;

// ---- Catalog and module scaffolding ---------------------------------------------------------------------------------

// Native 0 is a variadic `print`-like native.
const PRINT: u32 = 0;
const RAW_OPEN: u32 = 1; // fn() -> Handle(0)
const OPEN: u32 = 2; // fn(Str) -> Result<Handle(0), Error>
const OPEN_OPT: u32 = 3; // fn(Str) -> Option<Handle(0)>
const CLOSE: u32 = 4; // fn(Handle(0)) -> Result<Unit, Error>   (disposer of handle type 0, fallible)
const LOCK: u32 = 5; // fn() -> Handle(1)
const UNLOCK: u32 = 6; // fn(Handle(1)) -> Unit                   (disposer of handle type 1, infallible)
const MK_ERROR: u32 = 7; // fn() -> Error

fn sig(arity: NativeArity, ret: NativeRet) -> NativeSig {
    NativeSig {
        arity,
        ret,
        arg_caps: CapabilityBits::empty(),
    }
}

fn catalog_parts() -> (Vec<NativeSig>, Vec<HandleTypeSig>) {
    let h0 = ValTy::Handle(0);
    let sigs = vec![
        NativeSig {
            arity: NativeArity::AtLeast(0),
            ret: NativeRet::Val(ValTy::Unit),
            arg_caps: CapabilityBits::PRINTABLE,
        },
        sig(NativeArity::Fixed(0), NativeRet::Val(h0)),
        sig(NativeArity::Fixed(1), NativeRet::Result(h0, ValTy::Error)),
        sig(NativeArity::Fixed(1), NativeRet::Option(h0)),
        sig(
            NativeArity::Fixed(1),
            NativeRet::Result(ValTy::Unit, ValTy::Error),
        ),
        sig(NativeArity::Fixed(0), NativeRet::Val(ValTy::Handle(1))),
        sig(NativeArity::Fixed(1), NativeRet::Val(ValTy::Unit)),
        sig(NativeArity::Fixed(0), NativeRet::Val(ValTy::Error)),
    ];
    let handles = vec![
        HandleTypeSig {
            disposer: CLOSE,
            fallible: true,
        },
        HandleTypeSig {
            disposer: UNLOCK,
            fallible: false,
        },
    ];
    (sigs, handles)
}

fn catalog() -> NativeRegistry {
    let (s, h) = catalog_parts();
    NativeRegistry::from_parts(s, h)
}

fn unit() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Unit)
}
fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
}
fn error() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Error)
}
fn handle(id: u16) -> TypeExpr {
    TypeExpr::Prim(PrimTy::Handle(id))
}
fn app(base: u32, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::App { base, args }
}
fn result_unit_error() -> TypeExpr {
    app(RESULT_DEF, vec![unit(), error()])
}

const OPTION_DEF: u32 = 0;
const RESULT_DEF: u32 = 1;
const BOX_DEF: u32 = 2;

fn option_def() -> TypeDef {
    TypeDef::Enum {
        name: "Option".into(),
        params: vec![CapabilityBits::empty()],
        variants: vec![
            EnumVariant {
                name: "None".into(),
                payloads: vec![],
            },
            EnumVariant {
                name: "Some".into(),
                payloads: vec![TypeExpr::Param(0)],
            },
        ],
        intrinsic: Some(Intrinsic::Option),
    }
}

fn result_def() -> TypeDef {
    TypeDef::Enum {
        name: "Result".into(),
        params: vec![CapabilityBits::empty(), CapabilityBits::empty()],
        variants: vec![
            EnumVariant {
                name: "Ok".into(),
                payloads: vec![TypeExpr::Param(0)],
            },
            EnumVariant {
                name: "Err".into(),
                payloads: vec![TypeExpr::Param(1)],
            },
        ],
        intrinsic: Some(Intrinsic::Result),
    }
}

fn box_def() -> TypeDef {
    TypeDef::Record {
        name: "Box".into(),
        params: vec![CapabilityBits::empty()],
        fields: vec![("v".into(), TypeExpr::Param(0))],
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    }
}

fn inst(base: u32, args: Vec<ClosedArg>) -> ClosedEntry {
    ClosedEntry::Instance(InstanceEntry { base, args })
}
fn p(t: PrimTy) -> ClosedArg {
    ClosedArg::Prim(t)
}

/// Closed entry 0: `Result<Unit, Error>`; 1: `Result<Handle(0), Error>`; 2: `Option<Handle(0)>`.
const C_RES_UNIT: u32 = 0;
const C_RES_H0: u32 = 1;
const C_OPT_H0: u32 = 2;

fn base_closed() -> Vec<ClosedEntry> {
    vec![
        inst(RESULT_DEF, vec![p(PrimTy::Unit), p(PrimTy::Error)]),
        inst(RESULT_DEF, vec![p(PrimTy::Handle(0)), p(PrimTy::Error)]),
        inst(OPTION_DEF, vec![p(PrimTy::Handle(0))]),
    ]
}

fn func(
    name: &str,
    params: Vec<TypeExpr>,
    ret: TypeExpr,
    regs: u32,
    code: Vec<Instr>,
) -> FunctionChunk {
    let mut f = FunctionChunk::new(name, params.len() as u16);
    f.params_ty = params;
    f.ret_ty = ret;
    f.num_registers = regs;
    f.code = code;
    f
}

fn closure_body(ret: TypeExpr, code: Vec<Instr>) -> FunctionChunk {
    let mut f = func("cleanup", vec![], ret, 2, code);
    f.kind = FunctionKind::ClosureBody;
    f
}

/// A module over the intrinsic `Option`/`Result` and a user `Box<T>`, the base closed table, and `funcs`.
fn module(funcs: Vec<FunctionChunk>) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.type_defs = vec![option_def(), result_def(), box_def()];
    m.closed = base_closed();
    m.functions = funcs;
    m
}

fn r(i: u32) -> Reg {
    Reg(i)
}
fn native(n: u32, base: u32, argc: u16, dst: u32) -> Instr {
    Instr::CallNative {
        native: NativeIdx(n),
        base: r(base),
        argc,
        dst: r(dst),
    }
}
fn push_dispose(h: u32, ty: u16) -> Instr {
    Instr::CleanupPushDispose { handle: r(h), ty }
}
fn push_closure(func: u32) -> Instr {
    Instr::CleanupPushClosure {
        func: FuncIdx(func),
        targs: vec![],
        caps: vec![],
    }
}
fn run(dst: u32) -> Instr {
    Instr::CleanupRun {
        dst: r(dst),
        ctx: None,
    }
}
fn ret_unit() -> Instr {
    Instr::Return { src: None }
}
fn ret(src: u32) -> Instr {
    Instr::Return { src: Some(r(src)) }
}

fn verify_with(
    m: &BytecodeModule,
    reg: &NativeRegistry,
    limits: &VerifyLimits,
) -> Result<(), VerifyError> {
    let mut st = PhaseStats::default();
    verify_impl(&crate::test_imported(m, reg), reg, limits, &mut st).map(|_| ())
}

/// Verifies `m` directly **and** after an encode/decode round trip (which must reproduce the module exactly); both
/// outcomes must agree, and the common outcome is returned.
fn check(m: &BytecodeModule) -> Result<(), VerifyError> {
    check_limits(m, &VerifyLimits::default())
}

fn check_limits(m: &BytecodeModule, limits: &VerifyLimits) -> Result<(), VerifyError> {
    let reg = catalog();
    let direct = verify_with(m, &reg, limits);
    let bytes = crate::encode(m).expect("test modules are encodable");
    let back = crate::decode(&bytes).expect("an encoded module decodes");
    assert_eq!(
        crate::encode(&back).expect("re-encodable"),
        bytes,
        "the round trip reproduces the module's exact encoding"
    );
    let decoded = verify_with(&back, &reg, limits);
    assert_eq!(direct, decoded, "direct and decoded verification agree");
    direct
}

fn err(m: &BytecodeModule) -> VerifyError {
    check(m).expect_err("the module must be rejected")
}

fn ok(m: &BytecodeModule) {
    assert_eq!(check(m), Ok(()));
}

fn confinement(what: &'static str) -> VerifyError {
    VerifyError::HandleConfinement { what }
}

fn entry_type(pc: u32, what: &'static str) -> VerifyError {
    VerifyError::CleanupEntryType { func: 0, pc, what }
}

// ---- Cleanup shapes --------------------------------------------------------------------------------------------------

#[test]
fn infallible_disposal_runs_to_unit() {
    // lock → push dispose(Handle(1)) → run → Unit. The run result is `Unit`: returning it from a `Unit` function is
    // accepted, from a `Result<Unit, Error>` function rejected.
    let code = |last: Instr| vec![native(LOCK, 0, 0, 0), push_dispose(0, 1), run(1), last];
    ok(&module(vec![func("main", vec![], unit(), 2, code(ret(1)))]));
    assert_eq!(
        err(&module(vec![func(
            "main",
            vec![],
            result_unit_error(),
            2,
            code(ret(1))
        )])),
        VerifyError::ReturnTypeMismatch {
            func: 0,
            pc: 3,
            expected: "composite",
            found: "Unit"
        }
    );
}

#[test]
fn fallible_disposal_runs_to_result_unit_error() {
    let code = |last: Instr| vec![native(RAW_OPEN, 0, 0, 0), push_dispose(0, 0), run(1), last];
    ok(&module(vec![func(
        "main",
        vec![],
        result_unit_error(),
        2,
        code(ret(1)),
    )]));
    assert_eq!(
        err(&module(vec![func("main", vec![], unit(), 2, code(ret(1)))])),
        VerifyError::ReturnTypeMismatch {
            func: 0,
            pc: 3,
            expected: "Unit",
            found: "composite"
        }
    );
}

#[test]
fn fallible_disposal_needs_the_disposer_result_in_the_module() {
    // Without the closed `Result<Unit, Error>` the disposer's return does not resolve: the push is rejected (not a
    // runtime failure of an accepted module).
    let mut m = module(vec![func(
        "main",
        vec![],
        unit(),
        2,
        vec![
            native(RAW_OPEN, 0, 0, 0),
            push_dispose(0, 0),
            run(1),
            ret_unit(),
        ],
    )]);
    m.closed = vec![
        inst(RESULT_DEF, vec![p(PrimTy::Handle(0)), p(PrimTy::Error)]),
        inst(OPTION_DEF, vec![p(PrimTy::Handle(0))]),
    ];
    assert_eq!(
        err(&m),
        entry_type(
            1,
            "the disposer's return type has no closed instance in the module"
        )
    );
}

#[test]
fn disposal_type_and_operand_are_checked() {
    // An undeclared handle type (structural, even unreachable code).
    let m = module(vec![func(
        "main",
        vec![],
        unit(),
        2,
        vec![ret_unit(), push_dispose(0, 2)],
    )]);
    assert_eq!(
        err(&m),
        entry_type(
            1,
            "disposal of a handle type the native catalog does not declare"
        )
    );
    // A handle of another handle type, and a non-handle operand.
    for producer in [native(LOCK, 0, 0, 0), native(MK_ERROR, 0, 0, 0)] {
        let m = module(vec![func(
            "main",
            vec![],
            unit(),
            2,
            vec![producer, push_dispose(0, 0), run(1), ret_unit()],
        )]);
        assert_eq!(
            err(&m),
            entry_type(
                1,
                "disposal operand is not a handle of the entry's handle type"
            )
        );
    }
}

#[test]
fn run_without_entry_is_underflow() {
    let m = module(vec![func(
        "main",
        vec![],
        unit(),
        1,
        vec![run(0), ret_unit()],
    )]);
    assert_eq!(err(&m), VerifyError::CleanupUnderflow { func: 0, pc: 0 });
    // Popping one more than pushed.
    let m = module(vec![func(
        "main",
        vec![],
        unit(),
        2,
        vec![
            native(LOCK, 0, 0, 0),
            push_dispose(0, 1),
            run(1),
            run(1),
            ret_unit(),
        ],
    )]);
    assert_eq!(err(&m), VerifyError::CleanupUnderflow { func: 0, pc: 3 });
}

#[test]
fn return_with_pending_entries_is_rejected() {
    let m = module(vec![func(
        "main",
        vec![],
        unit(),
        1,
        vec![native(LOCK, 0, 0, 0), push_dispose(0, 1), ret_unit()],
    )]);
    assert_eq!(
        err(&m),
        VerifyError::CleanupPendingAtReturn { func: 0, pc: 2 }
    );
}

#[test]
fn paths_must_agree_on_the_cleanup_shape() {
    // Depth disagreement: one path registers an entry, the other does not; they join at pc 4.
    let mut m = module(vec![func(
        "main",
        vec![],
        unit(),
        2,
        vec![
            native(LOCK, 0, 0, 0),
            Instr::LoadConst {
                dst: r(1),
                k: ConstIdx(0),
            },
            Instr::JumpIfFalse {
                cond: r(1),
                target: CodeOffset(4),
            },
            push_dispose(0, 1),
            ret_unit(),
        ],
    )]);
    m.consts.intern(Const::Bool(true));
    assert_eq!(
        err(&m),
        VerifyError::CleanupShapeMismatch { func: 0, pc: 4 }
    );

    // Kind disagreement at equal depth: an infallible entry on one path, a fallible one on the other.
    let mut m = module(vec![func(
        "main",
        vec![],
        unit(),
        4,
        vec![
            native(LOCK, 0, 0, 0),
            native(RAW_OPEN, 0, 0, 1),
            Instr::LoadConst {
                dst: r(2),
                k: ConstIdx(0),
            },
            Instr::JumpIfFalse {
                cond: r(2),
                target: CodeOffset(6),
            },
            push_dispose(0, 1),
            Instr::Jump {
                target: CodeOffset(7),
            },
            push_dispose(1, 0),
            run(3),
            ret_unit(),
        ],
    )]);
    m.consts.intern(Const::Bool(true));
    assert_eq!(
        err(&m),
        VerifyError::CleanupShapeMismatch { func: 0, pc: 7 }
    );

    // The same two paths registering the same kind join cleanly.
    let mut m = module(vec![func(
        "main",
        vec![],
        unit(),
        4,
        vec![
            native(LOCK, 0, 0, 0),
            native(LOCK, 0, 0, 1),
            Instr::LoadConst {
                dst: r(2),
                k: ConstIdx(0),
            },
            Instr::JumpIfFalse {
                cond: r(2),
                target: CodeOffset(6),
            },
            push_dispose(0, 1),
            Instr::Jump {
                target: CodeOffset(7),
            },
            push_dispose(1, 1),
            run(3),
            ret_unit(),
        ],
    )]);
    m.consts.intern(Const::Bool(true));
    ok(&m);
}

/// `n` nested pushes of the lock handle followed by `n` runs.
fn nested(n: u32) -> BytecodeModule {
    let mut code = vec![native(LOCK, 0, 0, 0)];
    code.extend((0..n).map(|_| push_dispose(0, 1)));
    code.extend((0..n).map(|_| run(1)));
    code.push(ret_unit());
    module(vec![func("main", vec![], unit(), 2, code)])
}

#[test]
fn cleanup_depth_limit_boundaries() {
    let limits = |d: u32| VerifyLimits {
        max_cleanup_depth: d,
        ..VerifyLimits::default()
    };
    // Exactly the limit is accepted; one more is rejected at the push that exceeds it (pc = 1 + limit).
    for d in [1u32, 2, 17] {
        assert_eq!(check_limits(&nested(d), &limits(d)), Ok(()));
        assert_eq!(
            check_limits(&nested(d + 1), &limits(d)),
            Err(VerifyError::CleanupDepthExceeded { func: 0, pc: 1 + d })
        );
    }
    // Zero: no entry may be registered; a module without cleanup instructions is unaffected.
    assert_eq!(
        check_limits(&nested(1), &limits(0)),
        Err(VerifyError::CleanupDepthExceeded { func: 0, pc: 1 })
    );
    assert_eq!(check_limits(&nested(0), &limits(0)), Ok(()));
    // The default (256).
    assert_eq!(VerifyLimits::default().max_cleanup_depth, 256);
    assert_eq!(check(&nested(256)), Ok(()));
    assert_eq!(
        check(&nested(257)),
        Err(VerifyError::CleanupDepthExceeded { func: 0, pc: 257 })
    );
    // The supported ceiling (4096) is usable.
    assert_eq!(
        check_limits(&nested(4096), &limits(MAX_SUPPORTED_CLEANUP_DEPTH)),
        Ok(())
    );
}

#[test]
fn cleanup_depth_above_the_ceiling_is_rejected_before_module_work() {
    // A module that is itself malformed (empty code) proves the configuration is rejected first, never clamped.
    let mut m = module(vec![func("main", vec![], unit(), 1, vec![])]);
    m.functions[0].code.clear();
    let limits = VerifyLimits {
        max_cleanup_depth: MAX_SUPPORTED_CLEANUP_DEPTH + 1,
        ..VerifyLimits::default()
    };
    assert_eq!(
        verify_with(&m, &catalog(), &limits),
        Err(VerifyError::UnsupportedLimit {
            what: "max_cleanup_depth",
            configured: u64::from(MAX_SUPPORTED_CLEANUP_DEPTH) + 1,
            supported_max: u64::from(MAX_SUPPORTED_CLEANUP_DEPTH),
        })
    );
    let limits = VerifyLimits {
        max_cleanup_depth: u32::MAX,
        ..VerifyLimits::default()
    };
    assert_eq!(
        verify_with(&m, &catalog(), &limits),
        Err(VerifyError::UnsupportedLimit {
            what: "max_cleanup_depth",
            configured: u64::from(u32::MAX),
            supported_max: u64::from(MAX_SUPPORTED_CLEANUP_DEPTH),
        })
    );
}

#[test]
fn shape_analysis_work_is_charged_to_the_fixpoint_budget() {
    // The same module verifies with enough fixpoint work and fails closed (a resource error, never acceptance) with
    // too little.
    let m = nested(64);
    assert_eq!(check(&m), Ok(()));
    let limits = VerifyLimits {
        max_fixpoint_work: 64,
        ..VerifyLimits::default()
    };
    assert_eq!(
        check_limits(&m, &limits),
        Err(VerifyError::ResourceLimitExceeded {
            what: "cleanup-shape analysis work",
        })
    );
}

// ---- Cleanup closures ------------------------------------------------------------------------------------------------

#[test]
fn cleanup_closures_return_unit_or_result_unit_error() {
    // Infallible body: the run result is `Unit`.
    let m = module(vec![
        func(
            "main",
            vec![],
            unit(),
            1,
            vec![push_closure(1), run(0), ret(0)],
        ),
        closure_body(unit(), vec![ret_unit()]),
    ]);
    ok(&m);
    // Fallible body: the run result is `Result<Unit, Error>`.
    let m = module(vec![
        func(
            "main",
            vec![],
            result_unit_error(),
            1,
            vec![push_closure(1), run(0), ret(0)],
        ),
        closure_body(
            result_unit_error(),
            vec![
                Instr::NewEnum {
                    dst: r(0),
                    ty: TypeRef::Instance(C_RES_UNIT),
                    variant: 0,
                    arg_regs: vec![r(1)],
                },
                ret(0),
            ],
        ),
    ]);
    let mut m = m;
    m.functions[1].code.insert(
        0,
        Instr::LoadConst {
            dst: r(1),
            k: ConstIdx(0),
        },
    );
    m.consts.intern(Const::Unit);
    ok(&m);
    // Any other return type is rejected at the push.
    let m = module(vec![
        func(
            "main",
            vec![],
            unit(),
            1,
            vec![push_closure(1), run(0), ret_unit()],
        ),
        closure_body(
            int(),
            vec![
                Instr::LoadConst {
                    dst: r(0),
                    k: ConstIdx(0),
                },
                ret(0),
            ],
        ),
    ]);
    let mut m = m;
    m.consts.intern(Const::Int(1));
    assert_eq!(
        err(&m),
        entry_type(
            0,
            "a cleanup closure must return Unit or Result<Unit, Error>"
        )
    );
}

#[test]
fn cleanup_closure_targets_are_zero_parameter_closure_bodies() {
    let mut with_param = closure_body(unit(), vec![ret_unit()]);
    with_param.params_ty = vec![int()];
    with_param.arity = 1;
    let m = module(vec![
        func(
            "main",
            vec![],
            unit(),
            1,
            vec![push_closure(1), run(0), ret_unit()],
        ),
        with_param,
    ]);
    assert_eq!(
        err(&m),
        entry_type(0, "a cleanup closure body must take no parameters")
    );
    let m = module(vec![
        func(
            "main",
            vec![],
            unit(),
            1,
            vec![push_closure(1), run(0), ret_unit()],
        ),
        func("plain", vec![], unit(), 1, vec![ret_unit()]),
    ]);
    assert_eq!(err(&m), VerifyError::MakeClosureOnPlain { func: 0, pc: 0 });
}

// ---- Run context and error aggregation ------------------------------------------------------------------------------

#[test]
fn run_context_must_be_an_error() {
    let code = |ctx_producer: Instr| {
        vec![
            native(LOCK, 0, 0, 0),
            ctx_producer,
            push_dispose(0, 1),
            Instr::CleanupRun {
                dst: r(2),
                ctx: Some(r(1)),
            },
            ret_unit(),
        ]
    };
    ok(&module(vec![func(
        "main",
        vec![],
        unit(),
        3,
        code(native(MK_ERROR, 1, 0, 1)),
    )]));
    assert_eq!(
        err(&module(vec![func(
            "main",
            vec![],
            unit(),
            3,
            code(native(LOCK, 1, 0, 1))
        )])),
        entry_type(3, "cleanup-run context is not an Error")
    );
}

#[test]
fn error_aggregation_takes_and_yields_errors() {
    let code = |second: Instr| {
        vec![
            native(MK_ERROR, 0, 0, 0),
            second,
            Instr::ErrAppend {
                dst: r(2),
                primary: r(0),
                secondary: r(1),
            },
            ret(2),
        ]
    };
    ok(&module(vec![func(
        "main",
        vec![],
        error(),
        3,
        code(native(MK_ERROR, 1, 0, 1)),
    )]));
    // The result is an `Error`, not `Unit`.
    assert_eq!(
        err(&module(vec![func(
            "main",
            vec![],
            unit(),
            3,
            code(native(MK_ERROR, 1, 0, 1))
        )])),
        VerifyError::ReturnTypeMismatch {
            func: 0,
            pc: 3,
            expected: "Unit",
            found: "Error"
        }
    );
    assert_eq!(
        err(&module(vec![func(
            "main",
            vec![],
            error(),
            3,
            code(native(LOCK, 1, 0, 1))
        )])),
        entry_type(2, "error aggregation operand is not an Error")
    );
}

// ---- Native catalog ----------------------------------------------------------------------------------------------------

fn trivial() -> BytecodeModule {
    module(vec![func("main", vec![], unit(), 1, vec![ret_unit()])])
}

/// A mutation of the catalog parts.
type Mutation = Box<dyn Fn(&mut Vec<NativeSig>, &mut Vec<HandleTypeSig>)>;

#[test]
fn the_native_catalog_is_validated_before_module_work() {
    let malformed = |what: &'static str| Err(VerifyError::NativeCatalogMalformed { what });
    let leaf = "a native return leaf is module-relative or names an undeclared handle type";
    let disposer = "a handle type's disposer does not take one argument and return Unit or Result<Unit, Error> \
                    as its fallibility declares";
    let cases: Vec<(Mutation, &str)> = vec![
        (
            Box::new(|s, _| s[0].ret = NativeRet::Val(ValTy::Composite(0))),
            leaf,
        ),
        (
            Box::new(|s, _| s[0].ret = NativeRet::Val(ValTy::Func(0))),
            leaf,
        ),
        (
            Box::new(|s, _| s[0].ret = NativeRet::Option(ValTy::Cell)),
            leaf,
        ),
        (
            Box::new(|s, _| s[0].ret = NativeRet::Result(ValTy::Int, ValTy::Composite(1))),
            leaf,
        ),
        (
            Box::new(|s, _| s[0].ret = NativeRet::Val(ValTy::Handle(2))),
            leaf,
        ),
        (
            Box::new(|_, h| h[0].disposer = 99),
            "a handle type's disposer is not a declared native",
        ),
        (
            Box::new(|s, _| s[CLOSE as usize].arity = NativeArity::Fixed(2)),
            disposer,
        ),
        (
            Box::new(|s, _| s[CLOSE as usize].arity = NativeArity::AtLeast(1)),
            disposer,
        ),
        (Box::new(|_, h| h[0].fallible = false), disposer),
        (Box::new(|_, h| h[1].fallible = true), disposer),
        (
            Box::new(|s, _| s[CLOSE as usize].ret = NativeRet::Result(ValTy::Int, ValTy::Error)),
            disposer,
        ),
    ];
    // An otherwise malformed module (empty code) shows the catalog is checked first.
    let mut bad_module = trivial();
    bad_module.functions[0].code.clear();
    for (mutate, what) in cases {
        let (mut s, mut h) = catalog_parts();
        mutate(&mut s, &mut h);
        let reg = NativeRegistry::from_parts(s, h);
        assert_eq!(
            verify_with(&trivial(), &reg, &VerifyLimits::default()),
            malformed(what)
        );
        assert_eq!(
            verify_with(&bad_module, &reg, &VerifyLimits::default()),
            malformed(what)
        );
    }
    // The well-formed catalog: a handle leaf naming the last declared type is accepted.
    assert_eq!(
        verify_with(&trivial(), &catalog(), &VerifyLimits::default()),
        Ok(())
    );
}

// ---- Intrinsic definitions ------------------------------------------------------------------------------------------

#[test]
fn intrinsic_definitions_have_their_exact_shape() {
    let shape = VerifyError::IntrinsicMalformed {
        what: "an intrinsic definition does not have its exact shape",
    };
    let mutate = |f: &dyn Fn(&mut Vec<TypeDef>)| {
        let mut m = trivial();
        f(&mut m.type_defs);
        m.closed.clear();
        check(&m)
    };
    // A second marker of the same kind.
    let twice = mutate(&|d| {
        let mut o = option_def();
        if let TypeDef::Enum { name, .. } = &mut o {
            *name = "Option2".into();
        }
        d.push(o);
    });
    assert_eq!(
        twice,
        Err(VerifyError::IntrinsicMalformed {
            what: "an intrinsic marker occurs twice",
        })
    );
    let enum_mut = |i: usize, f: &dyn Fn(&mut Vec<CapabilityBits>, &mut Vec<EnumVariant>)| {
        mutate(&|d| {
            if let TypeDef::Enum {
                params, variants, ..
            } = &mut d[i]
            {
                f(params, variants);
            }
        })
    };
    // Variants swapped, renamed, payload changed, an extra variant, a bounded or extra parameter.
    assert_eq!(enum_mut(0, &|_, v| v.swap(0, 1)), Err(shape.clone()));
    assert_eq!(
        enum_mut(0, &|_, v| v[1].name = "Just".into()),
        Err(shape.clone())
    );
    assert_eq!(
        enum_mut(0, &|_, v| v[1].payloads = vec![int()]),
        Err(shape.clone())
    );
    assert_eq!(
        enum_mut(0, &|_, v| v.push(EnumVariant {
            name: "Other".into(),
            payloads: vec![],
        })),
        Err(shape.clone())
    );
    assert_eq!(
        enum_mut(0, &|p, _| p[0] = CapabilityBits::EQUATABLE),
        Err(shape.clone())
    );
    assert_eq!(
        enum_mut(1, &|_, v| {
            v[0].payloads = vec![TypeExpr::Param(1)];
            v[1].payloads = vec![TypeExpr::Param(0)];
        }),
        Err(shape.clone())
    );
    assert_eq!(
        enum_mut(1, &|p, _| p.push(CapabilityBits::empty())),
        Err(shape)
    );
    // The exact shapes are accepted.
    assert_eq!(mutate(&|_| {}), Ok(()));
}

// ---- Native return resolution -----------------------------------------------------------------------------------------

#[test]
fn native_option_and_result_returns_resolve_per_module() {
    let call = |n: u32| {
        let mut m = module(vec![func(
            "main",
            vec![],
            unit(),
            2,
            vec![
                Instr::LoadConst {
                    dst: r(0),
                    k: ConstIdx(0),
                },
                native(n, 0, 1, 1),
                ret_unit(),
            ],
        )]);
        m.consts.intern(Const::Str("f".into()));
        m
    };
    ok(&call(OPEN));
    ok(&call(OPEN_OPT));
    // Without the matching closed instance the call is rejected.
    let unresolved = VerifyError::NativeReturnUnresolved { func: 0, pc: 1 };
    let mut m = call(OPEN);
    m.closed.remove(C_RES_H0 as usize);
    assert_eq!(err(&m), unresolved);
    let mut m = call(OPEN_OPT);
    m.closed.truncate(C_OPT_H0 as usize);
    assert_eq!(err(&m), unresolved);
    // Without the intrinsic definition at all (an ordinary enum of the same shape does not count).
    let mut m = call(OPEN);
    if let TypeDef::Enum { intrinsic, .. } = &mut m.type_defs[RESULT_DEF as usize] {
        *intrinsic = None;
    }
    // (The handle-bearing entries would no longer be wrappers; only `Result<Unit, Error>` is kept.)
    m.closed.truncate(1);
    assert_eq!(err(&m), unresolved);
}

#[test]
fn acquisition_wrappers_live_in_registers_and_yield_handles() {
    // open → Result<Handle(0), Error>; the tag and the `Ok` payload are extracted; the handle is moved, borrowed by a
    // call whose parameter is exactly `Handle(0)`, registered for disposal and disposed. v7: the call's argument window
    // (base r5) overlaps the callee's window and is invalidated by the call, so the borrowed handle is passed in its own
    // argument register (a copy of r4, as the compiler lowers an argument) and r4 stays valid below the window for the
    // disposal registration after the call (`v7_a_handle_passed_in_its_home_register_is_invalidated_by_the_call`
    // pins the rejected v6 shape).
    let mut m = module(vec![
        func(
            "main",
            vec![],
            result_unit_error(),
            6,
            vec![
                Instr::LoadConst {
                    dst: r(0),
                    k: ConstIdx(0),
                },
                native(OPEN, 0, 1, 1),
                Instr::GetTag {
                    dst: r(2),
                    src: r(1),
                },
                Instr::GetPayload {
                    dst: r(3),
                    src: r(1),
                    variant: 0,
                    slot: 0,
                },
                Instr::Move {
                    dst: r(4),
                    src: r(3),
                },
                Instr::Move {
                    dst: r(5),
                    src: r(4),
                },
                Instr::Call {
                    func: FuncIdx(1),
                    targs: vec![],
                    base: r(5),
                    argc: 1,
                    dst: r(5),
                },
                push_dispose(4, 0),
                run(5),
                ret(5),
            ],
        ),
        func("borrow", vec![handle(0)], unit(), 1, vec![ret_unit()]),
    ]);
    m.consts.intern(Const::Str("f".into()));
    ok(&m);
}

#[test]
fn v7_a_handle_passed_in_its_home_register_is_invalidated_by_the_call() {
    // The v6 shape of the test above: the handle's own register r4 is the call's argument window base, and it is
    // registered for disposal after the call. Under v7 the callee's window overlapped r4, so the read is rejected —
    // by the dedicated diagnostic, at the registration, for r4.
    let mut m = module(vec![
        func(
            "main",
            vec![],
            result_unit_error(),
            6,
            vec![
                Instr::LoadConst {
                    dst: r(0),
                    k: ConstIdx(0),
                },
                native(OPEN, 0, 1, 1),
                Instr::GetPayload {
                    dst: r(3),
                    src: r(1),
                    variant: 0,
                    slot: 0,
                },
                Instr::Move {
                    dst: r(4),
                    src: r(3),
                },
                Instr::Call {
                    func: FuncIdx(1),
                    targs: vec![],
                    base: r(4),
                    argc: 1,
                    dst: r(5),
                },
                push_dispose(4, 0),
                run(5),
                ret(5),
            ],
        ),
        func("borrow", vec![handle(0)], unit(), 1, vec![ret_unit()]),
    ]);
    m.consts.intern(Const::Str("f".into()));
    assert_eq!(
        err(&m),
        VerifyError::ReadAfterCallWindow {
            func: 0,
            pc: 5,
            reg: 4
        }
    );
}

// ---- Transitive confinement (each rule, direct and decoded) -----------------------------------------------------------

#[test]
fn confinement_type_definitions() {
    let mut m = trivial();
    m.type_defs.push(TypeDef::Record {
        name: "Bad".into(),
        params: vec![],
        fields: vec![("h".into(), handle(0))],
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    });
    assert_eq!(err(&m), confinement("a type definition mentions a handle"));
    let mut m = trivial();
    m.type_defs.push(TypeDef::Enum {
        name: "Bad".into(),
        params: vec![],
        variants: vec![EnumVariant {
            name: "V".into(),
            payloads: vec![app(OPTION_DEF, vec![handle(1)])],
        }],
        intrinsic: None,
    });
    assert_eq!(err(&m), confinement("a type definition mentions a handle"));
}

#[test]
fn confinement_closed_entries() {
    let outside = confinement("a closed type contains a handle outside an acquisition wrapper");
    let with_entry = |e: ClosedEntry| {
        let mut m = trivial();
        m.closed.push(e);
        m
    };
    // `Box<Handle>`, `Option<Option<Handle>>`, `Result<Int, Handle>`, `Result<Handle, Int>`.
    assert_eq!(
        err(&with_entry(inst(BOX_DEF, vec![p(PrimTy::Handle(0))]))),
        outside
    );
    assert_eq!(
        err(&with_entry(inst(
            OPTION_DEF,
            vec![ClosedArg::Ref(C_OPT_H0)]
        ))),
        outside
    );
    assert_eq!(
        err(&with_entry(inst(
            RESULT_DEF,
            vec![p(PrimTy::Int), p(PrimTy::Handle(0))]
        ))),
        outside
    );
    assert_eq!(
        err(&with_entry(inst(
            RESULT_DEF,
            vec![p(PrimTy::Handle(0)), p(PrimTy::Int)]
        ))),
        outside
    );
    // A user enum of the wrapper's shape is not a wrapper.
    let mut m = with_entry(inst(3, vec![p(PrimTy::Handle(0))]));
    let mut fake = option_def();
    if let TypeDef::Enum {
        name, intrinsic, ..
    } = &mut fake
    {
        *name = "Maybe".into();
        *intrinsic = None;
    }
    m.type_defs.push(fake);
    assert_eq!(err(&m), outside);
    // The wrappers themselves are accepted (base module).
    ok(&trivial());
}

#[test]
fn confinement_function_type_entries() {
    let fe = |params: Vec<ClosedArg>, ret: ClosedArg| {
        let mut m = trivial();
        m.closed
            .push(ClosedEntry::Func(FuncTypeEntry { params, ret }));
        m
    };
    let bad =
        confinement("a function type carries a handle-bearing value other than a handle parameter");
    // A handle parameter (a borrow) is allowed.
    ok(&fe(vec![p(PrimTy::Handle(0))], p(PrimTy::Unit)));
    assert_eq!(
        err(&fe(vec![ClosedArg::Ref(C_OPT_H0)], p(PrimTy::Unit))),
        bad
    );
    assert_eq!(err(&fe(vec![], p(PrimTy::Handle(0)))), bad);
    assert_eq!(err(&fe(vec![], ClosedArg::Ref(C_RES_H0))), bad);
}

#[test]
fn confinement_function_signatures_captures_and_tables() {
    let with = |f: FunctionChunk| {
        let mut m = trivial();
        m.functions.push(f);
        m
    };
    // A handle parameter is a borrow; a wrapper or other handle-bearing parameter is rejected.
    ok(&with(func(
        "f",
        vec![handle(0)],
        unit(),
        1,
        vec![ret_unit()],
    )));
    assert_eq!(
        err(&with(func(
            "f",
            vec![app(OPTION_DEF, vec![handle(0)])],
            unit(),
            1,
            vec![ret_unit()],
        ))),
        confinement("a function parameter type contains a handle inside another type")
    );
    // No function returns a handle or a wrapper.
    for t in [handle(0), app(RESULT_DEF, vec![handle(0), error()])] {
        assert_eq!(
            err(&with(func("f", vec![], t, 1, vec![ret_unit()]))),
            confinement("a function returns a handle-bearing type")
        );
    }
    // Capture slots.
    let mut body = closure_body(unit(), vec![ret_unit()]);
    body.captures = vec![CaptureSlot {
        kind: CaptureKind::Value,
        ty: handle(1),
    }];
    assert_eq!(
        err(&with(body)),
        confinement("a capture slot holds a handle-bearing type")
    );
    // Open-table entries (of a generic function).
    let mut g = func("g", vec![TypeExpr::Param(0)], unit(), 1, vec![ret_unit()]);
    g.generic_params = vec![CapabilityBits::empty()];
    g.type_exprs = vec![app(BOX_DEF, vec![handle(0)])];
    assert_eq!(
        err(&with(g)),
        confinement("an open type table mentions a handle")
    );
}

#[test]
fn confinement_type_arguments() {
    let mut id = func("id", vec![TypeExpr::Param(0)], unit(), 1, vec![ret_unit()]);
    id.generic_params = vec![CapabilityBits::empty()];
    let caller = |i: Instr| {
        let mut m = module(vec![
            func(
                "main",
                vec![],
                unit(),
                2,
                vec![native(LOCK, 0, 0, 0), i, ret_unit()],
            ),
            id.clone(),
        ]);
        m.closed.push(ClosedEntry::Func(FuncTypeEntry {
            params: vec![p(PrimTy::Handle(1))],
            ret: p(PrimTy::Unit),
        }));
        m
    };
    let bad = confinement("a type argument mentions a handle");
    assert_eq!(
        err(&caller(Instr::Call {
            func: FuncIdx(1),
            targs: vec![handle(1)],
            base: r(0),
            argc: 1,
            dst: r(1),
        })),
        bad
    );
    assert_eq!(
        err(&caller(Instr::MakeFunc {
            dst: r(1),
            func: FuncIdx(1),
            targs: vec![app(OPTION_DEF, vec![handle(1)])],
        })),
        bad
    );
}

#[test]
fn confinement_constructions_and_cells() {
    let bad = confinement("a construction or cell of a handle-bearing type");
    // Constructing a wrapper (only an acquisition native creates one).
    let m = module(vec![func(
        "main",
        vec![],
        unit(),
        2,
        vec![
            native(RAW_OPEN, 0, 0, 0),
            Instr::NewEnum {
                dst: r(1),
                ty: TypeRef::Instance(C_OPT_H0),
                variant: 1,
                arg_regs: vec![r(0)],
            },
            ret_unit(),
        ],
    )]);
    assert_eq!(err(&m), bad);
    // A cell of a wrapper.
    let m = module(vec![func(
        "main",
        vec![],
        unit(),
        3,
        vec![
            Instr::LoadConst {
                dst: r(0),
                k: ConstIdx(0),
            },
            native(OPEN_OPT, 0, 1, 1),
            Instr::CellNew {
                dst: r(2),
                src: r(1),
                ty: TypeRef::Instance(C_OPT_H0),
            },
            ret_unit(),
        ],
    )]);
    let mut m = m;
    m.consts.intern(Const::Str("f".into()));
    assert_eq!(err(&m), bad);
}

/// `fn(Handle(1)) -> Unit`: a function type whose only handle is a borrowed parameter.
fn fn_taking_lock() -> TypeExpr {
    TypeExpr::Func {
        params: vec![handle(1)],
        ret: Box::new(unit()),
    }
}

#[test]
fn function_types_taking_a_handle_are_no_route_for_storing_one() {
    // A closed function type whose only handle is an exact handle parameter is not handle-bearing: a value of it is a
    // function, and holding it holds no handle. Such a value may sit in a register, in a composite (`Box<fn(H)>`, and
    // nested: `Option<Box<fn(H)>>`), be a parameter type of another closed function type, and be called indirectly
    // with a handle as a borrow. Every declarative position that could make it a route for storing or returning a
    // handle stays closed: definition slots, capture slots, cells, function parameters and results, type arguments
    // and open tables reject any type that mentions a handle, `fn(H)` included.
    const C_FN_H1: u32 = 3; // fn(Handle(1)) -> Unit
    const C_BOX_FN: u32 = 4; // Box<fn(Handle(1)) -> Unit>
    const C_OPT_BOX_FN: u32 = 5; // Option<Box<fn(Handle(1)) -> Unit>>
    let with_fn_entries = |funcs: Vec<FunctionChunk>| {
        let mut m = module(funcs);
        m.closed.push(ClosedEntry::Func(FuncTypeEntry {
            params: vec![p(PrimTy::Handle(1))],
            ret: p(PrimTy::Unit),
        }));
        m.closed.push(inst(BOX_DEF, vec![ClosedArg::Ref(C_FN_H1)]));
        m.closed
            .push(inst(OPTION_DEF, vec![ClosedArg::Ref(C_BOX_FN)]));
        // A higher-order entry taking such a function: no handle in its values either.
        m.closed.push(ClosedEntry::Func(FuncTypeEntry {
            params: vec![ClosedArg::Ref(C_FN_H1)],
            ret: p(PrimTy::Unit),
        }));
        m
    };
    let use_lock = || func("use_lock", vec![handle(1)], unit(), 1, vec![ret_unit()]);
    // Accepted: lock; f := use_lock; b := Box { v: f }; o := Some(b); g := b.v; g(lock) (a borrow); dispose the lock.
    let accepted = with_fn_entries(vec![
        func(
            "main",
            vec![],
            unit(),
            7,
            vec![
                native(LOCK, 0, 0, 0),
                Instr::MakeFunc {
                    dst: r(1),
                    func: FuncIdx(1),
                    targs: vec![],
                },
                Instr::NewRecord {
                    dst: r(2),
                    ty: TypeRef::Instance(C_BOX_FN),
                    field_regs: vec![r(1)],
                },
                Instr::NewEnum {
                    dst: r(3),
                    ty: TypeRef::Instance(C_OPT_BOX_FN),
                    variant: 1,
                    arg_regs: vec![r(2)],
                },
                Instr::GetField {
                    dst: r(4),
                    src: r(2),
                    field_idx: 0,
                },
                Instr::Move {
                    dst: r(5),
                    src: r(0),
                },
                Instr::CallIndirect {
                    base: r(5),
                    argc: 1,
                    callee: r(4),
                },
                push_dispose(0, 1),
                run(6),
                ret_unit(),
            ],
        ),
        use_lock(),
    ]);
    ok(&accepted);

    let mentions = confinement("a type definition mentions a handle");
    // A user definition slot of type `fn(H)`.
    let mut m = with_fn_entries(vec![use_lock()]);
    m.type_defs.push(TypeDef::Record {
        name: "Holder".into(),
        params: vec![],
        fields: vec![("f".into(), fn_taking_lock())],
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    });
    assert_eq!(err(&m), mentions);
    // A closure environment: a capture slot of type `fn(H)`, or of `Box<fn(H)>`.
    for ty in [fn_taking_lock(), app(BOX_DEF, vec![fn_taking_lock()])] {
        let mut body = closure_body(unit(), vec![ret_unit()]);
        body.captures = vec![CaptureSlot {
            kind: CaptureKind::Value,
            ty,
        }];
        assert_eq!(
            err(&with_fn_entries(vec![use_lock(), body])),
            confinement("a capture slot holds a handle-bearing type")
        );
    }
    // A cell of `fn(H)` or of `Box<fn(H)>`: a cell holds only function-free values.
    for (ty, regs) in [(C_FN_H1, 1u32), (C_BOX_FN, 2)] {
        let mut code = vec![Instr::MakeFunc {
            dst: r(0),
            func: FuncIdx(1),
            targs: vec![],
        }];
        if regs == 2 {
            code.push(Instr::NewRecord {
                dst: r(1),
                ty: TypeRef::Instance(C_BOX_FN),
                field_regs: vec![r(0)],
            });
        }
        let pc = code.len() as u32;
        code.push(Instr::CellNew {
            dst: r(regs),
            src: r(regs - 1),
            ty: TypeRef::Instance(ty),
        });
        code.push(ret_unit());
        let m = with_fn_entries(vec![
            func("main", vec![], unit(), regs + 1, code),
            use_lock(),
        ]);
        assert_eq!(err(&m), VerifyError::CellNotFunctionFree { func: 0, pc });
    }
    // A function parameter or result of type `fn(H)` (a function that receives or returns one).
    assert_eq!(
        err(&with_fn_entries(vec![
            use_lock(),
            func("takes", vec![fn_taking_lock()], unit(), 1, vec![ret_unit()]),
        ])),
        confinement("a function parameter type contains a handle inside another type")
    );
    assert_eq!(
        err(&with_fn_entries(vec![
            use_lock(),
            func("gives", vec![], fn_taking_lock(), 1, vec![ret_unit()]),
        ])),
        confinement("a function returns a handle-bearing type")
    );
    // Generic instantiation: `fn(H)` as a type argument of a call, a function value, a closure or a cleanup closure.
    let mut id = func("id", vec![TypeExpr::Param(0)], unit(), 1, vec![ret_unit()]);
    id.generic_params = vec![CapabilityBits::empty()];
    let mut gc = closure_body(unit(), vec![ret_unit()]);
    gc.generic_params = vec![CapabilityBits::empty()];
    let targs = vec![fn_taking_lock()];
    for i in [
        Instr::Call {
            func: FuncIdx(2),
            targs: targs.clone(),
            base: r(0),
            argc: 1,
            dst: r(1),
        },
        Instr::MakeFunc {
            dst: r(1),
            func: FuncIdx(2),
            targs: targs.clone(),
        },
        Instr::MakeClosure {
            dst: r(1),
            func: FuncIdx(3),
            targs: targs.clone(),
            caps: vec![],
        },
        Instr::CleanupPushClosure {
            func: FuncIdx(3),
            targs: targs.clone(),
            caps: vec![],
        },
    ] {
        let m = with_fn_entries(vec![
            func(
                "main",
                vec![],
                unit(),
                2,
                vec![
                    Instr::MakeFunc {
                        dst: r(0),
                        func: FuncIdx(1),
                        targs: vec![],
                    },
                    i,
                    ret_unit(),
                ],
            ),
            use_lock(),
            id.clone(),
            gc.clone(),
        ]);
        assert_eq!(err(&m), confinement("a type argument mentions a handle"));
    }
    // An open table entry mentioning `fn(H)`.
    let mut g = func("g", vec![TypeExpr::Param(0)], unit(), 1, vec![ret_unit()]);
    g.generic_params = vec![CapabilityBits::empty()];
    g.type_exprs = vec![app(BOX_DEF, vec![fn_taking_lock()])];
    assert_eq!(
        err(&with_fn_entries(vec![use_lock(), g])),
        confinement("an open type table mentions a handle")
    );
}

#[test]
fn closed_function_type_results_are_judged_by_handle_bearing() {
    // A closed function-type entry is invalid when its result is handle-bearing (a handle or a wrapper). A result
    // that only mentions a handle through a function type taking one is not handle-bearing, so `fn() -> fn(H) -> Unit`
    // and `fn() -> Box<fn(H) -> Unit>` are accepted closed entries — inert, since no function may return such a type:
    // a function's declared return type uses the stricter mention rule.
    let fn_h = ClosedEntry::Func(FuncTypeEntry {
        params: vec![p(PrimTy::Handle(1))],
        ret: p(PrimTy::Unit),
    });
    let with = |extra: Vec<ClosedEntry>| {
        let mut m = trivial();
        m.closed.push(fn_h.clone()); // index 3
        m.closed.extend(extra);
        m
    };
    let returns = |r: ClosedArg| {
        ClosedEntry::Func(FuncTypeEntry {
            params: vec![],
            ret: r,
        })
    };
    ok(&with(vec![returns(ClosedArg::Ref(3))]));
    ok(&with(vec![
        inst(BOX_DEF, vec![ClosedArg::Ref(3)]),
        returns(ClosedArg::Ref(4)),
    ]));
    let bad =
        confinement("a function type carries a handle-bearing value other than a handle parameter");
    // Negative controls: a handle-bearing result (a handle, a wrapper) and a wrapper parameter stay rejected.
    assert_eq!(err(&with(vec![returns(p(PrimTy::Handle(1)))])), bad);
    assert_eq!(err(&with(vec![returns(ClosedArg::Ref(C_OPT_H0))])), bad);
    assert_eq!(
        err(&with(vec![ClosedEntry::Func(FuncTypeEntry {
            params: vec![ClosedArg::Ref(C_OPT_H0)],
            ret: p(PrimTy::Unit),
        })])),
        bad
    );
    // And no function may declare such a result: the declarative position rejects any mention.
    let mut m = with(vec![returns(ClosedArg::Ref(3))]);
    m.functions.push(func(
        "gives",
        vec![],
        TypeExpr::Func {
            params: vec![],
            ret: Box::new(TypeExpr::Func {
                params: vec![handle(1)],
                ret: Box::new(unit()),
            }),
        },
        1,
        vec![ret_unit()],
    ));
    assert_eq!(
        err(&m),
        confinement("a function returns a handle-bearing type")
    );
}

#[test]
fn handles_and_wrappers_have_no_equality() {
    // `ValueEq` on handles and `CompositeEq` on wrappers are rejected (neither is `Equatable`).
    let m = module(vec![func(
        "main",
        vec![],
        unit(),
        2,
        vec![
            native(LOCK, 0, 0, 0),
            Instr::ValueEq {
                ne: false,
                dst: r(1),
                a: r(0),
                b: r(0),
            },
            ret_unit(),
        ],
    )]);
    let mut m2 = module(vec![func(
        "main",
        vec![],
        unit(),
        3,
        vec![
            Instr::LoadConst {
                dst: r(0),
                k: ConstIdx(0),
            },
            native(OPEN_OPT, 0, 1, 1),
            Instr::CompositeEq {
                ne: false,
                dst: r(2),
                a: r(1),
                b: r(1),
            },
            ret_unit(),
        ],
    )]);
    m2.consts.intern(Const::Str("f".into()));
    assert_eq!(
        err(&m),
        VerifyError::CapabilityNotAvailable { what: "ValueEq" }
    );
    assert_eq!(
        err(&m2),
        VerifyError::CompositeContract {
            func: 0,
            pc: 2,
            what: "CompositeEq on a non-Equatable composite type"
        }
    );
}

// ---- Codec -------------------------------------------------------------------------------------------------------------

/// The position of `needle` in `hay` (exactly one occurrence).
fn find_once(hay: &[u8], needle: &[u8]) -> usize {
    let hits: Vec<usize> = (0..=hay.len() - needle.len())
        .filter(|&i| &hay[i..i + needle.len()] == needle)
        .collect();
    assert_eq!(hits.len(), 1, "exactly one occurrence");
    hits[0]
}

#[test]
fn intrinsic_marker_bytes_are_closed() {
    // Kind 2 is followed by the marker (1 Option, 2 Result) and then the definition's name.
    let bytes = crate::encode(&trivial()).unwrap();
    let at = find_once(&bytes, b"Option") - 5; // marker, then the u32 name length
    assert_eq!(&bytes[at - 1..at + 1], &[2, 1], "kind 2, marker 1");
    let at_r = find_once(&bytes, b"Result") - 5;
    assert_eq!(&bytes[at_r - 1..at_r + 1], &[2, 2], "kind 2, marker 2");
    for bad in [0u8, 3, 0xff] {
        let mut x = bytes.clone();
        x[at] = bad;
        assert_eq!(
            crate::decode(&x).unwrap_err(),
            crate::DecodeError::BadTag {
                what: "intrinsic marker",
                value: bad
            }
        );
    }
    // Swapping the markers decodes (the verifier then rejects the shapes).
    let mut x = bytes.clone();
    x[at] = 2;
    x[at_r] = 1;
    let back = crate::decode(&x).unwrap();
    assert_eq!(
        verify_with(&back, &catalog(), &VerifyLimits::default()),
        Err(VerifyError::IntrinsicMalformed {
            what: "an intrinsic definition does not have its exact shape"
        })
    );
    // Kind 3 is the record with private fields (format 13); kind 4 and above stay undefined.
    let mut x = bytes;
    x[at - 1] = 4;
    assert_eq!(
        crate::decode(&x).unwrap_err(),
        crate::DecodeError::BadTypeDefKind { kind: 4 }
    );
}

#[test]
fn v6_opcodes_round_trip_and_reject_malformed_operands() {
    // Every v6 instruction (with and without a run context) round-trips exactly (`check` re-encodes the decoded
    // module).
    let m = module(vec![
        func(
            "main",
            vec![],
            unit(),
            4,
            vec![
                native(LOCK, 0, 0, 0),
                native(MK_ERROR, 0, 0, 1),
                push_dispose(0, 1),
                push_closure(1),
                run(2),
                Instr::CleanupRun {
                    dst: r(2),
                    ctx: Some(r(1)),
                },
                Instr::ErrAppend {
                    dst: r(3),
                    primary: r(1),
                    secondary: r(1),
                },
                ret_unit(),
            ],
        ),
        closure_body(unit(), vec![ret_unit()]),
    ]);
    ok(&m);
    let bytes = crate::encode(&m).unwrap();
    // The run-context flag is a closed boolean: locate `CleanupRun r2 ctx=Some(r1)` (opcode 36, u32 dst, flag 1,
    // u32 ctx) and corrupt the flag.
    let at = find_once(&bytes, &[36, 2, 0, 0, 0, 1, 1, 0, 0, 0]) + 5;
    let mut x = bytes.clone();
    x[at] = 2;
    assert_eq!(
        crate::decode(&x).unwrap_err(),
        crate::DecodeError::BadTag {
            what: "cleanup-run context flag",
            value: 2
        }
    );
    // Opcode 56 is the first undefined one (38..=47 are the v8 collection forms, 48..=51 the v9 upvalue forms, 52 the
    // v10 collection key operation, 53 the v11 map match, 54 the v12 typed map index write, 55 the format 13 integer
    // bit operation).
    let op = find_once(&bytes, &[37, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]);
    let mut x = bytes;
    x[op] = 56;
    assert_eq!(
        crate::decode(&x).unwrap_err(),
        crate::DecodeError::BadOpcode(56)
    );
}

// ---- Native parameter types and cleanup-closure self access ------------------------------------------------------------

fn catalog_typed() -> NativeRegistry {
    let h0 = ValTy::Handle(0);
    let h1 = ValTy::Handle(1);
    catalog().with_param_types(vec![
        vec![],
        vec![],
        vec![ValTy::Str],
        vec![ValTy::Str],
        vec![h0],
        vec![],
        vec![h1],
        vec![],
    ])
}

fn typed(m: &BytecodeModule) -> Result<(), VerifyError> {
    verify_with(m, &catalog_typed(), &VerifyLimits::default())
}

#[test]
fn handles_reach_natives_only_through_their_exact_parameter_type() {
    let other = confinement(
        "a handle-bearing value is passed to a native parameter that is not its handle type",
    );
    let wrong = confinement("a native handle parameter receives a value of another type");
    let call = |producer: Instr, n: u32| {
        let mut m = module(vec![func(
            "main",
            vec![],
            unit(),
            3,
            vec![
                Instr::LoadConst {
                    dst: r(0),
                    k: ConstIdx(0),
                },
                producer,
                native(n, 1, 1, 2),
                ret_unit(),
            ],
        )]);
        m.consts.intern(Const::Str("f".into()));
        m
    };
    // The exact handle: a direct call of the disposer is accepted.
    assert_eq!(typed(&call(native(LOCK, 0, 0, 1), UNLOCK)), Ok(()));
    // Another handle type, or a non-handle, for a handle parameter.
    assert_eq!(
        typed(&call(native(RAW_OPEN, 0, 0, 1), UNLOCK)),
        Err(wrong.clone())
    );
    assert_eq!(typed(&call(native(MK_ERROR, 0, 0, 1), UNLOCK)), Err(wrong));
    // `print` of a handle and of a wrapper (its parameters are not handle types).
    assert_eq!(
        typed(&call(native(LOCK, 0, 0, 1), PRINT)),
        Err(other.clone())
    );
    assert_eq!(
        typed(&call(native(OPEN_OPT, 0, 1, 1), PRINT)),
        Err(other.clone())
    );
    // A registry that declares no parameter types cannot check a handle argument: rejected (fail closed).
    assert_eq!(
        verify_with(
            &call(native(LOCK, 0, 0, 1), UNLOCK),
            &catalog(),
            &VerifyLimits::default()
        ),
        Err(other)
    );
}

/// Verifies `m` against the typed catalog directly **and** after an encode/decode round trip; both must agree.
fn typed_both(m: &BytecodeModule) -> Result<(), VerifyError> {
    let reg = catalog_typed();
    let direct = verify_with(m, &reg, &VerifyLimits::default());
    let back = crate::decode(&crate::encode(m).expect("encodable")).expect("decodes");
    assert_eq!(
        direct,
        verify_with(&back, &reg, &VerifyLimits::default()),
        "direct and decoded verification agree"
    );
    direct
}

/// `main`: r0 = "f"; r3 = cond; if r3 { r2 = <then> } else { r2 = <else> }; then `use_r2`; return.
/// `then`/`else` write r2 (they may read r0/r1); r1 = `pre` (if any) is computed before the branch.
fn joined(
    pre: Option<Instr>,
    then: Vec<Instr>,
    els: Vec<Instr>,
    use_r2: Vec<Instr>,
) -> BytecodeModule {
    let mut code = vec![Instr::LoadConst {
        dst: r(0),
        k: ConstIdx(0),
    }];
    code.extend(pre);
    code.push(Instr::LoadConst {
        dst: r(3),
        k: ConstIdx(1),
    });
    let jf = code.len();
    code.push(Instr::JumpIfFalse {
        cond: r(3),
        target: CodeOffset(0),
    });
    code.extend(then);
    let j = code.len();
    code.push(Instr::Jump {
        target: CodeOffset(0),
    });
    let else_at = code.len() as u32;
    code.extend(els);
    let join_at = code.len() as u32;
    code[jf] = Instr::JumpIfFalse {
        cond: r(3),
        target: CodeOffset(else_at),
    };
    code[j] = Instr::Jump {
        target: CodeOffset(join_at),
    };
    code.extend(use_r2);
    code.push(ret_unit());
    let mut m = module(vec![func("main", vec![], unit(), 6, code)]);
    m.consts.intern(Const::Str("f".into()));
    m.consts.intern(Const::Bool(true));
    m.consts.intern(Const::Int(7));
    m
}

fn load(dst: u32, k: u32) -> Instr {
    Instr::LoadConst {
        dst: r(dst),
        k: ConstIdx(k),
    }
}

#[test]
fn a_join_of_a_handle_and_another_type_poisons_the_register() {
    let merged =
        confinement("a register that merges a handle-bearing value with another type is read");
    let wrong = confinement("a native handle parameter receives a value of another type");
    let lock = || vec![native(LOCK, 0, 0, 2)];
    let open = || vec![native(RAW_OPEN, 0, 0, 2)];
    let string = || vec![load(2, 0)];
    let int = || vec![load(2, 2)];
    let print = || vec![native(PRINT, 2, 1, 4)];
    let unlock = || vec![native(UNLOCK, 2, 1, 4)];
    // The original reproducer (Handle ⊔ String, printed), in both predecessor orders.
    assert_eq!(
        typed_both(&joined(None, lock(), string(), print())),
        Err(merged.clone())
    );
    assert_eq!(
        typed_both(&joined(None, string(), lock(), print())),
        Err(merged.clone())
    );
    // Two different handle types joined, passed to either handle's own disposer.
    assert_eq!(
        typed_both(&joined(None, open(), lock(), unlock())),
        Err(merged.clone())
    );
    assert_eq!(
        typed_both(&joined(None, lock(), open(), unlock())),
        Err(merged.clone())
    );
    // An acquisition wrapper joined with an Int; the join read by a Move or a GetTag is rejected too.
    let opt = || vec![native(OPEN_OPT, 0, 1, 2)];
    assert_eq!(
        typed_both(&joined(None, opt(), int(), print())),
        Err(merged.clone())
    );
    assert_eq!(
        typed_both(&joined(
            None,
            opt(),
            int(),
            vec![Instr::Move {
                dst: r(5),
                src: r(2)
            }]
        )),
        Err(merged.clone())
    );
    assert_eq!(
        typed_both(&joined(
            None,
            int(),
            opt(),
            vec![Instr::GetTag {
                dst: r(5),
                src: r(2)
            }]
        )),
        Err(merged)
    );
    // The same handle type on both paths stays an exact handle: the borrowed disposer parameter accepts it.
    assert_eq!(typed_both(&joined(None, lock(), lock(), unlock())), Ok(()));
    // A poisoned register that is never read is harmless (the rule is on reads), as for cells.
    assert_eq!(typed_both(&joined(None, lock(), string(), vec![])), Ok(()));
    // Inherited `Unknown` (a join of two non-handle types) keeps its behavior: `print` accepts it (checked at run
    // time); a handle parameter rejects it, since it is certainly not a handle.
    assert_eq!(typed_both(&joined(None, int(), string(), print())), Ok(()));
    assert_eq!(
        typed_both(&joined(None, int(), string(), unlock())),
        Err(wrong)
    );
}

#[test]
fn a_poisoned_register_stays_poisoned_through_later_joins() {
    // r2 = lock() or "f" (first join: poisoned, not read); then r2 is left as is or set to an Int (second join: the
    // poisoned state met with Int). The second join must stay poisoned — were it `Unknown`, `print(r2)` would pass a
    // handle to `print` — in both predecessor orders.
    for int_first in [false, true] {
        let mut code = vec![
            load(0, 0),
            load(3, 1),
            Instr::JumpIfFalse {
                cond: r(3),
                target: CodeOffset(5),
            },
            native(LOCK, 0, 0, 2),
            Instr::Jump {
                target: CodeOffset(6),
            },
            load(2, 0),
        ];
        // pc 6: second branch.
        if int_first {
            code.extend([
                Instr::JumpIfFalse {
                    cond: r(3),
                    target: CodeOffset(9),
                },
                load(2, 2),
                Instr::Jump {
                    target: CodeOffset(9),
                },
            ]);
        } else {
            code.extend([
                Instr::JumpIfFalse {
                    cond: r(3),
                    target: CodeOffset(8),
                },
                Instr::Jump {
                    target: CodeOffset(9),
                },
                load(2, 2),
            ]);
        }
        code.extend([native(PRINT, 2, 1, 4), ret_unit()]);
        let mut m = module(vec![func("main", vec![], unit(), 6, code)]);
        m.consts.intern(Const::Str("f".into()));
        m.consts.intern(Const::Bool(true));
        m.consts.intern(Const::Int(7));
        assert_eq!(
            typed_both(&m),
            Err(confinement(
                "a register that merges a handle-bearing value with another type is read"
            )),
            "int_first = {int_first}"
        );
    }
}

/// `f(params…) -> ret` (function 1; `main` only returns): r6 = cond; if cond { <then> } else { <else> }; <use>; return.
/// Exactly one branch writes into the parameter register under test (`write`); the other leaves it at its declared
/// type, so the join meets an explicit body write with the implicit parameter baseline. Constants: 0 = "f", 1 = true,
/// 2 = 7. Registers 6 and 7 are scratch.
fn param_join(
    params: Vec<TypeExpr>,
    ret: TypeExpr,
    write: Vec<Instr>,
    use_: Vec<Instr>,
    write_on_then: bool,
) -> BytecodeModule {
    param_join_padded(params, ret, write, use_, write_on_then, 0)
}

/// [`param_join`] with `pad` extra instructions (`r5 = 7`; r5 is used for nothing else in these tests) on the branch
/// that does not write the parameter. The verifier's worklist is first-in first-out from the entry, so a branch reaches the join
/// after as many visits as it has instructions (plus its closing jump on the `then` side). With no padding the
/// unwritten branch always reaches the join first; with `pad = write.len() + 2` the writing branch always does, in both
/// source layouts.
fn param_join_padded(
    params: Vec<TypeExpr>,
    ret: TypeExpr,
    write: Vec<Instr>,
    use_: Vec<Instr>,
    write_on_then: bool,
    pad: usize,
) -> BytecodeModule {
    let mut code = vec![load(6, 1)];
    let other = vec![load(5, 2); pad];
    let (then, els) = if write_on_then {
        (write, other)
    } else {
        (other, write)
    };
    let jf = code.len();
    code.push(Instr::JumpIfFalse {
        cond: r(6),
        target: CodeOffset(0),
    });
    code.extend(then);
    let j = code.len();
    code.push(Instr::Jump {
        target: CodeOffset(0),
    });
    let else_at = code.len() as u32;
    code.extend(els);
    let join_at = code.len() as u32;
    code[jf] = Instr::JumpIfFalse {
        cond: r(6),
        target: CodeOffset(else_at),
    };
    code[j] = Instr::Jump {
        target: CodeOffset(join_at),
    };
    code.extend(use_);
    let mut f = func("f", params, ret, 9, code);
    f.type_exprs = vec![int()];
    let mut m = module(vec![func("main", vec![], unit(), 1, vec![ret_unit()]), f]);
    m.consts.intern(Const::Str("f".into()));
    m.consts.intern(Const::Bool(true));
    m.consts.intern(Const::Int(7));
    m
}

const MERGED: &str = "a register that merges a handle-bearing value with another type is read";

#[test]
fn a_parameter_written_on_one_path_keeps_its_handle_provenance_at_the_join() {
    // A body write of a handle into a parameter register on one path, the declared type on the other. The join
    // must meet the write with the declared type (the implicit baseline), not drop it and fall back to the declared
    // type — every read of the result is then rejected at verification. Both source layouts (in each, the unwritten
    // path reaches the join first; see the write-first test for the other order), built and decoded.
    let lock_into = |p: u32| vec![native(LOCK, 7, 0, p)];
    let open_into = |p: u32| vec![native(RAW_OPEN, 7, 0, p)];
    let merged = || Err(confinement(MERGED));
    for then in [true, false] {
        // Int parameter ← lock, then: printed, returned as Int, compared with itself.
        let printed = param_join(
            vec![int()],
            unit(),
            lock_into(0),
            vec![native(PRINT, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&printed), merged(), "print, then = {then}");
        let returned = param_join(vec![int()], int(), lock_into(0), vec![ret(0)], then);
        assert_eq!(typed_both(&returned), merged(), "return, then = {then}");
        let compared = param_join(
            vec![int()],
            unit(),
            lock_into(0),
            vec![
                Instr::ValueEq {
                    ne: false,
                    dst: r(7),
                    a: r(0),
                    b: r(0),
                },
                ret_unit(),
            ],
            then,
        );
        assert_eq!(typed_both(&compared), merged(), "==, then = {then}");
        // A lock parameter overwritten by a file handle: the lock's disposer, and a disposal entry of the lock type.
        let unlock = param_join(
            vec![handle(1)],
            unit(),
            open_into(0),
            vec![native(UNLOCK, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&unlock), merged(), "disposer, then = {then}");
        let dispose = param_join(
            vec![handle(1)],
            unit(),
            open_into(0),
            vec![push_dispose(0, 1), run(7), ret_unit()],
            then,
        );
        assert_eq!(
            typed_both(&dispose),
            merged(),
            "disposal entry, then = {then}"
        );
        // Another parameter position (the third of three) and an acquisition wrapper (Option<File>) into an Int.
        let third = param_join(
            vec![int(), int(), int()],
            unit(),
            lock_into(2),
            vec![native(PRINT, 2, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(
            typed_both(&third),
            merged(),
            "third parameter, then = {then}"
        );
        let wrapper = param_join(
            vec![int()],
            unit(),
            vec![load(7, 0), native(OPEN_OPT, 7, 1, 0)],
            vec![native(PRINT, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&wrapper), merged(), "wrapper, then = {then}");
    }
}

#[test]
fn a_parameter_written_on_one_path_keeps_its_cell_provenance_at_the_join() {
    // The analogous cell route: a cell written into an Int parameter on one path; the join is a cell conflict, so the
    // parameter cannot be read as an Int (`CellMisuse`), in both source layouts (unwritten path first in each).
    for then in [true, false] {
        let m = param_join(
            vec![int()],
            int(),
            vec![
                load(7, 2),
                Instr::CellNew {
                    dst: r(0),
                    src: r(7),
                    ty: TypeRef::Open(0),
                },
            ],
            vec![ret(0)],
            then,
        );
        assert!(
            matches!(typed_both(&m), Err(VerifyError::CellMisuse { func: 1, .. })),
            "then = {then}: {:?}",
            typed_both(&m)
        );
    }
}

#[test]
fn parameter_baseline_joins_keep_legitimate_programs() {
    // Positive controls: the same declared type written on one path; the same handle type over a handle parameter;
    // writes to other registers; parameters never written.
    for then in [true, false] {
        let same_int = param_join(
            vec![int()],
            int(),
            vec![load(0, 2)],
            vec![
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: r(7),
                    a: r(0),
                    b: r(0),
                },
                ret(7),
            ],
            then,
        );
        assert_eq!(typed_both(&same_int), Ok(()), "then = {then}");
        let same_lock = param_join(
            vec![handle(1)],
            unit(),
            vec![native(LOCK, 7, 0, 0)],
            vec![native(UNLOCK, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&same_lock), Ok(()), "then = {then}");
        let other_reg = param_join(
            vec![int(), handle(1)],
            unit(),
            vec![native(LOCK, 7, 0, 8)],
            vec![native(UNLOCK, 1, 1, 7), native(PRINT, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&other_reg), Ok(()), "then = {then}");
    }
}

#[test]
fn parameter_baseline_joins_in_generic_functions_closure_bodies_and_loops() {
    // Positive controls beyond plain functions, each in both source layouts, built and decoded: a same-type write
    // into a generic parameter, into a closure body's parameter (from its capture), and inside a loop. Each has a
    // handle-writing counterpart that must still be rejected, so the controls are not vacuous.
    let generic = |write: Vec<Instr>, use_: Vec<Instr>, then: bool| {
        let mut m = param_join(
            vec![TypeExpr::Param(0), TypeExpr::Param(0)],
            unit(),
            write,
            use_,
            then,
        );
        m.functions[1].generic_params = vec![CapabilityBits::empty()];
        m
    };
    let closure = |write: Vec<Instr>, use_: Vec<Instr>, then: bool| {
        let mut m = param_join(vec![int()], unit(), write, use_, then);
        let f = &mut m.functions[1];
        f.kind = FunctionKind::ClosureBody;
        f.captures = vec![CaptureSlot {
            kind: CaptureKind::Value,
            ty: int(),
        }];
        m
    };
    let add_and_return = vec![
        Instr::IntArith {
            op: NumBinOp::Add,
            dst: r(7),
            a: r(0),
            b: r(0),
        },
        ret_unit(),
    ];
    for then in [true, false] {
        let move_b_into_a = vec![Instr::Move {
            dst: r(0),
            src: r(1),
        }];
        let use_a = vec![
            Instr::Move {
                dst: r(7),
                src: r(0),
            },
            ret_unit(),
        ];
        assert_eq!(
            typed_both(&generic(move_b_into_a, use_a.clone(), then)),
            Ok(()),
            "generic, then = {then}"
        );
        assert_eq!(
            typed_both(&generic(vec![native(LOCK, 7, 0, 0)], use_a, then)),
            Err(confinement(MERGED)),
            "generic with a handle, then = {then}"
        );
        let from_capture = vec![Instr::GetCapture { dst: r(0), idx: 0 }];
        assert_eq!(
            typed_both(&closure(from_capture, add_and_return.clone(), then)),
            Ok(()),
            "closure body, then = {then}"
        );
        assert_eq!(
            typed_both(&closure(
                vec![native(LOCK, 7, 0, 0)],
                add_and_return.clone(),
                then
            )),
            Err(confinement(MERGED)),
            "closure body with a handle, then = {then}"
        );
    }
    // A loop whose body prints the Int parameter and then overwrites it with an Int: the back edge meets the explicit
    // Int with the baseline Int at the loop head.
    let looped = |write: Instr| {
        let mut m = module(vec![
            func("main", vec![], unit(), 1, vec![ret_unit()]),
            func(
                "f",
                vec![int()],
                unit(),
                9,
                vec![
                    native(PRINT, 0, 1, 7),
                    write,
                    load(6, 1),
                    Instr::JumpIfFalse {
                        cond: r(6),
                        target: CodeOffset(5),
                    },
                    Instr::Jump {
                        target: CodeOffset(0),
                    },
                    ret_unit(),
                ],
            ),
        ]);
        m.consts.intern(Const::Str("f".into()));
        m.consts.intern(Const::Bool(true));
        m.consts.intern(Const::Int(7));
        m
    };
    assert_eq!(typed_both(&looped(load(0, 2))), Ok(()), "loop");
    assert_eq!(
        typed_both(&looped(native(LOCK, 7, 0, 0))),
        Err(confinement(MERGED)),
        "loop with a handle"
    );
}

/// [`param_join_padded`] with the writing branch reaching the join first: the join's state is first adopted from the
/// write, and the unwritten branch then arrives as the incoming state.
fn param_join_write_first(
    params: Vec<TypeExpr>,
    ret: TypeExpr,
    write: Vec<Instr>,
    use_: Vec<Instr>,
    write_on_then: bool,
) -> BytecodeModule {
    let pad = write.len() + 2;
    param_join_padded(params, ret, write, use_, write_on_then, pad)
}

#[test]
fn a_parameter_written_on_the_first_arriving_path_keeps_its_provenance_at_the_join() {
    // The other meet-operand order: here the path that writes the parameter reaches the join first, so the join's
    // state holds the write and the unwritten path arrives second. The meet must still take the parameter's declared
    // type from the arriving side's baseline instead of dropping the register. Both source layouts, built and decoded.
    let merged = || Err(confinement(MERGED));
    for then in [true, false] {
        let printed = param_join_write_first(
            vec![int()],
            unit(),
            vec![native(LOCK, 7, 0, 0)],
            vec![native(PRINT, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&printed), merged(), "print, then = {then}");
        let returned = param_join_write_first(
            vec![int()],
            int(),
            vec![native(LOCK, 7, 0, 0)],
            vec![ret(0)],
            then,
        );
        assert_eq!(typed_both(&returned), merged(), "return, then = {then}");
        let compared = param_join_write_first(
            vec![int()],
            unit(),
            vec![native(LOCK, 7, 0, 0)],
            vec![
                Instr::ValueEq {
                    ne: false,
                    dst: r(7),
                    a: r(0),
                    b: r(0),
                },
                ret_unit(),
            ],
            then,
        );
        assert_eq!(typed_both(&compared), merged(), "==, then = {then}");
        let unlock = param_join_write_first(
            vec![handle(1)],
            unit(),
            vec![native(RAW_OPEN, 7, 0, 0)],
            vec![native(UNLOCK, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&unlock), merged(), "disposer, then = {then}");
        let dispose = param_join_write_first(
            vec![handle(1)],
            unit(),
            vec![native(RAW_OPEN, 7, 0, 0)],
            vec![push_dispose(0, 1), run(7), ret_unit()],
            then,
        );
        assert_eq!(
            typed_both(&dispose),
            merged(),
            "disposal entry, then = {then}"
        );
        let third = param_join_write_first(
            vec![int(), int(), int()],
            unit(),
            vec![native(LOCK, 7, 0, 2)],
            vec![native(PRINT, 2, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(
            typed_both(&third),
            merged(),
            "third parameter, then = {then}"
        );
        let wrapper = param_join_write_first(
            vec![int()],
            unit(),
            vec![load(7, 0), native(OPEN_OPT, 7, 1, 0)],
            vec![native(PRINT, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&wrapper), merged(), "wrapper, then = {then}");
        // The cell route in the same order.
        let cell = param_join_write_first(
            vec![int()],
            int(),
            vec![
                load(7, 2),
                Instr::CellNew {
                    dst: r(0),
                    src: r(7),
                    ty: TypeRef::Open(0),
                },
            ],
            vec![ret(0)],
            then,
        );
        assert!(
            matches!(
                typed_both(&cell),
                Err(VerifyError::CellMisuse { func: 1, .. })
            ),
            "cell, then = {then}: {:?}",
            typed_both(&cell)
        );
        // Positive controls in the same order: the declared type rewritten, the same handle type over a handle
        // parameter, and a write to a register that is not a parameter.
        let same_int = param_join_write_first(
            vec![int()],
            int(),
            vec![load(0, 2)],
            vec![
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: r(7),
                    a: r(0),
                    b: r(0),
                },
                ret(7),
            ],
            then,
        );
        assert_eq!(typed_both(&same_int), Ok(()), "same Int, then = {then}");
        let same_lock = param_join_write_first(
            vec![handle(1)],
            unit(),
            vec![native(LOCK, 7, 0, 0)],
            vec![native(UNLOCK, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&same_lock), Ok(()), "same lock, then = {then}");
        let other_reg = param_join_write_first(
            vec![int(), handle(1)],
            unit(),
            vec![native(LOCK, 7, 0, 8)],
            vec![native(UNLOCK, 1, 1, 7), native(PRINT, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(
            typed_both(&other_reg),
            Ok(()),
            "other register, then = {then}"
        );
        // A register that is not a parameter, written only on the first-arriving path and read after the join: it is
        // uninitialized on the other path, so the read is rejected. (A parameter would be met with its declared type;
        // any other register is dropped from the join.)
        let one_sided = param_join_write_first(
            vec![int()],
            unit(),
            vec![load(8, 2)],
            vec![native(PRINT, 8, 1, 7), ret_unit()],
            then,
        );
        assert!(
            matches!(
                typed_both(&one_sided),
                Err(VerifyError::UseOfUninitializedRegister {
                    func: 1,
                    reg: 8,
                    ..
                })
            ),
            "one-sided non-parameter, then = {then}: {:?}",
            typed_both(&one_sided)
        );
    }
}

#[test]
fn a_non_handle_parameter_join_keeps_the_inherited_unknown_meaning() {
    // An Int parameter overwritten by a String on one path: the join is `Unknown` (inherited meaning: accepted, checked
    // at run time), no longer the declared `Int` — and still not a confinement error.
    for then in [true, false] {
        let m = param_join(
            vec![int()],
            unit(),
            vec![load(0, 0)],
            vec![native(PRINT, 0, 1, 7), ret_unit()],
            then,
        );
        assert_eq!(typed_both(&m), Ok(()), "then = {then}");
    }
}

#[test]
fn a_parameter_written_in_a_loop_or_through_an_entry_back_edge_is_met_with_its_baseline() {
    // (1) Entry back edge: pc 0 prints the Int parameter, pc 1 writes a lock into it, pc 2 loops back to pc 0. The
    // entry state is the bare baseline; the back edge brings the explicit handle — their meet is poisoned.
    let mut m = module(vec![
        func("main", vec![], unit(), 1, vec![ret_unit()]),
        func(
            "f",
            vec![int()],
            unit(),
            9,
            vec![
                native(PRINT, 0, 1, 7),
                native(LOCK, 7, 0, 0),
                load(6, 1),
                Instr::JumpIfFalse {
                    cond: r(6),
                    target: CodeOffset(5),
                },
                Instr::Jump {
                    target: CodeOffset(0),
                },
                ret_unit(),
            ],
        ),
    ]);
    m.consts.intern(Const::Str("f".into()));
    m.consts.intern(Const::Bool(true));
    assert_eq!(typed_both(&m), Err(confinement(MERGED)));
    // (2) Repeated joins: two successive one-sided writes (lock, then an Int) to the same parameter; the second join
    // meets the poisoned first join with the Int path, and stays poisoned.
    let mut m2 = param_join(
        vec![int()],
        unit(),
        vec![native(LOCK, 7, 0, 0)],
        vec![],
        true,
    );
    let f = &mut m2.functions[1].code;
    let base = f.len() as u32;
    f.extend([
        Instr::JumpIfFalse {
            cond: r(6),
            target: CodeOffset(base + 2),
        },
        load(0, 2),
        native(PRINT, 0, 1, 7),
        ret_unit(),
    ]);
    assert_eq!(typed_both(&m2), Err(confinement(MERGED)));
}

#[test]
fn one_sided_parameter_joins_are_charged_to_the_fixpoint_budget() {
    // f(p0..p63: Int) with 500 diamonds; each writes an Int on one branch, into a parameter (`i % 64`) or into a
    // non-parameter register. Same types, so the abstract states are the same size either way — but each parameter
    // diamond's join meets one one-sided parameter register with its baseline, one unit of work each: the smallest
    // fixpoint budget that verifies the parameter module is exactly 500 units more than for the other.
    let stress = |param: bool| {
        let mut code = vec![load(66, 1)];
        for i in 0..500u32 {
            let base = code.len() as u32;
            code.push(Instr::JumpIfFalse {
                cond: r(66),
                target: CodeOffset(base + 2),
            });
            code.push(load(if param { i % 64 } else { 64 + i % 2 }, 2));
        }
        code.push(ret_unit());
        let mut m = module(vec![
            func("main", vec![], unit(), 1, vec![ret_unit()]),
            func("f", vec![int(); 64], unit(), 68, code),
        ]);
        m.consts.intern(Const::Str("f".into()));
        m.consts.intern(Const::Bool(true));
        m.consts.intern(Const::Int(7));
        m
    };
    let minimal = |m: &BytecodeModule| {
        let ok = |w: u64| {
            let limits = VerifyLimits {
                max_fixpoint_work: w,
                ..VerifyLimits::default()
            };
            verify_with(m, &catalog_typed(), &limits).is_ok()
        };
        let (mut lo, mut hi) = (0u64, 1u64 << 20);
        assert!(ok(hi));
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            if ok(mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };
    let (with_params, without) = (minimal(&stress(true)), minimal(&stress(false)));
    assert_eq!(with_params - without, 500, "{with_params} vs {without}");
    // Below the minimum, the parameter module fails closed on the budget.
    let limits = VerifyLimits {
        max_fixpoint_work: with_params - 1,
        ..VerifyLimits::default()
    };
    assert!(matches!(
        verify_with(&stress(true), &catalog_typed(), &limits),
        Err(VerifyError::ResourceLimitExceeded { .. })
    ));
}

#[test]
fn a_loop_join_with_a_handle_is_poisoned_at_the_fixpoint() {
    // r2 = "f"; loop: print(r2); r2 = lock(); if cond goto loop. The header joins String (entry) and Handle(1)
    // (back edge): only the second fixpoint iteration sees the conflict, and the read at the header is rejected.
    let mut m = module(vec![func(
        "main",
        vec![],
        unit(),
        6,
        vec![
            load(0, 0),
            load(2, 0),
            load(3, 1),
            native(PRINT, 2, 1, 4),
            native(LOCK, 0, 0, 2),
            Instr::JumpIfFalse {
                cond: r(3),
                target: CodeOffset(7),
            },
            Instr::Jump {
                target: CodeOffset(3),
            },
            ret_unit(),
        ],
    )]);
    m.consts.intern(Const::Str("f".into()));
    m.consts.intern(Const::Bool(true));
    assert_eq!(
        typed_both(&m),
        Err(confinement(
            "a register that merges a handle-bearing value with another type is read"
        ))
    );
    // Without the back-edge write of a handle (the body writes another String), the loop is accepted.
    if let Instr::CallNative { .. } = m.functions[0].code[4] {
        m.functions[0].code[4] = load(2, 0);
    }
    assert_eq!(typed_both(&m), Ok(()));
}

#[test]
fn handles_are_not_comparable() {
    let m = module(vec![func(
        "main",
        vec![],
        unit(),
        2,
        vec![
            native(LOCK, 0, 0, 0),
            Instr::ValueCmp {
                op: CmpOp::Lt,
                dst: r(1),
                a: r(0),
                b: r(0),
            },
            ret_unit(),
        ],
    )]);
    assert_eq!(
        err(&m),
        VerifyError::CapabilityNotAvailable { what: "ValueCmp" }
    );
}

#[test]
fn declared_parameter_types_are_part_of_the_catalog_check() {
    let malformed = |what: &'static str| Err(VerifyError::NativeCatalogMalformed { what });
    let (s, h) = catalog_parts();
    let base = || NativeRegistry::from_parts(s.clone(), h.clone());
    let mut ps = vec![vec![]; 8];
    ps[2] = vec![ValTy::Str];
    ps[3] = vec![ValTy::Str];
    ps[4] = vec![ValTy::Handle(0)];
    ps[6] = vec![ValTy::Handle(1)];
    assert_eq!(
        verify_with(
            &trivial(),
            &base().with_param_types(ps.clone()),
            &VerifyLimits::default()
        ),
        Ok(())
    );
    let mut short = ps.clone();
    short.pop();
    assert_eq!(
        verify_with(
            &trivial(),
            &base().with_param_types(short),
            &VerifyLimits::default()
        ),
        malformed("the parameter types do not list every native")
    );
    let mut arity = ps.clone();
    arity[2] = vec![];
    assert_eq!(
        verify_with(
            &trivial(),
            &base().with_param_types(arity),
            &VerifyLimits::default()
        ),
        malformed("a native's parameter types do not match its arity or are module-relative")
    );
    let mut disposer = ps;
    disposer[6] = vec![ValTy::Handle(0)];
    assert_eq!(
        verify_with(&trivial(), &base().with_param_types(disposer), &VerifyLimits::default()),
        malformed(
            "a handle type's disposer does not take one argument and return Unit or Result<Unit, Error> as its \
             fallibility declares"
        )
    );
}

#[test]
fn a_cleanup_closure_body_cannot_obtain_its_instance() {
    let m = module(vec![
        func(
            "main",
            vec![],
            unit(),
            1,
            vec![push_closure(1), run(0), ret_unit()],
        ),
        closure_body(unit(), vec![Instr::LoadSelf { dst: r(0) }, ret_unit()]),
    ]);
    assert_eq!(
        err(&m),
        entry_type(0, "a cleanup closure body must not use LoadSelf")
    );
}
