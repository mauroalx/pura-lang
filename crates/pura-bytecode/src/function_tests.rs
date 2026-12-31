//! Format v5 function-value tests: the wire format of function types, closed function-type entries,
//! function kinds and capture slots; the decoder and the verifier's structural rules for them; indirect-call
//! typing; signature identities in the frozen universe; and the exact resource accounting of the new
//! structures (type-expression nodes, metadata bytes, substitution work).

use crate::verify::{verify_impl, PhaseStats};
use crate::*;

fn natives() -> NativeRegistry {
    NativeRegistry::from_sigs(vec![NativeSig {
        arity: NativeArity::AtLeast(0),
        ret: crate::NativeRet::Val(ValTy::Unit),
        arg_caps: CapabilityBits::PRINTABLE,
    }])
}

fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
}
fn boolean() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Bool)
}
fn unit() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Unit)
}
fn fty(params: Vec<TypeExpr>, ret: TypeExpr) -> TypeExpr {
    TypeExpr::Func {
        params,
        ret: Box::new(ret),
    }
}
fn app(base: u32, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::App { base, args }
}

/// A plain function chunk with the given signature, register count and code.
fn plain(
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

fn ret(r: u32) -> Instr {
    Instr::Return { src: Some(Reg(r)) }
}
fn ret_unit() -> Instr {
    Instr::Return { src: None }
}
fn make_func(dst: u32, func: u32, targs: Vec<TypeExpr>) -> Instr {
    Instr::MakeFunc {
        dst: Reg(dst),
        func: FuncIdx(func),
        targs,
    }
}
fn call_ind(base: u32, argc: u16, callee: u32) -> Instr {
    Instr::CallIndirect {
        base: Reg(base),
        argc,
        callee: Reg(callee),
    }
}

fn module(
    defs: Vec<TypeDef>,
    closed: Vec<ClosedEntry>,
    funcs: Vec<FunctionChunk>,
) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.type_defs = defs;
    m.closed = closed;
    m.functions = funcs;
    m
}

fn run(m: &BytecodeModule, limits: &VerifyLimits) -> (Result<(), VerifyError>, PhaseStats) {
    let reg = natives();
    let mut st = PhaseStats::default();
    let __imp1 = crate::test_imported(m, &reg);
    let r = verify_impl(&__imp1, &reg, limits, &mut st).map(|_| ());
    (r, st)
}

fn err(m: &BytecodeModule) -> VerifyError {
    run(m, &VerifyLimits::default()).0.unwrap_err()
}

fn ok(m: &BytecodeModule) {
    let (r, _) = run(m, &VerifyLimits::default());
    assert_eq!(r, Ok(()));
}

/// `inc(x: Int) -> Int { return x }` — a plain target for function values.
fn inc() -> FunctionChunk {
    plain("inc", vec![int()], int(), 1, vec![ret(0)])
}

/// A closure body with the given capture slots (structurally valid, never executable in this build).
fn closure_body(captures: Vec<CaptureSlot>) -> FunctionChunk {
    let mut f = plain("body", vec![], unit(), 1, vec![ret_unit()]);
    f.kind = FunctionKind::ClosureBody;
    f.captures = captures;
    f
}

fn value_slot() -> CaptureSlot {
    CaptureSlot {
        kind: CaptureKind::Value,
        ty: int(),
    }
}

// ---- Wire format: round trip, version gating, malformed kinds ------------------------------------

#[test]
fn v5_round_trip_of_every_new_structure() {
    // A record with a function-typed field; a closed table with an instance and a function type (which
    // references it); a closure body with a value and a cell slot; and every v5 opcode. Encoding then
    // decoding reproduces the model exactly, and re-encoding reproduces the bytes.
    let defs = vec![
        TypeDef::Record {
            name: "Op".into(),
            params: vec![],
            fields: vec![("f".into(), fty(vec![int()], int()))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
        TypeDef::Record {
            name: "Box".into(),
            params: vec![CapabilityBits::empty()],
            fields: vec![("v".into(), TypeExpr::Param(0))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
    ];
    let closed = vec![
        ClosedEntry::Instance(InstanceEntry {
            base: 1,
            args: vec![ClosedArg::Prim(PrimTy::Int)],
        }),
        ClosedEntry::Func(FuncTypeEntry {
            params: vec![ClosedArg::Ref(0), ClosedArg::Prim(PrimTy::Bool)],
            ret: ClosedArg::Prim(PrimTy::Unit),
        }),
    ];
    let mut body = closure_body(vec![
        value_slot(),
        CaptureSlot {
            kind: CaptureKind::Cell,
            ty: boolean(),
        },
    ]);
    body.code = vec![
        Instr::GetCapture {
            dst: Reg(0),
            idx: 1,
        },
        ret_unit(),
    ];
    let main = plain(
        "main",
        vec![],
        unit(),
        8,
        vec![
            make_func(0, 2, vec![]),
            Instr::MakeClosure {
                dst: Reg(1),
                func: FuncIdx(1),
                targs: vec![],
                caps: vec![Reg(2), Reg(3)],
            },
            call_ind(4, 1, 0),
            Instr::CellNew {
                dst: Reg(5),
                src: Reg(3),
                ty: TypeRef::Instance(0),
            },
            Instr::CellGet {
                dst: Reg(6),
                cell: Reg(5),
            },
            Instr::CellSet {
                cell: Reg(5),
                src: Reg(6),
            },
            Instr::LoadSelf { dst: Reg(7) },
            ret_unit(),
        ],
    );
    let m = module(defs, closed, vec![main, body, inc()]);
    let bytes = encode(&m).unwrap();
    let back = decode(&bytes).expect("v5 module decodes");
    assert_eq!(back.type_defs, m.type_defs);
    assert_eq!(back.closed, m.closed);
    assert_eq!(back.functions.len(), 3);
    for (a, b) in back.functions.iter().zip(&m.functions) {
        assert_eq!(a.kind, b.kind);
        assert_eq!(a.captures, b.captures);
        assert_eq!(a.params_ty, b.params_ty);
        assert_eq!(a.ret_ty, b.ret_ty);
        assert_eq!(a.code, b.code);
    }
    assert_eq!(encode(&back).unwrap(), bytes);
}

/// The single byte offset at which two encodings of the same length differ.
fn single_diff(a: &[u8], b: &[u8]) -> usize {
    assert_eq!(a.len(), b.len());
    let d: Vec<usize> = (0..a.len()).filter(|&i| a[i] != b[i]).collect();
    assert_eq!(d.len(), 1, "{d:?}");
    d[0]
}

#[test]
fn decoder_rejects_malformed_kinds_and_slots() {
    // Function kind byte: located by encoding a plain chunk against a closure body of the same shape.
    let c = encode(&module(vec![], vec![], vec![closure_body(vec![])])).unwrap();
    let p = encode(&module(
        vec![],
        vec![],
        vec![plain("body", vec![], unit(), 1, vec![ret_unit()])],
    ))
    .unwrap();
    let at = single_diff(&p, &c);
    assert_eq!((p[at], c[at]), (0, 1));
    let mut bad = c.clone();
    bad[at] = 2;
    assert_eq!(
        decode(&bad).unwrap_err(),
        DecodeError::MalformedFunctionKind
    );
    assert!(decode(&p).is_ok());
    // A plain function that declares a capture slot is not a valid combination.
    let mut with_caps = plain("body", vec![], unit(), 1, vec![ret_unit()]);
    with_caps.captures = vec![value_slot()];
    let bytes = encode(&module(vec![], vec![], vec![with_caps])).unwrap();
    assert_eq!(
        decode(&bytes).unwrap_err(),
        DecodeError::MalformedFunctionKind
    );
    // Capture-slot kind byte: located by encoding a value slot against a cell slot.
    let v = encode(&module(
        vec![],
        vec![],
        vec![closure_body(vec![value_slot()])],
    ))
    .unwrap();
    let cell = encode(&module(
        vec![],
        vec![],
        vec![closure_body(vec![CaptureSlot {
            kind: CaptureKind::Cell,
            ty: int(),
        }])],
    ))
    .unwrap();
    let at = single_diff(&v, &cell);
    let mut bad = v.clone();
    bad[at] = 2;
    assert_eq!(
        decode(&bad).unwrap_err(),
        DecodeError::MalformedCaptureSlot { value: 2 }
    );
    // Closed-entry kind byte: located by encoding an instance against a function type of the same size.
    let defs = vec![TypeDef::Record {
        name: "B".into(),
        params: vec![CapabilityBits::empty()],
        fields: vec![("v".into(), TypeExpr::Param(0))],
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    }];
    let main = || plain("main", vec![], unit(), 1, vec![ret_unit()]);
    let inst = encode(&module(
        defs.clone(),
        vec![ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Int)],
        })],
        vec![main()],
    ))
    .unwrap();
    let mut bad = inst.clone();
    // The closed table starts right after the type-definition section; its first entry's kind byte follows
    // the 4-byte count. Find it as the byte that differs from an encoding with a different count.
    let empty = encode(&module(defs.clone(), vec![], vec![main()])).unwrap();
    let count_at = (0..empty.len()).find(|&i| empty[i] != inst[i]).unwrap();
    let kind_at = count_at + 4;
    assert_eq!(inst[kind_at], 0x00);
    // `0x02` is the v8 collection kind; the first undefined kind is `0x03`.
    bad[kind_at] = 0x03;
    assert_eq!(
        decode(&bad).unwrap_err(),
        DecodeError::UnknownClosedKind { value: 3 }
    );
}

#[test]
fn decoder_and_verifier_enforce_l14_exactly() {
    // A closure body with 3 capture slots: accepted at L14 = 3, rejected at 2 — before any slot is read by the
    // decoder, and by the verifier's pre-pass before the slots are examined.
    let m = module(
        vec![],
        vec![],
        vec![
            plain("main", vec![], unit(), 1, vec![ret_unit()]),
            closure_body(vec![value_slot(), value_slot(), value_slot()]),
        ],
    );
    let bytes = encode(&m).unwrap();
    let dl = |n: u16| DecodeLimits {
        max_captures_per_closure: n,
        ..DecodeLimits::default()
    };
    assert!(decode_with_limits(&bytes, &dl(3)).is_ok());
    assert_eq!(
        decode_with_limits(&bytes, &dl(2)).unwrap_err(),
        DecodeError::TooManyCaptures
    );
    let vl = |n: u16| VerifyLimits {
        max_captures_per_closure: n,
        ..VerifyLimits::default()
    };
    assert_eq!(
        run(&m, &vl(2)).0,
        Err(VerifyError::TooManyCaptures { func: 1 })
    );
    assert_eq!(run(&m, &vl(3)).0, Ok(()));
}

/// `main` holding a value of a function type with `n` `Int` parameters in a register typed by its signature:
/// `f(x: fn(Int, …) -> Int) -> Unit`.
fn wide_fn_module(n: usize) -> BytecodeModule {
    let f = plain(
        "f",
        vec![fty(vec![int(); n], int())],
        unit(),
        1,
        vec![ret_unit()],
    );
    module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), f],
    )
}

#[test]
fn decoder_and_verifier_enforce_l15_exactly() {
    let m = wide_fn_module(4);
    let bytes = encode(&m).unwrap();
    let dl = |n: u16| DecodeLimits {
        max_function_type_params: n,
        ..DecodeLimits::default()
    };
    assert!(decode_with_limits(&bytes, &dl(4)).is_ok());
    assert_eq!(
        decode_with_limits(&bytes, &dl(3)).unwrap_err(),
        DecodeError::TooManyFunctionTypeParams
    );
    let vl = |n: u16| VerifyLimits {
        max_function_type_params: n,
        ..VerifyLimits::default()
    };
    assert_eq!(run(&m, &vl(4)).0, Ok(()));
    assert_eq!(
        run(&m, &vl(3)).0,
        Err(VerifyError::TooManyFunctionTypeParams)
    );
    // A serialized closed function type is bounded the same way, at decode and in the verifier's seed.
    let entry = module(
        vec![],
        vec![ClosedEntry::Func(FuncTypeEntry {
            params: vec![ClosedArg::Prim(PrimTy::Int); 4],
            ret: ClosedArg::Prim(PrimTy::Int),
        })],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()])],
    );
    let eb = encode(&entry).unwrap();
    assert!(decode_with_limits(&eb, &dl(4)).is_ok());
    assert_eq!(
        decode_with_limits(&eb, &dl(3)).unwrap_err(),
        DecodeError::TooManyFunctionTypeParams
    );
    assert_eq!(run(&entry, &vl(4)).0, Ok(()));
    assert_eq!(
        run(&entry, &vl(3)).0,
        Err(VerifyError::TooManyFunctionTypeParams)
    );
    // A **generated** signature identity is bounded too: a function with 4 parameters used as a value, with
    // no function type serialized anywhere, is rejected at L15 = 3 when its signature identity is interned.
    let g = plain("g", vec![int(); 4], int(), 4, vec![ret(0)]);
    let gen = module(
        vec![],
        vec![],
        vec![
            plain(
                "main",
                vec![],
                unit(),
                1,
                vec![make_func(0, 1, vec![]), ret_unit()],
            ),
            g,
        ],
    );
    assert_eq!(run(&gen, &vl(4)).0, Ok(()));
    assert_eq!(
        run(&gen, &vl(3)).0,
        Err(VerifyError::TooManyFunctionTypeParams)
    );
}

#[test]
fn decoder_and_verifier_share_the_generic_aggregate_ceilings() {
    // L3, L5 and L10 are validated by the decoder against the same supported ceilings as the verifier: the ceiling
    // itself is accepted, one above it is a configuration error before any input is read, for both consumers.
    let empty = encode(&BytecodeModule::new()).unwrap();
    let at = DecodeLimits {
        max_distinct_instantiations: crate::MAX_SUPPORTED_DISTINCT_INSTANTIATIONS,
        max_type_expr_nodes: crate::MAX_SUPPORTED_TYPE_EXPR_NODES,
        max_generic_metadata_bytes: crate::MAX_SUPPORTED_GENERIC_METADATA_BYTES,
        ..DecodeLimits::default()
    };
    assert!(decode_with_limits(&empty, &at).is_ok());
    let d = DecodeLimits::default();
    let v = VerifyLimits::default();
    let cases: [(&str, DecodeLimits, VerifyLimits); 3] = [
        (
            "max_distinct_instantiations",
            DecodeLimits {
                max_distinct_instantiations: crate::MAX_SUPPORTED_DISTINCT_INSTANTIATIONS + 1,
                ..d
            },
            VerifyLimits {
                max_distinct_instantiations: crate::MAX_SUPPORTED_DISTINCT_INSTANTIATIONS + 1,
                ..v
            },
        ),
        (
            "max_type_expr_nodes",
            DecodeLimits {
                max_type_expr_nodes: crate::MAX_SUPPORTED_TYPE_EXPR_NODES + 1,
                ..d
            },
            VerifyLimits {
                max_type_expr_nodes: crate::MAX_SUPPORTED_TYPE_EXPR_NODES + 1,
                ..v
            },
        ),
        (
            "max_generic_metadata_bytes",
            DecodeLimits {
                max_generic_metadata_bytes: crate::MAX_SUPPORTED_GENERIC_METADATA_BYTES + 1,
                ..d
            },
            VerifyLimits {
                max_generic_metadata_bytes: crate::MAX_SUPPORTED_GENERIC_METADATA_BYTES + 1,
                ..v
            },
        ),
    ];
    for (what, dl, vl) in cases {
        assert!(matches!(
            decode_with_limits(&[], &dl).unwrap_err(),
            DecodeError::UnsupportedLimit { what: w, .. } if w == what
        ));
        assert!(matches!(
            run(&BytecodeModule::new(), &vl).0,
            Err(VerifyError::UnsupportedLimit { what: w, .. }) if w == what
        ));
    }
    // One definition of the L14/L15 defaults serves both consumers.
    assert_eq!(
        d.max_captures_per_closure,
        crate::DEFAULT_CAPTURES_PER_CLOSURE
    );
    assert_eq!(
        v.max_captures_per_closure,
        crate::DEFAULT_CAPTURES_PER_CLOSURE
    );
    assert_eq!(
        d.max_function_type_params,
        crate::DEFAULT_FUNCTION_TYPE_PARAMS
    );
    assert_eq!(
        v.max_function_type_params,
        crate::DEFAULT_FUNCTION_TYPE_PARAMS
    );
}

#[test]
fn limit_ceilings_are_rejected_as_configuration_before_any_work() {
    let empty = encode(&BytecodeModule::new()).unwrap();
    let ok_d = DecodeLimits {
        max_captures_per_closure: MAX_SUPPORTED_CAPTURES_PER_CLOSURE,
        max_function_type_params: MAX_SUPPORTED_FUNCTION_TYPE_PARAMS,
        ..DecodeLimits::default()
    };
    assert!(decode_with_limits(&empty, &ok_d).is_ok());
    for (caps, params, what) in [
        (
            MAX_SUPPORTED_CAPTURES_PER_CLOSURE + 1,
            255,
            "max_captures_per_closure",
        ),
        (
            256,
            MAX_SUPPORTED_FUNCTION_TYPE_PARAMS + 1,
            "max_function_type_params",
        ),
    ] {
        let l = DecodeLimits {
            max_captures_per_closure: caps,
            max_function_type_params: params,
            ..DecodeLimits::default()
        };
        // The configuration error is reported even for an empty (invalid) input: before the input is read.
        assert!(matches!(
            decode_with_limits(&[], &l).unwrap_err(),
            DecodeError::UnsupportedLimit { what: w, .. } if w == what
        ));
        let v = VerifyLimits {
            max_captures_per_closure: caps,
            max_function_type_params: params,
            ..VerifyLimits::default()
        };
        assert!(matches!(
            run(&BytecodeModule::new(), &v).0,
            Err(VerifyError::UnsupportedLimit { what: w, .. }) if w == what
        ));
    }
    // The verifier accepts both ceilings as configuration and verifies a module under them.
    let at_ceiling = VerifyLimits {
        max_captures_per_closure: MAX_SUPPORTED_CAPTURES_PER_CLOSURE,
        max_function_type_params: MAX_SUPPORTED_FUNCTION_TYPE_PARAMS,
        ..VerifyLimits::default()
    };
    let main_only = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()])],
    );
    assert_eq!(run(&main_only, &at_ceiling).0, Ok(()));
    // The largest representable values are configuration errors on both layers, never clamped.
    let max_d = DecodeLimits {
        max_captures_per_closure: u16::MAX,
        max_function_type_params: u16::MAX,
        ..DecodeLimits::default()
    };
    assert!(matches!(
        decode_with_limits(&[], &max_d).unwrap_err(),
        DecodeError::UnsupportedLimit { .. }
    ));
    let max_v = VerifyLimits {
        max_captures_per_closure: u16::MAX,
        max_function_type_params: u16::MAX,
        ..VerifyLimits::default()
    };
    assert!(matches!(
        run(&main_only, &max_v).0,
        Err(VerifyError::UnsupportedLimit { .. })
    ));
    assert_eq!(MAX_SUPPORTED_CAPTURES_PER_CLOSURE, 4096);
    assert_eq!(MAX_SUPPORTED_FUNCTION_TYPE_PARAMS, 4096);
    assert_eq!(DecodeLimits::default().max_captures_per_closure, 256);
    assert_eq!(DecodeLimits::default().max_function_type_params, 255);
    assert_eq!(VerifyLimits::default().max_captures_per_closure, 256);
    assert_eq!(VerifyLimits::default().max_function_type_params, 255);
}

// ---- Verifier: function kinds and target restrictions (directly constructed modules) ------------------

#[test]
fn verifier_rejects_invalid_kind_and_capture_combinations() {
    let mut f = plain("main", vec![], unit(), 1, vec![ret_unit()]);
    f.captures = vec![value_slot()];
    assert_eq!(
        err(&module(vec![], vec![], vec![f])),
        VerifyError::MalformedFunctionKind { func: 0 }
    );
}

#[test]
fn verifier_enforces_every_function_kind_target_restriction() {
    let main = |code: Vec<Instr>| plain("main", vec![], unit(), 4, code);
    // A direct call to a closure body.
    let m = module(
        vec![],
        vec![],
        vec![
            main(vec![
                Instr::Call {
                    func: FuncIdx(1),
                    base: Reg(0),
                    argc: 0,
                    dst: Reg(0),
                    targs: vec![],
                },
                ret_unit(),
            ]),
            closure_body(vec![]),
        ],
    );
    assert_eq!(
        err(&m),
        VerifyError::DirectCallToClosureBody { func: 0, pc: 0 }
    );
    // A plain function value of a closure body.
    let m = module(
        vec![],
        vec![],
        vec![
            main(vec![make_func(0, 1, vec![]), ret_unit()]),
            closure_body(vec![]),
        ],
    );
    assert_eq!(
        err(&m),
        VerifyError::MakeFuncOnClosureBody { func: 0, pc: 0 }
    );
    // A closure instance of a plain function.
    let m = module(
        vec![],
        vec![],
        vec![
            main(vec![
                Instr::MakeClosure {
                    dst: Reg(0),
                    func: FuncIdx(1),
                    targs: vec![],
                    caps: vec![],
                },
                ret_unit(),
            ]),
            inc(),
        ],
    );
    assert_eq!(err(&m), VerifyError::MakeClosureOnPlain { func: 0, pc: 0 });
    // A capture-operand count that differs from the body's slot count.
    let m = module(
        vec![],
        vec![],
        vec![
            main(vec![
                Instr::MakeClosure {
                    dst: Reg(0),
                    func: FuncIdx(1),
                    targs: vec![],
                    caps: vec![],
                },
                ret_unit(),
            ]),
            closure_body(vec![value_slot()]),
        ],
    );
    assert_eq!(
        err(&m),
        VerifyError::ClosureContract {
            func: 0,
            pc: 0,
            what: "capture operand count != closure body capture-slot count"
        }
    );
    // A capture read in a plain function, and one out of range in a closure body.
    let m = module(
        vec![],
        vec![],
        vec![main(vec![
            Instr::GetCapture {
                dst: Reg(0),
                idx: 0,
            },
            ret_unit(),
        ])],
    );
    assert_eq!(err(&m), VerifyError::GetCaptureInvalid { func: 0, pc: 0 });
    let mut body = closure_body(vec![value_slot()]);
    body.code = vec![
        Instr::GetCapture {
            dst: Reg(0),
            idx: 1,
        },
        ret_unit(),
    ];
    let m = module(vec![], vec![], vec![main(vec![ret_unit()]), body]);
    assert_eq!(err(&m), VerifyError::GetCaptureInvalid { func: 1, pc: 0 });
}

#[test]
fn generic_closure_bodies_cells_load_self_and_open_function_types_verify() {
    // Every construct the format defines for generic code is verified (none is reserved as unsupported): a generic
    // closure body with value and cell slots, cell operations and `LoadSelf` in a generic function, a function value
    // with open type arguments, and a function type over a type parameter in a signature.
    let main = |code: Vec<Instr>| plain("main", vec![], unit(), 4, code);
    let mut gb = closure_body(vec![value_slot()]);
    gb.generic_params = vec![CapabilityBits::empty()];
    ok(&module(vec![], vec![], vec![main(vec![ret_unit()]), gb]));
    let mut gc = closure_body(vec![CaptureSlot {
        kind: CaptureKind::Cell,
        ty: int(),
    }]);
    gc.generic_params = vec![CapabilityBits::empty()];
    ok(&module(vec![], vec![], vec![main(vec![ret_unit()]), gc]));
    // `CellNew` of a closed element type, then `CellGet` and `CellSet`, in a generic function.
    let mut g = plain(
        "g",
        vec![int()],
        unit(),
        3,
        vec![
            Instr::CellNew {
                dst: Reg(1),
                src: Reg(0),
                ty: TypeRef::Open(0),
            },
            Instr::CellGet {
                dst: Reg(2),
                cell: Reg(1),
            },
            Instr::CellSet {
                cell: Reg(1),
                src: Reg(2),
            },
            ret_unit(),
        ],
    );
    g.generic_params = vec![CapabilityBits::empty()];
    g.type_exprs = vec![int()];
    ok(&module(vec![], vec![], vec![main(vec![ret_unit()]), g]));
    let mut g = plain(
        "g",
        vec![],
        unit(),
        1,
        vec![Instr::LoadSelf { dst: Reg(0) }, ret_unit()],
    );
    g.generic_params = vec![CapabilityBits::empty()];
    ok(&module(vec![], vec![], vec![main(vec![ret_unit()]), g]));
    let mut answer = plain(
        "answer",
        vec![],
        int(),
        1,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            ret(0),
        ],
    );
    answer.generic_params = vec![CapabilityBits::empty()];
    let mut outer = plain(
        "outer",
        vec![],
        unit(),
        1,
        vec![make_func(0, 1, vec![TypeExpr::Param(0)]), ret_unit()],
    );
    outer.generic_params = vec![CapabilityBits::empty()];
    let mut m = module(vec![], vec![], vec![main(vec![ret_unit()]), answer, outer]);
    m.consts.intern(Const::Int(42));
    ok(&m);
    let mut ap = plain(
        "ap",
        vec![fty(vec![TypeExpr::Param(0)], TypeExpr::Param(0))],
        unit(),
        1,
        vec![ret_unit()],
    );
    ap.generic_params = vec![CapabilityBits::empty()];
    ok(&module(vec![], vec![], vec![main(vec![ret_unit()]), ap]));
}

#[test]
fn closed_table_kind_and_order_rules() {
    let main = |code: Vec<Instr>| plain("main", vec![], unit(), 2, code);
    let rec = TypeDef::Record {
        name: "R".into(),
        params: vec![],
        fields: vec![],
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    };
    let ft = ClosedEntry::Func(FuncTypeEntry {
        params: vec![],
        ret: ClosedArg::Prim(PrimTy::Int),
    });
    // A construction cannot name a function-type entry.
    let m = module(
        vec![rec.clone()],
        vec![ft.clone()],
        vec![main(vec![
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(0),
                field_regs: vec![],
            },
            ret_unit(),
        ])],
    );
    assert_eq!(
        err(&m),
        VerifyError::CompositeContract {
            func: 0,
            pc: 0,
            what: "construction type is not an instance"
        }
    );
    // A function type referencing itself (not topologically ordered).
    let cyc = ClosedEntry::Func(FuncTypeEntry {
        params: vec![ClosedArg::Ref(0)],
        ret: ClosedArg::Prim(PrimTy::Int),
    });
    let m = module(vec![], vec![cyc], vec![main(vec![ret_unit()])]);
    assert_eq!(
        err(&m),
        VerifyError::InstanceMalformed {
            what: "function-type reference is not acyclic / topologically ordered"
        }
    );
    // A duplicated function type.
    let m = module(vec![], vec![ft.clone(), ft], vec![main(vec![ret_unit()])]);
    assert_eq!(
        err(&m),
        VerifyError::InstanceMalformed {
            what: "duplicate canonical function type in the serialized table"
        }
    );
}

#[test]
fn definition_recursion_through_a_function_type_is_rejected() {
    let m = module(
        vec![TypeDef::Record {
            name: "R".into(),
            params: vec![],
            fields: vec![("f".into(), fty(vec![app(0, vec![])], int()))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()])],
    );
    assert_eq!(
        err(&m),
        VerifyError::TypeDefMalformed {
            what: "recursive (cyclic) type definition"
        }
    );
}

// ---- Verifier: indirect-call typing -------------------------------------------------------------------

/// `main` making `inc`'s value into `r0`, then running `code`; returns the module.
fn with_inc(code: Vec<Instr>, regs: u32, ret_ty: TypeExpr) -> BytecodeModule {
    let mut all = vec![make_func(0, 1, vec![])];
    all.extend(code);
    module(
        vec![],
        vec![],
        vec![plain("main", vec![], ret_ty, regs, all), inc()],
    )
}

fn load_int(dst: u32, m: &mut BytecodeModule) -> Instr {
    let k = m.consts.intern(Const::Int(1));
    Instr::LoadConst { dst: Reg(dst), k }
}

#[test]
fn indirect_call_is_typed_by_the_callee_function_type() {
    // Accepted: r1 := 1; r1 := r0(r1); return.
    let mut m = with_inc(vec![], 2, unit());
    let li = load_int(1, &mut m);
    m.functions[0].code = vec![
        make_func(0, 1, vec![]),
        li.clone(),
        call_ind(1, 1, 0),
        ret_unit(),
    ];
    ok(&m);
    // The callee is not a function.
    let mut bad = m.clone();
    bad.functions[0].code = vec![li.clone(), call_ind(1, 0, 1), ret_unit()];
    assert_eq!(
        err(&bad),
        VerifyError::TypeMismatch {
            func: 0,
            pc: 1,
            expected: "function",
            found: "Int"
        }
    );
    // Argument count differs from the function type's parameter count.
    let mut bad = m.clone();
    bad.functions[0].code = vec![
        make_func(0, 1, vec![]),
        li.clone(),
        call_ind(1, 0, 0),
        ret_unit(),
    ];
    assert_eq!(
        err(&bad),
        VerifyError::ArityMismatch {
            func: 0,
            pc: 2,
            expected: 1,
            found: 0
        }
    );
    // A statically wrong argument type.
    let mut bad = m.clone();
    let kb = bad.consts.intern(Const::Bool(true));
    bad.functions[0].code = vec![
        make_func(0, 1, vec![]),
        Instr::LoadConst { dst: Reg(1), k: kb },
        call_ind(1, 1, 0),
        ret_unit(),
    ];
    assert_eq!(
        err(&bad),
        VerifyError::CallArgTypeMismatch {
            func: 0,
            pc: 2,
            arg: 0,
            expected: "Int",
            found: "Bool"
        }
    );
    // The result has the return type: returning it from a `Unit` function is a return-type mismatch.
    let mut bad = m.clone();
    bad.functions[0].code = vec![
        make_func(0, 1, vec![]),
        li.clone(),
        call_ind(1, 1, 0),
        ret(1),
    ];
    assert_eq!(
        err(&bad),
        VerifyError::ReturnTypeMismatch {
            func: 0,
            pc: 3,
            expected: "Unit",
            found: "Int"
        }
    );
    // The callee read before initialization.
    let mut bad = m.clone();
    bad.functions[0].code = vec![li.clone(), call_ind(1, 1, 0), ret_unit()];
    assert_eq!(
        err(&bad),
        VerifyError::UseOfUninitializedRegister {
            func: 0,
            pc: 1,
            reg: 0
        }
    );
    // The argument window outside the frame.
    let mut bad = m.clone();
    bad.functions[0].code = vec![make_func(0, 1, vec![]), li, call_ind(1, 2, 0), ret_unit()];
    assert_eq!(
        err(&bad),
        VerifyError::ArgRangeOutOfFrame { func: 0, pc: 2 }
    );
}

#[test]
fn a_merged_callee_type_fails_closed() {
    // r0 holds `inc` on one path and `neg` (a different function type) on the other; calling r0 after the
    // join is rejected (the callee type is unknown), even in a non-generic function.
    let neg = plain("neg", vec![boolean()], boolean(), 1, vec![ret(0)]);
    let mut m = module(vec![], vec![], vec![]);
    let kt = m.consts.intern(Const::Bool(true));
    let main = plain(
        "main",
        vec![],
        unit(),
        3,
        vec![
            Instr::LoadConst { dst: Reg(1), k: kt },
            Instr::JumpIfFalse {
                cond: Reg(1),
                target: CodeOffset(4),
            },
            make_func(0, 1, vec![]),
            Instr::Jump {
                target: CodeOffset(5),
            },
            make_func(0, 2, vec![]),
            call_ind(2, 0, 0),
            ret_unit(),
        ],
    );
    m.functions = vec![main, inc(), neg];
    assert_eq!(
        err(&m),
        VerifyError::TypeMismatch {
            func: 0,
            pc: 5,
            expected: "function",
            found: "unknown (merged control-flow join)"
        }
    );
    // The same join of two values of ONE function type is fine.
    let inc2 = plain("inc2", vec![int()], int(), 1, vec![ret(0)]);
    let mut m2 = m.clone();
    m2.functions[2] = inc2;
    m2.functions[0].code[5] = call_ind(2, 1, 0);
    m2.functions[0].num_registers = 4;
    // Provide the argument.
    let k1 = m2.consts.intern(Const::Int(1));
    m2.functions[0]
        .code
        .insert(5, Instr::LoadConst { dst: Reg(2), k: k1 });
    // Re-target the jumps after the insertion (4 → 4, 5 → 5: the join is at pc 5, the load).
    ok(&m2);
}

// ---- Signature identities in the frozen universe -------------------------------------------------------

#[test]
fn make_func_interns_the_signature_identity() {
    let m = with_inc(vec![ret_unit()], 1, unit());
    let reg = natives();
    let __imp2 = crate::test_imported(&m, &reg);
    let v = verify(&__imp2, &reg).expect("verifies");
    let sig = v.sig_id(FuncIdx(1)).expect("Sig(inc) interned");
    assert_eq!(v.func_type(sig), Some((&[ValTy::Int][..], ValTy::Int)));
    assert!(matches!(
        v.frozen_instances()[sig as usize],
        ClosedEntry::Func(_)
    ));
    // `main` is never a value (no `MakeFunc` of it, no `LoadSelf` in it): no signature identity for it.
    assert_eq!(v.sig_id(FuncIdx(0)), None);
}

#[test]
fn generic_function_values_are_executable_instances() {
    // answer<T>() -> Int; main makes answer::<Int> and answer::<Bool>: two executable instances (L6 = 2), one
    // signature identity `fn() -> Int` for both (same structural type).
    let mut answer = plain(
        "answer",
        vec![],
        int(),
        1,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            ret(0),
        ],
    );
    answer.generic_params = vec![CapabilityBits::empty()];
    let main = plain(
        "main",
        vec![],
        unit(),
        2,
        vec![
            make_func(0, 1, vec![int()]),
            make_func(1, 1, vec![boolean()]),
            Instr::ValueEq {
                ne: false,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(1),
            },
            ret_unit(),
        ],
    );
    let mut m = module(vec![], vec![], vec![main, answer]);
    m.consts.intern(Const::Int(42));
    ok(&m);
    let lim = |n: u32| VerifyLimits {
        max_function_instantiations: n,
        ..VerifyLimits::default()
    };
    assert_eq!(run(&m, &lim(2)).0, Ok(()));
    assert_eq!(
        run(&m, &lim(1)).0,
        Err(VerifyError::FunctionInstantiationBudget)
    );
    let reg = natives();
    let __imp3 = crate::test_imported(&m, &reg);
    let v = verify(&__imp3, &reg).unwrap();
    let funcs: Vec<&FuncTypeEntry> = v
        .frozen_instances()
        .iter()
        .filter_map(|e| e.as_func())
        .collect();
    assert_eq!(
        funcs,
        vec![&FuncTypeEntry {
            params: vec![],
            ret: ClosedArg::Prim(PrimTy::Int)
        }]
    );
}

#[test]
fn load_self_is_typed_by_the_signature_identity() {
    // f(x: Int) -> Bool { r1 := LoadSelf; r2 := MakeFunc f; return r1 == r2 } — same type, comparable.
    let f = plain(
        "f",
        vec![int()],
        boolean(),
        3,
        vec![
            Instr::LoadSelf { dst: Reg(1) },
            make_func(2, 1, vec![]),
            Instr::ValueEq {
                ne: false,
                dst: Reg(1),
                a: Reg(1),
                b: Reg(2),
            },
            ret(1),
        ],
    );
    let m = module(
        vec![],
        vec![],
        vec![
            plain("main", vec![], unit(), 1, vec![ret_unit()]),
            f.clone(),
        ],
    );
    ok(&m);
    // Its type is the function type, not the parameter type.
    let mut bad = f;
    bad.code = vec![
        Instr::LoadSelf { dst: Reg(1) },
        Instr::IntArith {
            op: NumBinOp::Add,
            dst: Reg(2),
            a: Reg(1),
            b: Reg(0),
        },
        ret_unit(),
    ];
    bad.ret_ty = unit();
    let m = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), bad],
    );
    assert_eq!(
        err(&m),
        VerifyError::TypeMismatch {
            func: 1,
            pc: 1,
            expected: "Int",
            found: "function"
        }
    );
}

#[test]
fn function_capabilities_are_equatable_and_printable_only() {
    let main = |code: Vec<Instr>| {
        module(
            vec![],
            vec![],
            vec![plain("main", vec![], unit(), 3, code), inc()],
        )
    };
    ok(&main(vec![
        make_func(0, 1, vec![]),
        make_func(1, 1, vec![]),
        Instr::ValueEq {
            ne: true,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        ret_unit(),
    ]));
    assert_eq!(
        err(&main(vec![
            make_func(0, 1, vec![]),
            make_func(1, 1, vec![]),
            Instr::ValueCmp {
                op: CmpOp::Lt,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            ret_unit(),
        ])),
        VerifyError::CapabilityNotAvailable { what: "ValueCmp" }
    );
    // A function type does not satisfy a `Hashable` bound.
    let mut h = plain("h", vec![TypeExpr::Param(0)], unit(), 1, vec![ret_unit()]);
    h.generic_params = vec![CapabilityBits::HASHABLE];
    let m = module(
        vec![],
        vec![],
        vec![
            plain(
                "main",
                vec![],
                unit(),
                2,
                vec![
                    make_func(0, 2, vec![]),
                    Instr::Call {
                        func: FuncIdx(1),
                        base: Reg(0),
                        argc: 1,
                        dst: Reg(1),
                        targs: vec![fty(vec![int()], int())],
                    },
                    ret_unit(),
                ],
            ),
            h,
            inc(),
        ],
    );
    assert_eq!(
        err(&m),
        VerifyError::BoundNotSatisfied {
            what: "call type argument does not satisfy the callee's bound"
        }
    );
}

// ---- Exact accounting (boundary examples) ----------------------------------------------------------

/// A mixed closed table (instances and a function type): typedefs `Box<T>{v: T}` and `Pair<A, B>{a: A, b: B}`;
/// entries `E0 = Box<Int>` (8 bytes / 2 nodes), `E1 = fn(Int) -> E0` (3 + 1 + 5 = 9 / 2), `E2 = Pair<E1, Bool>`
/// (7 + 5 + 1 = 13 / 2): 30 bytes for the closed table. Serialized L5: only the function type `E1` charges its
/// `1 + p` = 2 nodes; the serialized instances `E0` and `E2` charge none (the format-v4 rule, kept in
/// format v5; a *generated* instance would charge `1 + p`). Every other charged structure, by the unit table: the
/// slot `Box.v` = `Param` (3 bytes, 1 node); `Pair.a`, `Pair.b` = `Param` each (3, 1); `main`'s return `Unit`
/// (1, 1). Total `T₁₀ = 30 + 3 + 6 + 1 = 40`, `T₅ = 2 + 1 + 2 + 1 = 6`.
fn mixed_table_module() -> BytecodeModule {
    module(
        vec![
            TypeDef::Record {
                name: "Box".into(),
                params: vec![CapabilityBits::empty()],
                fields: vec![("v".into(), TypeExpr::Param(0))],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            },
            TypeDef::Record {
                name: "Pair".into(),
                params: vec![CapabilityBits::empty(), CapabilityBits::empty()],
                fields: vec![
                    ("a".into(), TypeExpr::Param(0)),
                    ("b".into(), TypeExpr::Param(1)),
                ],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            },
        ],
        vec![
            ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![ClosedArg::Prim(PrimTy::Int)],
            }),
            ClosedEntry::Func(FuncTypeEntry {
                params: vec![ClosedArg::Prim(PrimTy::Int)],
                ret: ClosedArg::Ref(0),
            }),
            ClosedEntry::Instance(InstanceEntry {
                base: 1,
                args: vec![ClosedArg::Ref(1), ClosedArg::Prim(PrimTy::Bool)],
            }),
        ],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()])],
    )
}

#[test]
fn mixed_closed_table_is_charged_exactly_on_both_entry_paths() {
    use crate::verify_generic::{entry_nodes, entry_wire, serialized_entry_nodes};
    let m = mixed_table_module();
    // (exact wire bytes, generated-entry L5, serialized-entry L5) per entry.
    let sizes: Vec<(u64, u64, u64)> = m
        .closed
        .iter()
        .map(|e| (entry_wire(e), entry_nodes(e), serialized_entry_nodes(e)))
        .collect();
    assert_eq!(sizes, vec![(8, 2, 0), (9, 2, 2), (13, 2, 0)]);
    // T₅ = 6 discriminates the accounting: charging the serialized instances (`1 + p` each) would need 10, and
    // not charging the function type would accept 5.
    let (t10, t5) = (40u64, 6u64);
    // Decoder path.
    let bytes = encode(&m).unwrap();
    let dl = |b: u64, n: u64| DecodeLimits {
        max_generic_metadata_bytes: b,
        max_type_expr_nodes: n,
        ..DecodeLimits::default()
    };
    assert!(decode_with_limits(&bytes, &dl(t10, t5)).is_ok());
    assert_eq!(
        decode_with_limits(&bytes, &dl(t10 - 1, t5)).unwrap_err(),
        DecodeError::MetadataBudget
    );
    assert_eq!(
        decode_with_limits(&bytes, &dl(t10, t5 - 1)).unwrap_err(),
        DecodeError::TypeExprBudget
    );
    // The rejection happens before the last charged entry is stored: a budget that ends inside the last
    // entry's argument vector fails on that entry (its header was charged: 40 − 1 bytes is inside E2).
    // Directly constructed path (the verifier's own accounting, no decoder involved): identical totals.
    let (r, st) = run(&m, &VerifyLimits::default());
    assert_eq!(r, Ok(()));
    assert_eq!((st.l10, st.l5), (t10, t5));
    let vl = |b: u64, n: u64| VerifyLimits {
        max_generic_metadata_bytes: b,
        max_type_expr_nodes: n,
        ..VerifyLimits::default()
    };
    assert_eq!(run(&m, &vl(t10, t5)).0, Ok(()));
    assert_eq!(
        run(&m, &vl(t10 - 1, t5)).0,
        Err(VerifyError::MetadataBudget)
    );
    assert_eq!(
        run(&m, &vl(t10, t5 - 1)).0,
        Err(VerifyError::TypeExprBudget)
    );
    // The table pre-bound of a directly constructed module: before the 3 entries, 10 L10 bytes are charged (the
    // definitions and signature); every entry charges at least 3. With 10 + 3·3 − 1 = 18 the table is rejected
    // before any entry is charged (L10 stays at 10); with 19 it passes the pre-bound and fails on an entry (L10 has
    // grown past 10).
    let (r, st) = run(&m, &vl(18, t5));
    assert_eq!((r, st.l10), (Err(VerifyError::MetadataBudget), 10));
    let (r, st) = run(&m, &vl(19, t5));
    assert_eq!(r, Err(VerifyError::MetadataBudget));
    assert!(st.l10 > 10, "{}", st.l10);
}

/// `answer<T>() -> Int`; `main` makes `answer::<Int>` at `sites` sites.
fn duplicate_sites(sites: usize) -> BytecodeModule {
    let mut answer = plain(
        "answer",
        vec![],
        int(),
        1,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            ret(0),
        ],
    );
    answer.generic_params = vec![CapabilityBits::empty()];
    let mut code: Vec<Instr> = (0..sites).map(|_| make_func(0, 1, vec![int()])).collect();
    code.push(ret_unit());
    let mut m = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, code), answer],
    );
    m.consts.intern(Const::Int(42));
    m
}

#[test]
fn generated_duplicates_charge_interning_twice_and_retention_once() {
    // Two `MakeFunc` sites of `answer::<Int>` produce the same generated signature identity `fn() -> Int`.
    // Each site is one interning attempt, so the second site pays L7 `1 + n` (n = 1: the return type; no
    // parameters) again — a hit is never free — but adds no L5/L10 retention. Per extra identical site in the
    // non-generic `main` (processed once, as part of `main`'s executable instance), the exact L7 work is:
    // the type argument's substitution 1, the signature's return substitution 1, the interning attempt
    // 1 + 1 = 2, the recording of the instance's identity for execution 1 + 1 = 2 (keyed by the target and its one
    // type argument), the instantiation-key hashing 1 + 1 = 2 (a deduplicated hit) — 8; the site's static type —
    // the type argument 1, the function-type node 1, its return 1 — 3. Total 11. Retention: only the site's own
    // serialized type argument (`Int`: 1 node, 1 byte), never a second entry.
    let (r1, a) = run(&duplicate_sites(1), &VerifyLimits::default());
    let (r2, b) = run(&duplicate_sites(2), &VerifyLimits::default());
    assert_eq!((r1, r2), (Ok(()), Ok(())));
    assert_eq!(b.l7 - a.l7, 11);
    assert_eq!(b.l5 - a.l5, 1);
    assert_eq!(b.l10 - a.l10, 1);
    let reg = natives();
    let m1 = duplicate_sites(1);
    let m2 = duplicate_sites(2);
    let __imp4 = crate::test_imported(&m1, &reg);
    let v1 = verify(&__imp4, &reg).unwrap();
    let __imp5 = crate::test_imported(&m2, &reg);
    let v2 = verify(&__imp5, &reg).unwrap();
    assert_eq!(v1.frozen_instances(), v2.frozen_instances());
    assert_eq!(v1.generated_instances(), 1);
}

#[test]
fn a_generated_instance_charges_l5_and_the_same_serialized_instance_does_not() {
    // `f(x: Box<Int>)`. Generated path: the closed table is empty, so the verifier interns `Box<Int>` from the
    // signature (`1 + p` = 2 L5 nodes). Serialized path: the table holds `Box<Int>`, which charges no L5 node (the
    // inherited rule) and the signature's interning attempt is a hit. Identical L10, L5 differing by exactly 2.
    let gen = module(
        vec![TypeDef::Record {
            name: "Box".into(),
            params: vec![CapabilityBits::empty()],
            fields: vec![("v".into(), TypeExpr::Param(0))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }],
        vec![],
        vec![
            plain("main", vec![], unit(), 1, vec![ret_unit()]),
            plain("f", vec![app(0, vec![int()])], unit(), 2, vec![ret_unit()]),
        ],
    );
    let mut ser = gen.clone();
    ser.closed = vec![ClosedEntry::Instance(InstanceEntry {
        base: 0,
        args: vec![ClosedArg::Prim(PrimTy::Int)],
    })];
    let (rg, sg) = run(&gen, &VerifyLimits::default());
    let (rs, ss) = run(&ser, &VerifyLimits::default());
    assert_eq!((rg, rs), (Ok(()), Ok(())));
    assert_eq!(sg.l5, ss.l5 + 2, "generated {} serialized {}", sg.l5, ss.l5);
    assert_eq!(sg.l10, ss.l10);
    // The same serialized module through the decoder charges the same L5 as the verifier's serialized path.
    let bytes = encode(&ser).unwrap();
    let dl = |n: u64| DecodeLimits {
        max_type_expr_nodes: n,
        ..DecodeLimits::default()
    };
    let decoded_l5 = (0..=64u64)
        .find(|&n| decode_with_limits(&bytes, &dl(n)).is_ok())
        .expect("decodes within 64 nodes");
    // The decoder sees only the serialized type expressions (the generated entry does not exist on the wire).
    assert_eq!(decoded_l5, ss.l5);
}

// ---- Demand-driven signature identities: exact L4 boundaries ----------------------------------------------

/// `Box<T> { v: T }`; `main` (optionally making a value of `f`); `f(x: Box^k<Int>)`, optionally using `LoadSelf`.
fn depth_module(k: usize, make_value: bool, load_self: bool) -> BytecodeModule {
    let mut ty = int();
    for _ in 0..k {
        ty = app(0, vec![ty]);
    }
    let mut main_code = Vec::new();
    if make_value {
        main_code.push(make_func(0, 1, vec![]));
    }
    main_code.push(ret_unit());
    let mut f_code = Vec::new();
    if load_self {
        f_code.push(Instr::LoadSelf { dst: Reg(1) });
    }
    f_code.push(ret_unit());
    module(
        vec![TypeDef::Record {
            name: "Box".into(),
            params: vec![CapabilityBits::empty()],
            fields: vec![("v".into(), TypeExpr::Param(0))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }],
        vec![],
        vec![
            plain("main", vec![], unit(), 1, main_code),
            plain("f", vec![ty], unit(), 2, f_code),
        ],
    )
}

#[test]
fn signature_identities_are_interned_only_on_demand_at_the_exact_depth_limit() {
    let l4 = |d: u32| VerifyLimits {
        max_instantiation_depth: d,
        ..VerifyLimits::default()
    };
    // A parameter type at the limit (3) is accepted when `f` is only a function: no signature identity exists.
    assert_eq!(run(&depth_module(3, false, false), &l4(3)).0, Ok(()));
    // Making a value of `f` needs `Sig(f)` = `fn(Box^3<Int>) -> Unit`, one level deeper (4): rejected at 3,
    // accepted at 4. The same through `LoadSelf` alone (no `MakeFunc` anywhere).
    for (value, this) in [(true, false), (false, true)] {
        assert_eq!(
            run(&depth_module(3, value, this), &l4(3)).0,
            Err(VerifyError::InstantiationTooDeep),
            "make_value={value} load_self={this}"
        );
        assert_eq!(run(&depth_module(3, value, this), &l4(4)).0, Ok(()));
        // A parameter one level shallower puts the signature exactly at the limit: accepted.
        assert_eq!(run(&depth_module(2, value, this), &l4(3)).0, Ok(()));
    }
    // The parameter type itself one past the limit is rejected whether or not a value is made.
    assert_eq!(
        run(&depth_module(4, false, false), &l4(3)).0,
        Err(VerifyError::InstantiationTooDeep)
    );
}

// ---- The closure never rescans a function body per executable instance --------------------------------------

/// `Box<T> { v: T }`; `g<T>()` with a body of `body_len` instructions (no `LoadSelf`); `main` calls `g` with `m`
/// distinct closed type arguments `Box^i<Int>` (i = 0 … m − 1): `m` executable instances of one body.
fn many_instances_module(m: usize, body_len: usize) -> BytecodeModule {
    let mut main_code = Vec::new();
    for i in 0..m {
        let mut t = int();
        for _ in 0..i {
            t = app(0, vec![t]);
        }
        main_code.push(Instr::Call {
            func: FuncIdx(1),
            base: Reg(0),
            argc: 0,
            dst: Reg(0),
            targs: vec![t],
        });
    }
    main_code.push(ret_unit());
    let mut g_code: Vec<Instr> = (0..body_len)
        .map(|_| Instr::Move {
            dst: Reg(0),
            src: Reg(0),
        })
        .collect();
    g_code.insert(
        0,
        Instr::LoadConst {
            dst: Reg(0),
            k: ConstIdx(0),
        },
    );
    g_code.push(ret_unit());
    let mut g = plain("g", vec![], unit(), 1, g_code);
    g.generic_params = vec![CapabilityBits::empty()];
    let mut module = module(
        vec![TypeDef::Record {
            name: "Box".into(),
            params: vec![CapabilityBits::empty()],
            fields: vec![("v".into(), TypeExpr::Param(0))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        }],
        vec![],
        vec![plain("main", vec![], unit(), 1, main_code), g],
    );
    module.consts.intern(Const::Int(1));
    module
}

#[test]
fn function_bodies_are_scanned_once_per_function_not_per_instance() {
    // The closure processes every executable instance (its per-instance, charged work grows with their number),
    // but whether a body uses `LoadSelf` is determined once per function by the pre-pass: the number of whole-body
    // scans equals the number of functions (2) whatever the number of instances.
    let (r1, s1) = run(&many_instances_module(1, 2000), &VerifyLimits::default());
    let (r24, s24) = run(&many_instances_module(24, 2000), &VerifyLimits::default());
    assert_eq!((r1, r24), (Ok(()), Ok(())));
    assert!(
        s24.l7_after_closure > s1.l7_after_closure,
        "the closure processed more instances: {} vs {}",
        s24.l7_after_closure,
        s1.l7_after_closure
    );
    assert_eq!((s1.body_scans, s24.body_scans), (2, 2));
}

// ---- Closed `MakeFunc` sites of generic functions that are never instantiated -----------------------------------

#[test]
fn the_signature_of_a_make_func_in_an_uncalled_generic_function_is_interned() {
    // h<U>(x: U) -> U; g<T>() { r0 := h::<Int> } is never called; main does nothing. The closed table is empty, so
    // no serialized entry supplies `fn(Int) -> Int`: only the closure root for the closed `MakeFunc` sites of
    // generic functions (sites the instance worklist alone would never reach) interns `Sig(h, [Int])`, which the
    // symbolic verification of g's body needs to type the value.
    let mut h = plain(
        "h",
        vec![TypeExpr::Param(0)],
        TypeExpr::Param(0),
        1,
        vec![ret(0)],
    );
    h.generic_params = vec![CapabilityBits::empty()];
    let mut g = plain(
        "g",
        vec![],
        unit(),
        1,
        vec![make_func(0, 1, vec![int()]), ret_unit()],
    );
    g.generic_params = vec![CapabilityBits::empty()];
    let m = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), h, g],
    );
    assert!(m.closed.is_empty());
    let (r, _) = run(&m, &VerifyLimits::default());
    assert_eq!(r, Ok(()));
}

// ---- Supported ceilings of the verifier's aggregate work limits -----------------------------------------------------

#[test]
fn an_unsupported_work_limit_is_rejected_before_the_module_instruction_count_is_checked() {
    use crate::verify::MAX_SUPPORTED_FIXPOINT_WORK;
    // The first check that depends on the module is its total instruction count. A two-instruction module fails it
    // under a supported limit of one instruction...
    let two = module(
        vec![],
        vec![],
        vec![plain(
            "main",
            vec![],
            unit(),
            1,
            vec![ret_unit(), ret_unit()],
        )],
    );
    let limits = |fixpoint: u64| VerifyLimits {
        max_total_instructions: 1,
        max_fixpoint_work: fixpoint,
        ..VerifyLimits::default()
    };
    assert_eq!(
        run(&two, &limits(MAX_SUPPORTED_FIXPOINT_WORK)).0,
        Err(VerifyError::ResourceLimitExceeded {
            what: "total instructions"
        })
    );
    // ...but with an unsupported fixpoint-work limit the configuration is reported instead: it is validated first.
    for configured in [MAX_SUPPORTED_FIXPOINT_WORK + 1, u64::MAX] {
        assert_eq!(
            run(&two, &limits(configured)).0,
            Err(VerifyError::UnsupportedLimit {
                what: "max_fixpoint_work",
                configured,
                supported_max: MAX_SUPPORTED_FIXPOINT_WORK,
            })
        );
    }
}

/// Boundary check kept out of the ordinary suite: it builds a module just above the total-instruction ceiling
/// (about 300 MB). Run it explicitly, under a memory limit, with
/// `cargo test -p pura-bytecode --lib -- --ignored the_total_instruction_ceiling_is_checked_before_the_instruction_count`.
#[test]
#[ignore = "boundary check: builds a module above the instruction ceiling (~300 MB); run explicitly"]
fn the_total_instruction_ceiling_is_checked_before_the_instruction_count() {
    use crate::verify::MAX_SUPPORTED_TOTAL_INSTRUCTIONS;
    // A module that would fail the instruction-count check even under an unsupported limit of ceiling + 1: the
    // configuration must be reported, not the count.
    let n = usize::try_from(MAX_SUPPORTED_TOTAL_INSTRUCTIONS + 2).expect("fits");
    let big = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit(); n])],
    );
    let limits = VerifyLimits {
        max_total_instructions: MAX_SUPPORTED_TOTAL_INSTRUCTIONS + 1,
        ..VerifyLimits::default()
    };
    assert_eq!(
        run(&big, &limits).0,
        Err(VerifyError::UnsupportedLimit {
            what: "max_total_instructions",
            configured: MAX_SUPPORTED_TOTAL_INSTRUCTIONS + 1,
            supported_max: MAX_SUPPORTED_TOTAL_INSTRUCTIONS,
        })
    );
}

#[test]
fn work_limit_ceilings_are_enforced_before_any_module_dependent_work() {
    use crate::verify::{MAX_SUPPORTED_FIXPOINT_WORK, MAX_SUPPORTED_TOTAL_INSTRUCTIONS};
    assert_eq!(MAX_SUPPORTED_FIXPOINT_WORK, 67_108_864);
    assert_eq!(MAX_SUPPORTED_TOTAL_INSTRUCTIONS, 4_194_304);
    // The ceilings equal the defaults, so default acceptance is unchanged.
    let d = VerifyLimits::default();
    assert_eq!(
        (d.max_fixpoint_work, d.max_total_instructions),
        (
            MAX_SUPPORTED_FIXPOINT_WORK,
            MAX_SUPPORTED_TOTAL_INSTRUCTIONS
        )
    );
    let valid = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()])],
    );
    // A module that is itself invalid (a function without code): the configuration is rejected first.
    let invalid = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![])],
    );
    let fix = |n: u64| VerifyLimits {
        max_fixpoint_work: n,
        ..VerifyLimits::default()
    };
    let ins = |n: u64| VerifyLimits {
        max_total_instructions: n,
        ..VerifyLimits::default()
    };
    // Exactly the ceiling, and lower values, are supported.
    for limits in [
        fix(MAX_SUPPORTED_FIXPOINT_WORK),
        fix(1_000),
        ins(MAX_SUPPORTED_TOTAL_INSTRUCTIONS),
        ins(10),
    ] {
        assert_eq!(run(&valid, &limits).0, Ok(()));
        assert_eq!(
            run(&invalid, &limits).0,
            Err(VerifyError::EmptyFunctionCode { func: 0 }),
            "a supported configuration reaches the module check"
        );
    }
    // One above the ceiling, and u64::MAX, are rejected — never clamped — whether or not the module is valid.
    for configured in [MAX_SUPPORTED_FIXPOINT_WORK + 1, u64::MAX] {
        for m in [&valid, &invalid] {
            assert_eq!(
                run(m, &fix(configured)).0,
                Err(VerifyError::UnsupportedLimit {
                    what: "max_fixpoint_work",
                    configured,
                    supported_max: MAX_SUPPORTED_FIXPOINT_WORK,
                })
            );
        }
    }
    for configured in [MAX_SUPPORTED_TOTAL_INSTRUCTIONS + 1, u64::MAX] {
        for m in [&valid, &invalid] {
            assert_eq!(
                run(m, &ins(configured)).0,
                Err(VerifyError::UnsupportedLimit {
                    what: "max_total_instructions",
                    configured,
                    supported_max: MAX_SUPPORTED_TOTAL_INSTRUCTIONS,
                })
            );
        }
    }
}

// ---- Closures: creation and capture typing ----------------------------------------------------------------------

/// A closure body `() -> Int` with one value slot of type `slot`, returning its capture (read as `slot`).
fn reading_body(slot: TypeExpr) -> FunctionChunk {
    let mut f = plain(
        "body",
        vec![],
        slot.clone(),
        1,
        vec![
            Instr::GetCapture {
                dst: Reg(0),
                idx: 0,
            },
            ret(0),
        ],
    );
    f.kind = FunctionKind::ClosureBody;
    f.captures = vec![CaptureSlot {
        kind: CaptureKind::Value,
        ty: slot,
    }];
    f
}
fn make_closure(dst: u32, func: u32, caps: Vec<u32>) -> Instr {
    Instr::MakeClosure {
        dst: Reg(dst),
        func: FuncIdx(func),
        targs: vec![],
        caps: caps.into_iter().map(Reg).collect(),
    }
}

#[test]
fn a_closure_is_verified_with_its_capture_typed_by_its_slot() {
    // main { r0 := 7; r1 := closure[r0]; r0 := r1(); return }: the operand has the slot's type; the instance has the
    // body's signature; `GetCapture` yields the slot's type, which the body returns.
    let m = module(
        vec![],
        vec![],
        vec![
            plain(
                "main",
                vec![],
                unit(),
                2,
                vec![
                    Instr::LoadConst {
                        dst: Reg(0),
                        k: ConstIdx(0),
                    },
                    make_closure(1, 1, vec![0]),
                    call_ind(0, 0, 1),
                    ret_unit(),
                ],
            ),
            reading_body(int()),
        ],
    );
    let mut m = m;
    m.consts.intern(Const::Int(7));
    ok(&m);
}

#[test]
fn a_capture_operand_must_be_initialized_and_have_exactly_its_slot_type() {
    let with_main = |code: Vec<Instr>, slot: TypeExpr| {
        let mut m = module(
            vec![],
            vec![],
            vec![plain("main", vec![], unit(), 2, code), reading_body(slot)],
        );
        m.consts.intern(Const::Bool(true));
        m
    };
    // A `Bool` operand for an `Int` slot.
    let m = with_main(
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            make_closure(1, 1, vec![0]),
            ret_unit(),
        ],
        int(),
    );
    assert_eq!(
        err(&m),
        VerifyError::ClosureContract {
            func: 0,
            pc: 1,
            what: "capture operand type != capture slot type"
        }
    );
    // An uninitialized operand.
    let m = with_main(vec![make_closure(1, 1, vec![0]), ret_unit()], int());
    assert_eq!(
        err(&m),
        VerifyError::UseOfUninitializedRegister {
            func: 0,
            pc: 0,
            reg: 0
        }
    );
    // A capture read used at the wrong type: the body's slot is `Bool` but it returns `Int`.
    let mut wrong = reading_body(boolean());
    wrong.ret_ty = int();
    let mut m = module(
        vec![],
        vec![],
        vec![
            plain(
                "main",
                vec![],
                unit(),
                2,
                vec![
                    Instr::LoadConst {
                        dst: Reg(0),
                        k: ConstIdx(0),
                    },
                    make_closure(1, 1, vec![0]),
                    ret_unit(),
                ],
            ),
            wrong,
        ],
    );
    m.consts.intern(Const::Bool(true));
    assert!(
        matches!(err(&m), VerifyError::ReturnTypeMismatch { func: 1, .. }),
        "{:?}",
        err(&m)
    );
}

#[test]
fn load_self_in_a_closure_body_has_the_body_signature() {
    // body() -> Int { r0 := self; r0 := r0() (an indirect self-call typed by the body's signature); return r0 }.
    let mut body = plain(
        "body",
        vec![],
        int(),
        1,
        vec![Instr::LoadSelf { dst: Reg(0) }, call_ind(0, 0, 0), ret(0)],
    );
    body.kind = FunctionKind::ClosureBody;
    let m = module(
        vec![],
        vec![],
        vec![
            plain(
                "main",
                vec![],
                unit(),
                1,
                vec![make_closure(0, 1, vec![]), ret_unit()],
            ),
            body,
        ],
    );
    ok(&m);
}

#[test]
fn generic_and_metadata_budgets_have_supported_ceilings_checked_before_any_module_work() {
    use crate::verify::{
        MAX_SUPPORTED_CAPABILITY_DERIVATION_WORK, MAX_SUPPORTED_DISTINCT_INSTANTIATIONS,
        MAX_SUPPORTED_FUNCTION_INSTANTIATIONS, MAX_SUPPORTED_GENERIC_METADATA_BYTES,
        MAX_SUPPORTED_SUBSTITUTION_WORK, MAX_SUPPORTED_TYPE_EXPR_NODES,
    };
    // Pinned independently of the implementation.
    assert_eq!(MAX_SUPPORTED_DISTINCT_INSTANTIATIONS, 4096);
    assert_eq!(MAX_SUPPORTED_TYPE_EXPR_NODES, 65_536);
    assert_eq!(MAX_SUPPORTED_FUNCTION_INSTANTIATIONS, 4096);
    assert_eq!(MAX_SUPPORTED_SUBSTITUTION_WORK, 1_048_576);
    assert_eq!(MAX_SUPPORTED_CAPABILITY_DERIVATION_WORK, 1_048_576);
    assert_eq!(MAX_SUPPORTED_GENERIC_METADATA_BYTES, 16_777_216);
    let d = VerifyLimits::default();
    assert_eq!(
        (
            u64::from(d.max_distinct_instantiations),
            d.max_type_expr_nodes,
            u64::from(d.max_function_instantiations),
            d.max_substitution_work,
            d.max_capability_derivation_work,
            d.max_generic_metadata_bytes
        ),
        (4096, 65_536, 4096, 1_048_576, 1_048_576, 16_777_216),
        "the ceilings equal the defaults"
    );
    let valid = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()])],
    );
    // A module that fails the first module-dependent check (its instruction count) under a supported limit of one.
    let two = module(
        vec![],
        vec![],
        vec![plain(
            "main",
            vec![],
            unit(),
            1,
            vec![ret_unit(), ret_unit()],
        )],
    );
    type Set = fn(&mut VerifyLimits, u64);
    let cases: [(&str, u64, Set); 6] = [
        ("max_distinct_instantiations", 4096, |l, v| {
            l.max_distinct_instantiations = u32::try_from(v).unwrap_or(u32::MAX)
        }),
        ("max_type_expr_nodes", 65_536, |l, v| {
            l.max_type_expr_nodes = v
        }),
        ("max_function_instantiations", 4096, |l, v| {
            l.max_function_instantiations = u32::try_from(v).unwrap_or(u32::MAX)
        }),
        ("max_substitution_work", 1_048_576, |l, v| {
            l.max_substitution_work = v
        }),
        ("max_capability_derivation_work", 1_048_576, |l, v| {
            l.max_capability_derivation_work = v
        }),
        ("max_generic_metadata_bytes", 16_777_216, |l, v| {
            l.max_generic_metadata_bytes = v
        }),
    ];
    for (what, ceiling, set) in cases {
        let with = |v: u64, max_total: u64| {
            let mut l = VerifyLimits {
                max_total_instructions: max_total,
                ..VerifyLimits::default()
            };
            set(&mut l, v);
            l
        };
        // The ceiling and a lower value are supported: the module checks are reached.
        for v in [ceiling, ceiling / 2] {
            assert_eq!(run(&valid, &with(v, 4)).0, Ok(()), "{what} = {v}");
            assert_eq!(
                run(&two, &with(v, 1)).0,
                Err(VerifyError::ResourceLimitExceeded {
                    what: "total instructions"
                }),
                "{what} = {v}"
            );
        }
        // One above and the largest representable value are rejected first, never clamped.
        let max = if what.ends_with("instantiations") {
            u64::from(u32::MAX)
        } else {
            u64::MAX
        };
        for v in [ceiling + 1, max] {
            for m in [&valid, &two] {
                assert_eq!(
                    run(m, &with(v, 1)).0,
                    Err(VerifyError::UnsupportedLimit {
                        what,
                        configured: v,
                        supported_max: ceiling,
                    }),
                    "{what} = {v}"
                );
            }
        }
    }
}

// ---- Cells: authorized ownership, exposure, function-free element types, the closed table ------------------------

/// `R { v: Int }` (def 0, closed entry 0) and `E { A(Int) }` (def 1, closed entry 1).
fn cell_defs() -> (Vec<TypeDef>, Vec<ClosedEntry>) {
    (
        vec![
            TypeDef::Record {
                name: "R".into(),
                params: vec![],
                fields: vec![("v".into(), int())],
                visibility: crate::FieldVisibility::ALL_PUBLIC,
            },
            TypeDef::Enum {
                name: "E".into(),
                params: vec![],
                variants: vec![EnumVariant {
                    name: "A".into(),
                    payloads: vec![int()],
                }],
                intrinsic: None,
            },
        ],
        vec![
            ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![],
            }),
            ClosedEntry::Instance(InstanceEntry {
                base: 1,
                args: vec![],
            }),
        ],
    )
}

/// A module whose `main` starts with `r0 := 1; r1 := cell(r0)` (an `Int` cell, its type in `main`'s closed table),
/// then runs `rest`. Function 1 is `f(x: Int)`, 2 a closure body with an `Int` value slot, 3 one with an `Int` cell
/// slot. Constants: 0 = `1`, 1 = `true`.
fn with_cell(rest: Vec<Instr>) -> BytecodeModule {
    let (defs, closed) = cell_defs();
    let mut code = vec![
        Instr::LoadConst {
            dst: Reg(0),
            k: ConstIdx(0),
        },
        Instr::CellNew {
            dst: Reg(1),
            src: Reg(0),
            ty: TypeRef::Open(0),
        },
    ];
    code.extend(rest);
    let mut main = plain("main", vec![], unit(), 6, code);
    main.type_exprs = vec![int()];
    let f = plain("f", vec![int()], unit(), 1, vec![ret_unit()]);
    let mut vbody = plain("vbody", vec![], unit(), 1, vec![ret_unit()]);
    vbody.kind = FunctionKind::ClosureBody;
    vbody.captures = vec![value_slot()];
    let mut cbody = plain(
        "cbody",
        vec![],
        unit(),
        2,
        vec![
            Instr::GetCapture {
                dst: Reg(0),
                idx: 0,
            },
            Instr::CellGet {
                dst: Reg(1),
                cell: Reg(0),
            },
            Instr::CellSet {
                cell: Reg(0),
                src: Reg(1),
            },
            ret_unit(),
        ],
    );
    cbody.kind = FunctionKind::ClosureBody;
    cbody.captures = vec![CaptureSlot {
        kind: CaptureKind::Cell,
        ty: int(),
    }];
    let mut m = module(defs, closed, vec![main, f, vbody, cbody]);
    m.consts.intern(Const::Int(1));
    m.consts.intern(Const::Bool(true));
    m
}

#[test]
fn cells_verify_in_every_authorized_position() {
    // A cell moved, read, written, captured by a cell slot, and read and written through the capture in the body.
    let m = with_cell(vec![
        Instr::Move {
            dst: Reg(2),
            src: Reg(1),
        },
        Instr::CellGet {
            dst: Reg(3),
            cell: Reg(2),
        },
        Instr::CellSet {
            cell: Reg(2),
            src: Reg(3),
        },
        make_closure(4, 3, vec![2]),
        ret_unit(),
    ]);
    ok(&m);
}

#[test]
fn every_value_use_of_a_cell_is_a_cell_misuse() {
    let r = Reg;
    let misuse = |pc: u32| VerifyError::CellMisuse { func: 0, pc };
    let cases: Vec<(&str, Vec<Instr>, u32)> = vec![
        ("return", vec![Instr::Return { src: Some(r(1)) }], 2),
        (
            "call argument",
            vec![
                Instr::Call {
                    func: FuncIdx(1),
                    base: r(1),
                    argc: 1,
                    dst: r(2),
                    targs: vec![],
                },
                ret_unit(),
            ],
            2,
        ),
        (
            "native argument (print)",
            vec![
                Instr::CallNative {
                    native: NativeIdx(0),
                    base: r(1),
                    argc: 1,
                    dst: r(2),
                },
                ret_unit(),
            ],
            2,
        ),
        ("indirect callee", vec![call_ind(1, 0, 1), ret_unit()], 2),
        (
            "record field",
            vec![
                Instr::NewRecord {
                    dst: r(2),
                    ty: TypeRef::Instance(0),
                    field_regs: vec![r(1)],
                },
                ret_unit(),
            ],
            2,
        ),
        (
            "enum payload",
            vec![
                Instr::NewEnum {
                    dst: r(2),
                    ty: TypeRef::Instance(1),
                    variant: 0,
                    arg_regs: vec![r(1)],
                },
                ret_unit(),
            ],
            2,
        ),
        (
            "field-store source",
            vec![
                Instr::NewRecord {
                    dst: r(2),
                    ty: TypeRef::Instance(0),
                    field_regs: vec![r(0)],
                },
                Instr::SetField {
                    target: r(2),
                    field_idx: 0,
                    value: r(1),
                },
                ret_unit(),
            ],
            3,
        ),
        (
            "value equality",
            vec![
                Instr::ValueEq {
                    ne: false,
                    dst: r(2),
                    a: r(1),
                    b: r(1),
                },
                ret_unit(),
            ],
            2,
        ),
        (
            "composite equality",
            vec![
                Instr::CompositeEq {
                    ne: false,
                    dst: r(2),
                    a: r(1),
                    b: r(1),
                },
                ret_unit(),
            ],
            2,
        ),
        (
            "ordering",
            vec![
                Instr::ValueCmp {
                    op: CmpOp::Lt,
                    dst: r(2),
                    a: r(1),
                    b: r(1),
                },
                ret_unit(),
            ],
            2,
        ),
        (
            "arithmetic",
            vec![
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: r(2),
                    a: r(1),
                    b: r(0),
                },
                ret_unit(),
            ],
            2,
        ),
        (
            "a cell of cells",
            vec![
                Instr::CellSet {
                    cell: r(1),
                    src: r(1),
                },
                ret_unit(),
            ],
            2,
        ),
        (
            "a cell in a value slot",
            vec![make_closure(2, 2, vec![1]), ret_unit()],
            2,
        ),
        (
            "a value in a cell slot",
            vec![make_closure(2, 3, vec![0]), ret_unit()],
            2,
        ),
        (
            "a cell read of a value",
            vec![
                Instr::CellGet {
                    dst: r(2),
                    cell: r(0),
                },
                ret_unit(),
            ],
            2,
        ),
    ];
    for (what, rest, pc) in cases {
        assert_eq!(err(&with_cell(rest)), misuse(pc), "{what}");
    }
}

#[test]
fn a_register_joining_a_cell_and_a_value_cannot_be_used() {
    // r4 := true; if !r4 goto L; r5 := r1 (the cell); goto M; L: r5 := r0 (an Int); M: <use r5>. The join poisons r5:
    // reading it as a value, and reading it as a cell, are both misuses.
    let join = |use_: Instr| {
        with_cell(vec![
            Instr::LoadConst {
                dst: Reg(4),
                k: ConstIdx(1),
            }, // 2
            Instr::JumpIfFalse {
                cond: Reg(4),
                target: CodeOffset(6),
            }, // 3
            Instr::Move {
                dst: Reg(5),
                src: Reg(1),
            }, // 4
            Instr::Jump {
                target: CodeOffset(7),
            }, // 5
            Instr::Move {
                dst: Reg(5),
                src: Reg(0),
            }, // 6
            use_, // 7
            ret_unit(),
        ])
    };
    let value_use = Instr::IntArith {
        op: NumBinOp::Add,
        dst: Reg(2),
        a: Reg(5),
        b: Reg(0),
    };
    let cell_use = Instr::CellGet {
        dst: Reg(2),
        cell: Reg(5),
    };
    for u in [value_use, cell_use] {
        assert_eq!(err(&join(u)), VerifyError::CellMisuse { func: 0, pc: 7 });
    }
}

#[test]
fn cell_element_types_must_be_function_free() {
    // Function-typed and function-containing element types — directly, through a record field, through a record of a
    // record with a function field, and through a phantom argument of a generic record — are rejected; a generic
    // record applied to Int is accepted.
    let fn_ty = fty(vec![], int());
    let defs = vec![
        TypeDef::Record {
            name: "WithFn".into(),
            params: vec![],
            fields: vec![("f".into(), fn_ty.clone())],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
        TypeDef::Record {
            name: "Outer".into(),
            params: vec![],
            fields: vec![("w".into(), app(0, vec![]))],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
        TypeDef::Record {
            name: "Phantom".into(),
            params: vec![CapabilityBits::empty()],
            fields: vec![("n".into(), int())],
            visibility: crate::FieldVisibility::ALL_PUBLIC,
        },
    ];
    let cell_of = |te: TypeExpr| {
        let mut main = plain(
            "main",
            vec![],
            unit(),
            2,
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                Instr::CellNew {
                    dst: Reg(1),
                    src: Reg(0),
                    ty: TypeRef::Open(0),
                },
                ret_unit(),
            ],
        );
        main.type_exprs = vec![te];
        let mut m = module(defs.clone(), vec![], vec![main]);
        m.consts.intern(Const::Int(1));
        m
    };
    let not_ff = VerifyError::CellNotFunctionFree { func: 0, pc: 1 };
    for te in [
        fn_ty.clone(),
        app(0, vec![]),
        app(1, vec![]),
        app(2, vec![fn_ty.clone()]),
    ] {
        assert_eq!(err(&cell_of(te.clone())), not_ff, "{te:?}");
    }
    // Function-free: the element type check passes (the content's own type then decides).
    assert_eq!(
        err(&cell_of(app(2, vec![int()]))),
        VerifyError::TypeMismatch {
            func: 0,
            pc: 1,
            expected: "composite",
            found: "Int"
        }
    );
    // A cell capture slot with a function element type, in a non-generic closure body.
    let mut body = plain("body", vec![], unit(), 1, vec![ret_unit()]);
    body.kind = FunctionKind::ClosureBody;
    body.captures = vec![CaptureSlot {
        kind: CaptureKind::Cell,
        ty: fn_ty,
    }];
    let m = module(
        defs.clone(),
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), body],
    );
    assert_eq!(
        err(&m),
        VerifyError::CellSlotNotFunctionFree { func: 1, slot: 0 }
    );
}

#[test]
fn the_closed_table_of_a_non_generic_function_serves_cells_only() {
    // An open construction in non-generic code stays rejected, even with a closed table to name.
    let m = with_cell(vec![
        Instr::NewRecord {
            dst: Reg(2),
            ty: TypeRef::Open(0),
            field_regs: vec![Reg(0)],
        },
        ret_unit(),
    ]);
    assert_eq!(
        err(&m),
        VerifyError::CompositeContract {
            func: 0,
            pc: 2,
            what: "open TypeRef in a non-generic function"
        }
    );
    // An unused entry is validated and charged like a used one: one more `Int` entry costs exactly one more L5 node
    // and L10's one byte; a malformed unused entry is rejected.
    let base = with_cell(vec![ret_unit()]);
    let mut more = base.clone();
    more.functions[0].type_exprs.push(int());
    let (r0, s0) = run(&base, &VerifyLimits::default());
    let (r1, s1) = run(&more, &VerifyLimits::default());
    assert_eq!((r0, r1), (Ok(()), Ok(())));
    assert_eq!((s1.l5 - s0.l5, s1.l10 - s0.l10), (1, 1));
    let mut bad = base.clone();
    bad.functions[0].type_exprs.push(app(99, vec![]));
    assert!(matches!(err(&bad), VerifyError::TypeArityMismatch { .. }));
    // Round trip through the format.
    let bytes = encode(&more).unwrap();
    let back = decode(&bytes).unwrap();
    assert_eq!(back.functions[0].type_exprs, more.functions[0].type_exprs);
    assert_eq!(back.functions[0].code, more.functions[0].code);
    assert_eq!(encode(&back).unwrap(), bytes);
}

#[test]
fn function_freedom_is_charged_to_l9_exactly() {
    // The same defs (R { v: Int } and an enum) and `main` code, with no cell, a cell of `Int` (its table entry: one
    // node = 1 unit), and a cell of `R` (the closed entry: memo lookup 1 + entry 1 + R's slot-function-freedom:
    // lookup 1 + one slot node 1 = 4 units).
    let (defs, closed) = cell_defs();
    let build = |cell: Option<TypeRef>| {
        let mut code = vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Instance(0),
                field_regs: vec![Reg(0)],
            },
        ];
        match cell {
            Some(TypeRef::Open(e)) => code.push(Instr::CellNew {
                dst: Reg(2),
                src: Reg(0),
                ty: TypeRef::Open(e),
            }),
            Some(t) => code.push(Instr::CellNew {
                dst: Reg(2),
                src: Reg(1),
                ty: t,
            }),
            None => {}
        }
        code.push(ret_unit());
        let mut main = plain("main", vec![], unit(), 3, code);
        main.type_exprs = vec![int()];
        let mut m = module(defs.clone(), closed.clone(), vec![main]);
        m.consts.intern(Const::Int(1));
        m
    };
    let l9 = |m: &BytecodeModule| {
        let (r, s) = run(m, &VerifyLimits::default());
        assert_eq!(r, Ok(()));
        s.l9
    };
    let none = l9(&build(None));
    assert_eq!(l9(&build(Some(TypeRef::Open(0)))) - none, 1);
    assert_eq!(l9(&build(Some(TypeRef::Instance(0)))) - none, 4);
}

#[path = "function_tests/generic_values.rs"]
mod generic_values;

#[path = "function_tests/cell_negatives.rs"]
mod cell_negatives;

#[path = "function_tests/upval_negatives.rs"]
mod upval_negatives;

#[test]
fn a_non_generic_table_is_checked_for_parameters_by_its_charged_walk() {
    // main's table holds `Box<T>` (2 nodes). The walk that charges the table also finds the parameter: with a node
    // budget that admits only the application node, the module is refused for the budget before the parameter is
    // examined; with exactly 2 nodes it is refused for the open entry. A depth violation in the same entry is found
    // first (the entry is validated, then its parameters refused). The decoder agrees on all three; it reads the `Box`
    // field type (1 node) and `main`'s return type (1 node) before the table, so its two budgets are 3 and 4.
    let boxdef = TypeDef::Record {
        name: "Box".into(),
        params: vec![CapabilityBits::empty()],
        fields: vec![("v".into(), TypeExpr::Param(0))],
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    };
    let with_table = |te: TypeExpr| {
        let mut main = plain("main", vec![], unit(), 1, vec![ret_unit()]);
        main.type_exprs = vec![te];
        module(vec![boxdef.clone()], vec![], vec![main])
    };
    let open = with_table(app(0, vec![TypeExpr::Param(0)]));
    let vl = |n: u64| VerifyLimits {
        max_type_expr_nodes: n,
        ..VerifyLimits::default()
    };
    let dl = |n: u64| DecodeLimits {
        max_type_expr_nodes: n,
        ..DecodeLimits::default()
    };
    let bytes = encode(&open).unwrap();
    assert_eq!(run(&open, &vl(1)).0, Err(VerifyError::TypeExprBudget));
    assert_eq!(
        decode_with_limits(&bytes, &dl(3)).unwrap_err(),
        DecodeError::TypeExprBudget
    );
    assert_eq!(
        run(&open, &vl(2)).0,
        Err(VerifyError::OpenTableInNonGeneric { func: 0 })
    );
    assert_eq!(
        decode_with_limits(&bytes, &dl(4)).unwrap_err(),
        DecodeError::OpenTableInNonGeneric
    );
    // `Box<Box<…<T>…>>` one level deeper than the depth limit, with the parameter at the bottom.
    let mut deep = TypeExpr::Param(0);
    for _ in 0..=VerifyLimits::default().max_instantiation_depth {
        deep = app(0, vec![deep]);
    }
    let deep_m = with_table(deep);
    assert_eq!(
        run(&deep_m, &VerifyLimits::default()).0,
        Err(VerifyError::InstantiationTooDeep)
    );
    assert_eq!(
        decode(&encode(&deep_m).unwrap()).unwrap_err(),
        DecodeError::InstantiationTooDeep
    );
}

#[test]
fn the_type_parameter_limit_has_a_supported_ceiling() {
    // L1's supported ceiling equals its default (16). The ceiling itself is accepted on both layers (a module with a
    // 16-parameter declaration verifies under it); 17 and the largest representable value are configuration errors
    // reported before any input is read or any module-dependent work, never clamped; lower values stay valid.
    assert_eq!(MAX_SUPPORTED_TYPE_PARAMS_PER_DECL, 16);
    assert_eq!(DecodeLimits::default().max_type_params_per_decl, 16);
    assert_eq!(VerifyLimits::default().max_type_params_per_decl, 16);
    let mut g = plain("g", vec![], unit(), 1, vec![ret_unit()]);
    g.generic_params = vec![CapabilityBits::empty(); 16];
    let m = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![ret_unit()]), g],
    );
    let bytes = encode(&m).unwrap();
    let dl = |n: u16| DecodeLimits {
        max_type_params_per_decl: n,
        ..DecodeLimits::default()
    };
    let vl = |n: u32| VerifyLimits {
        max_type_params_per_decl: n,
        ..VerifyLimits::default()
    };
    assert!(decode_with_limits(&bytes, &dl(16)).is_ok());
    assert_eq!(run(&m, &vl(16)).0, Ok(()));
    for n in [17, u16::MAX] {
        // Rejected even for an empty (invalid) input: the configuration is checked first.
        assert_eq!(
            decode_with_limits(&[], &dl(n)).unwrap_err(),
            DecodeError::UnsupportedLimit {
                what: "max_type_params_per_decl",
                configured: u64::from(n),
                supported_max: 16
            }
        );
    }
    for n in [17, u32::MAX] {
        assert_eq!(
            run(&m, &vl(n)).0,
            Err(VerifyError::UnsupportedLimit {
                what: "max_type_params_per_decl",
                configured: u64::from(n),
                supported_max: 16
            })
        );
    }
    // A lower configuration still bounds declarations exactly.
    assert!(matches!(
        decode_with_limits(&bytes, &dl(15)).unwrap_err(),
        DecodeError::TooManyTypeParams { .. }
    ));
    assert!(matches!(
        run(&m, &vl(15)).0,
        Err(VerifyError::TooManyTypeParams { .. })
    ));
}

#[test]
fn the_type_parameter_ceiling_is_checked_before_module_work() {
    // A module whose only function has no code fails the first module-dependent check (`EmptyFunctionCode`). An L1
    // configuration above its ceiling is reported instead — the configuration is validated before any module work.
    let bad = module(
        vec![],
        vec![],
        vec![plain("main", vec![], unit(), 1, vec![])],
    );
    assert!(matches!(
        run(&bad, &VerifyLimits::default()).0,
        Err(VerifyError::EmptyFunctionCode { func: 0 })
    ));
    for n in [17, u32::MAX] {
        let lim = VerifyLimits {
            max_type_params_per_decl: n,
            ..VerifyLimits::default()
        };
        assert_eq!(
            run(&bad, &lim).0,
            Err(VerifyError::UnsupportedLimit {
                what: "max_type_params_per_decl",
                configured: u64::from(n),
                supported_max: 16
            })
        );
    }
}

#[test]
fn in_memory_composites_are_admitted_up_to_65535_members() {
    // A module built directly in memory gets the same member bound as one the decoder produces.
    let module_with = |def: TypeDef| {
        let mut m = BytecodeModule::new();
        m.type_defs.push(def);
        m.closed.push(ClosedEntry::from(InstanceEntry {
            base: 0,
            args: vec![],
        }));
        m
    };
    let variants = |n: usize, payloads: usize| TypeDef::Enum {
        name: "E".into(),
        params: vec![],
        variants: (0..n)
            .map(|i| EnumVariant {
                name: format!("V{i}"),
                payloads: vec![int(); payloads],
            })
            .collect(),
        intrinsic: None,
    };
    let record = |n: usize| TypeDef::Record {
        name: "R".into(),
        params: vec![],
        fields: (0..n).map(|i| (format!("f{i}"), int())).collect(),
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    };
    let over = VerifyError::TypeDefMalformed {
        what: "composite with more than 65,535 members",
    };
    for def in [variants(65_535, 0), variants(1, 65_535), record(65_535)] {
        assert_eq!(run(&module_with(def), &VerifyLimits::default()).0, Ok(()));
    }
    for def in [variants(65_536, 0), variants(1, 65_536), record(65_536)] {
        assert_eq!(
            run(&module_with(def), &VerifyLimits::default()).0,
            Err(over.clone())
        );
    }
}

#[test]
fn in_memory_record_visibility_must_match_its_fields() {
    // Field visibility has no execution semantics, but a module built in memory must describe the fields it has: the
    // verifier rejects a visibility built for more fields than the record declares, and accepts every fitting one
    // (all public, a mix, all private).
    let module_with = |n_fields: usize, flags: &[bool]| {
        let mut m = BytecodeModule::new();
        m.type_defs.push(TypeDef::Record {
            name: "R".into(),
            params: vec![],
            fields: (0..n_fields).map(|i| (format!("f{i}"), int())).collect(),
            visibility: crate::FieldVisibility::from_private_flags(flags.iter().copied()),
        });
        m.closed.push(ClosedEntry::from(InstanceEntry {
            base: 0,
            args: vec![],
        }));
        m
    };
    let malformed = VerifyError::TypeDefMalformed {
        what: "record field visibility does not match its fields",
    };
    for (n, flags) in [
        (2, &[][..]),
        (2, &[false, false][..]),
        (2, &[false, true][..]),
        (2, &[true, false][..]),
        (2, &[true, true][..]),
        (0, &[][..]),
    ] {
        assert_eq!(
            run(&module_with(n, flags), &VerifyLimits::default()).0,
            Ok(()),
            "{n} {flags:?}"
        );
    }
    for (n, flags) in [
        // Public position 2 does not exist in a two-field record.
        (2, &[true, false, false][..]),
        // Public positions 0 and 1 fit, but the only private field (2) is not one of the record's.
        (2, &[false, false, true][..]),
        // A visibility with a private field on a record with no fields.
        (0, &[true][..]),
    ] {
        assert_eq!(
            run(&module_with(n, flags), &VerifyLimits::default()).0,
            Err(malformed.clone()),
            "{n} {flags:?}"
        );
    }
}
