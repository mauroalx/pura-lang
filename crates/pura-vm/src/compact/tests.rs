use super::*;
use pura_bytecode::{FunctionChunk, NativeIdx, TypeExpr, TypeRef};

/// The represented instructions mapped back to the decoded form (the inverse of [`lower`] on its non-`General` image).
fn raise(c: &CInstr) -> Option<Instr> {
    Some(match *c {
        CInstr::LoadConst { dst, k } => Instr::LoadConst { dst, k },
        CInstr::Move { dst, src } => Instr::Move { dst, src },
        CInstr::IntArith { op, dst, a, b } => Instr::IntArith { op, dst, a, b },
        CInstr::IntBits { op, dst, a, b } => Instr::IntBits { op, dst, a, b },
        CInstr::IntAdd { dst, a, b } => Instr::IntArith {
            op: pura_bytecode::NumBinOp::Add,
            dst,
            a,
            b,
        },
        CInstr::IntSub { dst, a, b } => Instr::IntArith {
            op: pura_bytecode::NumBinOp::Sub,
            dst,
            a,
            b,
        },
        CInstr::IntLt { dst, a, b } => Instr::IntCmp {
            op: pura_bytecode::CmpOp::Lt,
            dst,
            a,
            b,
        },
        CInstr::IntLe { dst, a, b } => Instr::IntCmp {
            op: pura_bytecode::CmpOp::Le,
            dst,
            a,
            b,
        },
        CInstr::FloatArith { op, dst, a, b } => Instr::FloatArith { op, dst, a, b },
        CInstr::FloatAdd { dst, a, b } => Instr::FloatArith {
            op: NumBinOp::Add,
            dst,
            a,
            b,
        },
        CInstr::FloatSub { dst, a, b } => Instr::FloatArith {
            op: NumBinOp::Sub,
            dst,
            a,
            b,
        },
        CInstr::FloatMul { dst, a, b } => Instr::FloatArith {
            op: NumBinOp::Mul,
            dst,
            a,
            b,
        },
        CInstr::NegInt { dst, a } => Instr::NegInt { dst, a },
        CInstr::NegFloat { dst, a } => Instr::NegFloat { dst, a },
        CInstr::Not { dst, a } => Instr::Not { dst, a },
        CInstr::IntCmp { op, dst, a, b } => Instr::IntCmp { op, dst, a, b },
        CInstr::FloatCmp { op, dst, a, b } => Instr::FloatCmp { op, dst, a, b },
        CInstr::BoolEq { ne, dst, a, b } => Instr::BoolEq { ne, dst, a, b },
        CInstr::Jump { target } => Instr::Jump { target },
        CInstr::JumpIfFalse { cond, target } => Instr::JumpIfFalse { cond, target },
        CInstr::GetField {
            dst,
            src,
            field_idx,
        } => Instr::GetField {
            dst,
            src,
            field_idx,
        },
        // Produced only by `lower_fast` (extension tier), never by `lower`.
        CInstr::Ext { .. } => return None,
        CInstr::SetField {
            target,
            field_idx,
            value,
        } => Instr::SetField {
            target,
            field_idx,
            value,
        },
        CInstr::Call {
            func,
            base,
            argc,
            dst,
        } => Instr::Call {
            func,
            base,
            argc,
            dst,
            targs: Vec::new(),
        },
        CInstr::CallFast {
            func,
            base,
            argc,
            dst,
            ..
        } => Instr::Call {
            func,
            base: Reg(u32::from(base)),
            argc,
            dst: Reg(u32::from(dst)),
            targs: Vec::new(),
        },
        CInstr::ReturnFast { src, .. } => Instr::Return { src },
        CInstr::CallIndirect {
            base, argc, callee, ..
        } => Instr::CallIndirect { base, argc, callee },
        CInstr::Return { src } => Instr::Return { src },
        CInstr::IntOpK { .. }
        | CInstr::IntCmpKJf { .. }
        | CInstr::IntCmpJf { .. }
        | CInstr::IntCmpGeKJf { .. }
        | CInstr::IntCmpGeJf { .. }
        | CInstr::FloatCmpJf { .. }
        | CInstr::IntAddJ { .. }
        | CInstr::Move2 { .. }
        | CInstr::LoadIntK { .. }
        | CInstr::LoadIntKR { .. }
        | CInstr::LoadUnit { .. }
        | CInstr::LoadUnitMove { .. }
        | CInstr::MoveR { .. } => return None,
        CInstr::NewRecK { dst, n, f, ty } => Instr::NewRecord {
            dst: Reg(u32::from(dst)),
            ty: TypeRef::Instance(ty),
            field_regs: f[..usize::from(n)]
                .iter()
                .map(|r| Reg(u32::from(*r)))
                .collect(),
        },
        CInstr::General | CInstr::OptMatch { .. } => return None,
    })
}

/// One sample of every instruction variant at the operand extremes (zero and the representable maxima of every
/// field), plus the variants whose lowering depends on a list (empty vs non-empty type arguments).
fn samples() -> Vec<Instr> {
    let mut v = Vec::new();
    for r in [0u32, 1, u32::MAX - 1, u32::MAX] {
        let (x, y, z) = (Reg(r), Reg(u32::MAX - r), Reg(r / 2));
        let w = [0u16, u16::MAX][(r & 1) as usize];
        v.extend([
            Instr::LoadConst {
                dst: x,
                k: ConstIdx(u32::MAX - r),
            },
            Instr::Move { dst: x, src: y },
            Instr::IntArith {
                op: NumBinOp::Rem,
                dst: x,
                a: y,
                b: z,
            },
            Instr::FloatArith {
                op: NumBinOp::Div,
                dst: x,
                a: y,
                b: z,
            },
            Instr::NegInt { dst: x, a: y },
            Instr::NegFloat { dst: x, a: y },
            Instr::Not { dst: x, a: y },
            Instr::IntCmp {
                op: CmpOp::Ge,
                dst: x,
                a: y,
                b: z,
            },
            Instr::FloatCmp {
                op: CmpOp::Ne,
                dst: x,
                a: y,
                b: z,
            },
            Instr::BoolEq {
                ne: r & 1 == 1,
                dst: x,
                a: y,
                b: z,
            },
            Instr::Jump {
                target: CodeOffset(r),
            },
            Instr::JumpIfFalse {
                cond: x,
                target: CodeOffset(u32::MAX - r),
            },
            Instr::GetField {
                dst: x,
                src: y,
                field_idx: w,
            },
            Instr::SetField {
                target: x,
                field_idx: w,
                value: y,
            },
            Instr::Call {
                func: FuncIdx(r),
                base: x,
                argc: w,
                dst: y,
                targs: vec![],
            },
            Instr::CallIndirect {
                base: x,
                argc: w,
                callee: y,
            },
            Instr::Return { src: None },
            Instr::Return { src: Some(x) },
        ]);
    }
    let t = TypeRef::Instance(0);
    v.extend([
        Instr::Call {
            func: FuncIdx(0),
            base: Reg(0),
            argc: 0,
            dst: Reg(0),
            targs: vec![TypeExpr::Param(0)],
        },
        Instr::StrEq {
            ne: false,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        },
        Instr::CallNative {
            native: NativeIdx(0),
            base: Reg(0),
            argc: 1,
            dst: Reg(0),
        },
        Instr::NewRecord {
            dst: Reg(0),
            ty: t,
            field_regs: vec![Reg(1); 3],
        },
        Instr::NewEnum {
            dst: Reg(0),
            ty: t,
            variant: 1,
            arg_regs: vec![],
        },
        Instr::GetTag {
            dst: Reg(0),
            src: Reg(1),
        },
        Instr::GetPayload {
            dst: Reg(0),
            src: Reg(1),
            variant: 0,
            slot: 0,
        },
        Instr::MatchDispatch {
            scrutinee: Reg(0),
            arms: vec![(0, CodeOffset(1))],
            default: CodeOffset(2),
        },
        Instr::CompositeEq {
            ne: true,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        },
        Instr::ValueEq {
            ne: false,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        },
        Instr::ValueCmp {
            op: CmpOp::Lt,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
        },
        Instr::MakeFunc {
            dst: Reg(0),
            func: FuncIdx(0),
            targs: vec![],
        },
        Instr::MakeClosure {
            dst: Reg(0),
            func: FuncIdx(0),
            targs: vec![],
            caps: vec![Reg(1)],
        },
        Instr::GetCapture {
            dst: Reg(0),
            idx: 0,
        },
        Instr::CellNew {
            dst: Reg(0),
            src: Reg(1),
            ty: t,
        },
        Instr::CellGet {
            dst: Reg(0),
            cell: Reg(1),
        },
        Instr::CellSet {
            cell: Reg(0),
            src: Reg(1),
        },
        Instr::LoadSelf { dst: Reg(0) },
        Instr::UpvalOpen {
            dst: Reg(0),
            src: Reg(1),
            ty: t,
        },
        Instr::UpvalClose { reg: Reg(0) },
        Instr::GetUpval {
            dst: Reg(0),
            idx: 0,
        },
        Instr::SetUpval {
            idx: 0,
            src: Reg(1),
        },
        Instr::CleanupPushClosure {
            func: FuncIdx(0),
            targs: vec![],
            caps: vec![],
        },
        Instr::CleanupPushDispose {
            handle: Reg(0),
            ty: 0,
        },
        Instr::CleanupRun {
            dst: Reg(0),
            ctx: None,
        },
        Instr::ErrAppend {
            dst: Reg(0),
            primary: Reg(1),
            secondary: Reg(2),
        },
    ]);
    v
}

/// Every represented instruction round-trips exactly (no operand truncated or altered); everything else, including a
/// direct call with type arguments, is `General` (the general dispatch reads the original).
#[test]
fn lowering_preserves_every_operand_and_marks_the_rest_general() {
    let mut represented = 0;
    for i in samples() {
        let c = lower(&i);
        match raise(&c) {
            Some(back) => {
                assert_eq!(back, i, "round trip of {i:?}");
                represented += 1;
            }
            None => {
                let generic_call = matches!(&i, Instr::Call { targs, .. } if !targs.is_empty());
                let listed = !matches!(
                    i,
                    Instr::LoadConst { .. }
                        | Instr::Move { .. }
                        | Instr::IntArith { .. }
                        | Instr::FloatArith { .. }
                        | Instr::NegInt { .. }
                        | Instr::NegFloat { .. }
                        | Instr::Not { .. }
                        | Instr::IntCmp { .. }
                        | Instr::FloatCmp { .. }
                        | Instr::BoolEq { .. }
                        | Instr::Jump { .. }
                        | Instr::JumpIfFalse { .. }
                        | Instr::GetField { .. }
                        | Instr::SetField { .. }
                        | Instr::Call { .. }
                        | Instr::CallIndirect { .. }
                        | Instr::Return { .. }
                );
                assert!(generic_call || listed, "{i:?} must be represented");
            }
        }
    }
    // A `NewRecord` naming its type directly with at most four field registers below 2^16 is also represented.
    let new_rec = samples()
        .iter()
        .filter(|i| {
            matches!(i, Instr::NewRecord { dst, ty: TypeRef::Instance(_), field_regs }
                if field_regs.len() <= 4 && dst.0 <= 0xFFFF && field_regs.iter().all(|r| r.0 <= 0xFFFF))
        })
        .count();
    assert!(
        new_rec >= 1,
        "the samples include a representable NewRecord"
    );
    assert_eq!(
        represented,
        4 * 18 + new_rec,
        "every represented sample at every extreme"
    );
    assert_eq!(std::mem::size_of::<CInstr>(), 16);
    assert!(std::mem::align_of::<CInstr>() <= 4);
}

fn module_of(lens: &[usize]) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    for (k, &n) in lens.iter().enumerate() {
        let mut f = FunctionChunk::new(format!("f{k}"), 0);
        f.code = (0..n)
            .map(|i| Instr::Jump {
                target: CodeOffset(i as u32),
            })
            .collect();
        m.functions.push(f);
    }
    m
}

/// One compact entry per pc in every function (empty functions included); the charge is exact: the limit equal to the
/// charge builds, one byte less refuses with nothing retained and the running charge unchanged; the charge adds to what
/// the run already charged; arithmetic overflow refuses.
#[test]
fn the_stream_has_one_entry_per_pc_and_is_charged_exactly_before_allocation() {
    let m = module_of(&[3, 0, 1, 5]);
    let need = 9 * 16 + 5 * 4;
    let at = |max: u64, already: u64| {
        let limits = Limits {
            max_decoded_bytes: max,
            ..Limits::default()
        };
        let mut charged = already;
        (
            CompactCode::build(&m, None, None, &limits, &mut charged),
            charged,
        )
    };
    let (ok, charged) = at(need, 0);
    let c = ok.unwrap();
    assert_eq!(charged, need);
    for (f, n) in [(0u32, 3usize), (1, 0), (2, 1), (3, 5)] {
        let s = c.of(f);
        assert_eq!(s.len(), n);
        assert!(s
            .iter()
            .zip(&m.functions[f as usize].code)
            .all(|(ci, i)| *ci == lower(i)));
    }
    assert!(c.retained_bytes() >= need);
    let (refused, charged) = at(need - 1, 0);
    assert_eq!(
        refused.unwrap_err(),
        VmError::DecodedBytesExceeded { max: need - 1 }
    );
    assert_eq!(charged, 0, "nothing charged on refusal");
    let (refused, charged) = at(need + 9, 10);
    assert!(refused.is_err());
    assert_eq!(charged, 10);
    let (ok, charged) = at(need + 10, 10);
    assert!(ok.is_ok());
    assert_eq!(charged, need + 10);
    let (refused, _) = at(u64::MAX, u64::MAX - 1);
    assert!(refused.is_err(), "overflow of the running charge refuses");
    assert_eq!(CompactCode::bytes_for(u64::MAX, 1), None);
    assert_eq!(CompactCode::bytes_for(1, u64::MAX), None);
    // An empty module: only the function index (one entry).
    let (ok, charged) = {
        let e = module_of(&[]);
        let mut charged = 0;
        (
            CompactCode::build(&e, None, None, &Limits::default(), &mut charged),
            charged,
        )
    };
    assert!(ok.is_ok());
    assert_eq!(charged, 4);
}

/// Derivation: parameters that may hold a reference are in the set; every destination of a non-inline instruction is (including an
/// indirect call's argument base and a `LoadConst` of a string); inline-result destinations and a `LoadConst` of a
/// non-string are not; instructions that write no register add nothing. Charge exact; one byte less refused.
#[test]
fn reference_register_sets_follow_the_written_value_kinds() {
    use pura_bytecode::{Const, FunctionChunk, NumBinOp};
    let r = Reg;
    let mut m = BytecodeModule::new();
    let ks = m.consts.intern(Const::Str("s".into()));
    let ki = m.consts.intern(Const::Int(1));
    let mut f = FunctionChunk::new("f", 2);
    f.num_registers = 70;
    // Parameter 0 may hold a reference (Str), parameter 1 is scalar (Int): only parameter 0 is a member.
    f.params_ty = vec![
        pura_bytecode::TypeExpr::Prim(pura_bytecode::PrimTy::Str),
        pura_bytecode::TypeExpr::Prim(pura_bytecode::PrimTy::Int),
    ];
    f.code = vec![
        Instr::LoadConst { dst: r(2), k: ki },
        Instr::LoadConst { dst: r(3), k: ks },
        Instr::IntArith {
            op: NumBinOp::Add,
            dst: r(4),
            a: r(2),
            b: r(2),
        },
        Instr::Move {
            dst: r(5),
            src: r(2),
        },
        Instr::CallIndirect {
            base: r(66),
            argc: 0,
            callee: r(3),
        },
        Instr::GetTag {
            dst: r(6),
            src: r(3),
        },
        Instr::SetField {
            target: r(7),
            field_idx: 0,
            value: r(3),
        },
        Instr::Return { src: None },
    ];
    m.functions.push(f);
    let mut charged = 0;
    let sets = RefSets::build(&m, &Limits::default(), &mut charged).unwrap();
    let set = sets.of(0);
    let members: Vec<u32> = (0..70).filter(|&x| set.contains(x)).collect();
    assert_eq!(set.members_in(0, 70).collect::<Vec<_>>(), members);
    assert_eq!(
        set.members_in(4, 66).collect::<Vec<_>>(),
        vec![5, 7],
        "lo inclusive, hi exclusive"
    );
    assert_eq!(set.members_in(0, 2).collect::<Vec<_>>(), vec![0]);
    assert_eq!(
        set.members_in(1, 2).count(),
        0,
        "the Int parameter is not a member"
    );
    assert_eq!(
        members,
        vec![0, 3, 5, 7, 66],
        "Str param 0; string const 3; Move 5; SetField target 7 (copy-on-write); CallIndirect base 66"
    );
    assert_eq!(
        charged,
        5 * 4 + 2 * 8,
        "5 listed registers (Str param 0; destinations 3, 5, 7, 66) + 2 entries"
    );
    let mut c = 0;
    let tight = Limits {
        max_decoded_bytes: 5 * 4 + 2 * 8 - 1,
        ..Limits::default()
    };
    assert_eq!(
        RefSets::build(&m, &tight, &mut c).unwrap_err(),
        VmError::DecodedBytesExceeded {
            max: 5 * 4 + 2 * 8 - 1
        }
    );
    assert_eq!(c, 0, "a refusal charges nothing");
}

/// The classification covers every instruction variant (the same samples as the round-trip test): exactly the
/// documented inline-result variants are inline, exactly the documented non-writing variants write nothing.
#[test]
fn every_instruction_variant_is_classified_for_reference_sets() {
    let consts = pura_bytecode::ConstPool::default();
    for i in samples() {
        let got = written(&i, &consts);
        let name = format!("{i:?}");
        let name = name.split([' ', '{', '(']).next().unwrap();
        let expect_inline = [
            "IntArith",
            "FloatArith",
            "NegInt",
            "NegFloat",
            "Not",
            "IntCmp",
            "FloatCmp",
            "BoolEq",
            "StrEq",
            "CompositeEq",
            "ValueEq",
            "ValueCmp",
            "GetTag",
        ];
        let expect_none = [
            "Jump",
            "JumpIfFalse",
            "Return",
            "MatchDispatch",
            "CellSet",
            "UpvalClose",
            "SetUpval",
            "CleanupPushClosure",
            "CleanupPushDispose",
        ];
        match got {
            None => assert!(expect_none.contains(&name), "{name} writes a register"),
            Some((_, true)) => assert!(expect_inline.contains(&name), "{name} is not inline-only"),
            Some((_, false)) => assert!(
                !expect_inline.contains(&name) && !expect_none.contains(&name)
                    || name == "LoadConst",
                "{name}"
            ),
        }
    }
}

/// A set's size follows the function's code — never register-index magnitudes or the declared frame size. Functions
/// declaring 2^27 registers that write a heap value into register 2^27 - 1 cost one listed entry each; inline-only code
/// costs none. Duplicates are kept once; scalar parameters are not listed.
#[test]
fn reference_sets_are_bounded_by_code_not_register_indices() {
    use pura_bytecode::{Const, FunctionChunk};
    let mut m = BytecodeModule::new();
    let ki = m.consts.intern(Const::Int(1));
    let top = Reg((1 << 27) - 1);
    for k in 0..4 {
        let mut f = FunctionChunk::new("huge", 1);
        f.num_registers = 1 << 27;
        f.code = if k % 2 == 0 {
            vec![
                Instr::Move {
                    dst: top,
                    src: Reg(0),
                },
                Instr::Move {
                    dst: top,
                    src: Reg(0),
                },
                Instr::Return { src: None },
            ]
        } else {
            vec![
                Instr::LoadConst { dst: top, k: ki },
                Instr::Return { src: None },
            ]
        };
        m.functions.push(f);
    }
    let mut charged = 0;
    let sets = RefSets::build(&m, &Limits::default(), &mut charged).unwrap();
    assert_eq!(
        charged,
        4 * 4 + 5 * 8,
        "4 destinations counted before dedup (Int params unlisted) + 5 entries"
    );
    let s0 = sets.of(0);
    // The Int parameter is not listed; the destination is deduplicated.
    assert_eq!((s0.params, s0.listed), (0, &[top.0][..]), "deduplicated");
    assert!(!s0.contains(0) && s0.contains(top.0) && !s0.contains(1) && !s0.contains(top.0 - 1));
    assert_eq!(s0.members_in(1, 1 << 27).collect::<Vec<_>>(), vec![top.0]);
    assert_eq!(s0.members_in(top.0, top.0).count(), 0, "empty range");
    let s1 = sets.of(1);
    assert_eq!(
        (s1.params, s1.listed.len()),
        (0, 0),
        "inline-only code with an Int parameter lists nothing"
    );
}

/// A direct call of a non-generic function declaring a scalar return writes an inline value (not listed); a call
/// of a function returning a string does (listed).
#[test]
fn scalar_returning_calls_are_inline_writes() {
    use pura_bytecode::{FunctionChunk, PrimTy, TypeExpr};
    let r = Reg;
    let mut m = BytecodeModule::new();
    let call = |func, dst| Instr::Call {
        func: FuncIdx(func),
        base: r(3),
        argc: 0,
        dst: r(dst),
        targs: vec![],
    };
    let mut caller = FunctionChunk::new("caller", 0);
    caller.num_registers = 4;
    caller.code = vec![call(1, 1), call(2, 2), Instr::Return { src: None }];
    let mut int_fn = FunctionChunk::new("i", 0);
    int_fn.ret_ty = TypeExpr::Prim(PrimTy::Int);
    let mut str_fn = FunctionChunk::new("s", 0);
    str_fn.ret_ty = TypeExpr::Prim(PrimTy::Str);
    m.functions = vec![caller, int_fn, str_fn];
    let mut c = 0;
    let sets = RefSets::build(&m, &Limits::default(), &mut c).unwrap();
    assert_eq!(
        sets.of(0).listed,
        &[2],
        "Int-returning call's dst not listed; Str-returning call's dst listed"
    );
}

/// A scalar Move writer may share a destination with a reference-bearing writer at a CFG join.
/// Only the scalar instruction is proven; the reference writer keeps the joined register in the release set.
#[test]
fn scalar_move_evidence_does_not_hide_joined_reference_writer() {
    use pura_bytecode::{verify, Const, FunctionChunk, NativeRegistry, PrimTy, TypeExpr};
    let mut module = BytecodeModule::new();
    let int = module.consts.intern(Const::Int(1));
    let string = module.consts.intern(Const::Str("held".into()));
    let mut main = FunctionChunk::new("main", 1);
    main.params_ty = vec![TypeExpr::Prim(PrimTy::Bool)];
    main.num_registers = 4;
    main.code = vec![
        Instr::LoadConst {
            dst: Reg(1),
            k: int,
        },
        Instr::LoadConst {
            dst: Reg(2),
            k: string,
        },
        Instr::JumpIfFalse {
            cond: Reg(0),
            target: CodeOffset(5),
        },
        Instr::Move {
            dst: Reg(3),
            src: Reg(1),
        },
        Instr::Jump {
            target: CodeOffset(6),
        },
        Instr::Move {
            dst: Reg(3),
            src: Reg(2),
        },
        Instr::Return { src: None },
    ];
    module.functions.push(main);
    let natives = NativeRegistry::new();
    let verified = verify(&module, &natives).expect("valid join");
    assert!(verified.scalar_move_proven(0, 3));
    assert!(!verified.scalar_move_proven(0, 5));
    let mut charged = 0;
    let sets =
        RefSets::build_verified(&module, &verified, &Limits::default(), &mut charged).unwrap();
    assert!(
        sets.of(0).contains(3),
        "the other branch still owns a reference here"
    );
}

#[test]
fn generic_move_remains_in_the_reference_release_set() {
    use pura_bytecode::{verify, CapabilityBits, FunctionChunk, NativeRegistry, TypeExpr};
    let mut module = BytecodeModule::new();
    let mut generic = FunctionChunk::new("identity", 1);
    generic.generic_params = vec![CapabilityBits::empty()];
    generic.params_ty = vec![TypeExpr::Param(0)];
    generic.ret_ty = TypeExpr::Param(0);
    generic.num_registers = 2;
    generic.code = vec![
        Instr::Move {
            dst: Reg(1),
            src: Reg(0),
        },
        Instr::Return { src: Some(Reg(1)) },
    ];
    module.functions.push(generic);
    let natives = NativeRegistry::new();
    let verified = verify(&module, &natives).expect("valid generic identity");
    assert!(!verified.scalar_move_proven(0, 0));
    let mut charged = 0;
    let sets =
        RefSets::build_verified(&module, &verified, &Limits::default(), &mut charged).unwrap();
    assert!(
        sets.of(0).contains(1),
        "generic Move ownership remains conservative"
    );
}

/// The proof is on the Move's *source* at the join: a source that is `Int` on one path and `String` on the other joins
/// to `Unknown`, so the Move is not proven and its destination stays in the set; the same Move after a join of two
/// `Int` paths is proven and its destination (written by nothing else) leaves the set.
#[test]
fn scalar_move_proof_requires_a_scalar_source_after_the_join() {
    use pura_bytecode::{verify, Const, FunctionChunk, NativeRegistry, PrimTy, TypeExpr};
    let build = |second: Const| {
        let mut module = BytecodeModule::new();
        let int = module.consts.intern(Const::Int(1));
        let other = module.consts.intern(second);
        let mut main = FunctionChunk::new("main", 1);
        main.params_ty = vec![TypeExpr::Prim(PrimTy::Bool)];
        main.num_registers = 3;
        main.code = vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            Instr::LoadConst {
                dst: Reg(1),
                k: int,
            },
            Instr::Jump {
                target: CodeOffset(4),
            },
            Instr::LoadConst {
                dst: Reg(1),
                k: other,
            },
            Instr::Move {
                dst: Reg(2),
                src: Reg(1),
            },
            Instr::Return { src: None },
        ];
        module.functions.push(main);
        module
    };
    let natives = NativeRegistry::new();
    let mixed = build(Const::Str("ref".into()));
    let v = verify(&mixed, &natives).expect("an Int|String join verifies (read as Unknown)");
    assert!(
        !v.scalar_move_proven(0, 4),
        "Int|String at the source is not a scalar proof"
    );
    let mut c = 0;
    let sets = RefSets::build_verified(&mixed, &v, &Limits::default(), &mut c).unwrap();
    assert!(
        sets.of(0).contains(2),
        "the Move of a joined maybe-reference stays a release-set member"
    );
    let ints = build(Const::Int(2));
    let v = verify(&ints, &natives).expect("an Int|Int join verifies");
    assert!(v.scalar_move_proven(0, 4));
    assert!(
        !v.scalar_move_proven(0, 1),
        "a LoadConst is never Move evidence"
    );
    // The two kinds of evidence are kept apart: a proven scalar Move is never boundary evidence, and the boundary
    // query at the return stays exact.
    assert!(
        !v.boundary_proven(0, 4),
        "scalar-Move evidence is not boundary evidence"
    );
    assert!(!v.boundary_proven(0, 1));
    let mut c = 0;
    let sets = RefSets::build_verified(&ints, &v, &Limits::default(), &mut c).unwrap();
    assert!(
        !sets.of(0).contains(2),
        "a proven scalar Move is the destination's only writer"
    );
}

/// Admission (`max_decoded_bytes`): the verified build charges 4 bytes less per proven scalar Move destination than
/// the unverified build (what it actually reserves), so a module whose budget lies between the two charges is now
/// admitted. The exact charge with evidence is still enforced: one byte less is refused, charging nothing.
#[test]
fn verified_reference_sets_charge_exactly_what_they_reserve() {
    use pura_bytecode::{verify, Const, FunctionChunk, NativeRegistry};
    let mut module = BytecodeModule::new();
    let int = module.consts.intern(Const::Int(1));
    let mut main = FunctionChunk::new("main", 0);
    main.num_registers = 3;
    main.code = vec![
        Instr::LoadConst {
            dst: Reg(0),
            k: int,
        },
        Instr::Move {
            dst: Reg(1),
            src: Reg(0),
        },
        Instr::Move {
            dst: Reg(2),
            src: Reg(1),
        },
        Instr::Return { src: None },
    ];
    module.functions.push(main);
    let natives = NativeRegistry::new();
    let v = verify(&module, &natives).unwrap();
    let mut unverified = 0;
    RefSets::build(&module, &Limits::default(), &mut unverified).unwrap();
    let mut verified = 0;
    let sets = RefSets::build_verified(&module, &v, &Limits::default(), &mut verified).unwrap();
    assert_eq!(
        unverified,
        2 * 4 + 2 * 8,
        "two Move destinations listed without evidence + 2 entries"
    );
    assert_eq!(
        verified,
        2 * 8,
        "both Moves proven scalar: nothing listed + 2 entries"
    );
    assert_eq!(sets.of(0).members_in(0, 3).count(), 0);
    let at = |max: u64| {
        let mut c = 0;
        let r = RefSets::build_verified(
            &module,
            &v,
            &Limits {
                max_decoded_bytes: max,
                ..Limits::default()
            },
            &mut c,
        );
        (r.map(|_| ()), c)
    };
    assert_eq!(at(verified), (Ok(()), verified));
    assert_eq!(
        at(verified - 1),
        (Err(VmError::DecodedBytesExceeded { max: verified - 1 }), 0)
    );
    let mut c = 0;
    assert!(RefSets::build(&module, &Limits { max_decoded_bytes: verified, ..Limits::default() }, &mut c).is_err(),
        "the same budget refuses the unverified (conservative) set: admission differs only by the bytes not reserved");
}

/// The residue flag at its boundaries — window ending exactly at the caller's end vs one past it,
/// a set member at the first / last residue register vs just outside, argument registers excluded, unknown set.
#[test]
fn residue_flag_boundaries() {
    let set = |params: u32, listed: &'static [u32]| Some(RefSet { params, listed });
    // Caller has 10 registers; call at base 4 with 2 arguments into a 6-register callee: window [4, 10), residues [6, 10).
    assert!(
        !residues_flag(10, 4, 2, 6, set(0, &[])),
        "empty set, window inside"
    );
    assert!(
        !residues_flag(10, 4, 2, 7, set(0, &[])),
        "past the caller's end: decided at run time"
    );
    assert!(
        residues_flag(10, 4, 2, 6, set(0, &[6])),
        "member at the first residue register"
    );
    assert!(
        residues_flag(10, 4, 2, 6, set(0, &[9])),
        "member at the last residue register"
    );
    assert!(
        !residues_flag(10, 4, 2, 6, set(0, &[5])),
        "argument register is not a residue"
    );
    assert!(
        !residues_flag(10, 4, 2, 6, set(0, &[3, 10])),
        "members outside the range"
    );
    assert!(
        residues_flag(10, 4, 2, 6, set(7, &[])),
        "parameter prefix covering the range"
    );
    assert!(residues_flag(10, 4, 2, 6, None), "unknown set");
    assert!(
        !residues_flag(10, 4, 6, 6, set(0, &[])),
        "no residue range at all"
    );
    assert!(
        !residues_flag(10, 4, 2, 9, set(0, &[10, 12])),
        "members past the caller's window are clipped (decided at run time)"
    );
    assert!(
        residues_flag(10, 4, 2, 9, set(0, &[9])),
        "member inside the clipped range"
    );
}

#[test]
fn two_register_sequences_fuse_into_their_superinstructions() {
    // `IntCmp` `<`/`<=` followed by `JumpIfFalse` on its result fuses into `IntCmpJf` (the `<=` choice preserved), and two
    // consecutive `Move`s fuse into `Move2`; the original instructions stay in the stream after the fused entry.
    let consts = pura_bytecode::ConstPool::default();
    for (op, le) in [
        (pura_bytecode::CmpOp::Lt, false),
        (pura_bytecode::CmpOp::Le, true),
    ] {
        let code = [
            Instr::IntCmp {
                op,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::JumpIfFalse {
                cond: Reg(2),
                target: CodeOffset(0),
            },
            Instr::Return { src: Some(Reg(0)) },
        ];
        let mut out = lower_slice(&code);
        fuse(&code, &consts, &mut out);
        assert_eq!(
            out[0],
            CInstr::IntCmpJf {
                le,
                dst: 2,
                a: 0,
                b: 1,
                target: 0
            },
            "{op:?}"
        );
        assert_eq!(out[1], lower(&code[1]), "the jump stays in the stream");
    }
    let code = [
        Instr::Move {
            dst: Reg(2),
            src: Reg(0),
        },
        Instr::Move {
            dst: Reg(3),
            src: Reg(1),
        },
        Instr::Return { src: Some(Reg(2)) },
    ];
    let mut out = lower_slice(&code);
    fuse(&code, &consts, &mut out);
    assert_eq!(
        out[0],
        CInstr::Move2 {
            d1: 2,
            s1: 0,
            d2: 3,
            s2: 1
        }
    );
    assert_eq!(
        out[1],
        lower(&code[1]),
        "the second Move stays in the stream"
    );
}

#[test]
fn a_small_int_constant_load_is_specialized_one_for_one() {
    // A LoadConst of an Int constant that fits 32 bits, not part of another fusion, becomes LoadIntK at the same pc;
    // a large Int constant, a non-Int constant, and a LoadConst consumed by IntOpK are left as they are.
    let mut consts = pura_bytecode::ConstPool::new();
    let small = consts.intern(pura_bytecode::Const::Int(-7));
    let large = consts.intern(pura_bytecode::Const::Int(i64::from(i32::MAX) + 1));
    let text = consts.intern(pura_bytecode::Const::Str("s".into()));
    let code = [
        Instr::LoadConst {
            dst: Reg(1),
            k: small,
        },
        Instr::LoadConst {
            dst: Reg(2),
            k: large,
        },
        Instr::LoadConst {
            dst: Reg(3),
            k: text,
        },
        Instr::Return { src: Some(Reg(1)) },
    ];
    let mut out = lower_slice(&code);
    fuse(&code, &consts, &mut out);
    assert_eq!(out[0], CInstr::LoadIntK { dst: 1, k: -7 });
    assert_eq!(out[1], lower(&code[1]));
    assert_eq!(out[2], lower(&code[2]));
    // Consumed by IntOpK (LoadConst then IntArith Add with the constant's register): the pair fuses, the LoadConst
    // entry at pc 0 is the IntOpK, not LoadIntK.
    let code = [
        Instr::LoadConst {
            dst: Reg(1),
            k: small,
        },
        Instr::IntArith {
            op: pura_bytecode::NumBinOp::Add,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        Instr::Return { src: Some(Reg(2)) },
    ];
    let mut out = lower_slice(&code);
    fuse(&code, &consts, &mut out);
    assert!(matches!(out[0], CInstr::IntOpK { .. }), "{:?}", out[0]);
}

#[test]
fn region_marking_covers_exactly_the_runs_of_at_least_the_minimum() {
    // Runs of T - 1 stay unmarked; a run of T + 2 is marked on its first three entries (from each, T or more same-kind
    // entries remain) and not on its last T - 1; a different kind resets the count; a Move2 is marked as its first part
    // only; an empty stream and other instructions are untouched. One pass over the entries.
    let t = REGION_MIN_RUN_K;
    let tm = REGION_MIN_RUN_MOVE;
    let k = |d: u16| CInstr::LoadIntK {
        dst: d,
        k: i32::from(d),
    };
    let mv = |d: u32, s: u32| CInstr::Move {
        dst: Reg(d),
        src: Reg(s),
    };
    let mut empty: [CInstr; 0] = [];
    mark_regions(&mut empty);
    let short: Vec<CInstr> = (0..t - 1).map(|j| k(j as u16)).collect();
    let mut c = short.clone();
    mark_regions(&mut c);
    assert_eq!(c, short);
    let mut c: Vec<CInstr> = (0..t + 2).map(|j| k(j as u16)).collect();
    c.push(CInstr::General);
    c.extend((0..tm).map(|j| mv(j as u32, 9)));
    mark_regions(&mut c);
    for (j, e) in c[..t + 2].iter().enumerate() {
        let marked = matches!(*e, CInstr::LoadIntKR { .. });
        assert_eq!(marked, j < 3, "pc {j}");
        assert_eq!(
            load_int_like(e),
            Some((j as u16, j as i32)),
            "pc {j} keeps its instruction"
        );
    }
    assert_eq!(c[t + 2], CInstr::General);
    assert_eq!(
        c[t + 3],
        CInstr::MoveR {
            dst: Reg(0),
            src: Reg(9),
            proven: 0
        }
    );
    assert!(c[t + 4..].iter().all(|e| matches!(e, CInstr::Move { .. })));
    // Mixed kinds do not form a run: K, Move alternating.
    let mut c: Vec<CInstr> = (0..2 * t)
        .map(|j| if j % 2 == 0 { k(1) } else { mv(1, 2) })
        .collect();
    let orig = c.clone();
    mark_regions(&mut c);
    assert_eq!(c, orig);
    // A Move2 heading a long run becomes its first part.
    let mut c = vec![CInstr::Move2 {
        d1: 3,
        s1: 4,
        d2: 5,
        s2: 6,
    }];
    c.extend((0..tm).map(|j| mv(j as u32 + 5, 6)));
    mark_regions(&mut c);
    assert_eq!(
        c[0],
        CInstr::MoveR {
            dst: Reg(3),
            src: Reg(4),
            proven: 0
        }
    );
}

#[test]
fn load_int_specialization_is_exact_at_the_i32_boundaries() {
    // i32::MIN and i32::MAX are specialized (exact as i64); one beyond either is not.
    let mut consts = pura_bytecode::ConstPool::new();
    let ks = [
        i64::from(i32::MIN),
        i64::from(i32::MAX),
        i64::from(i32::MIN) - 1,
        i64::from(i32::MAX) + 1,
        0,
    ];
    let idx: Vec<_> = ks
        .iter()
        .map(|&k| consts.intern(pura_bytecode::Const::Int(k)))
        .collect();
    let mut code: Vec<Instr> = idx
        .iter()
        .enumerate()
        .map(|(j, &k)| Instr::LoadConst {
            dst: Reg(j as u32),
            k,
        })
        .collect();
    code.push(Instr::Return { src: Some(Reg(0)) });
    let mut out = lower_slice(&code);
    fuse(&code, &consts, &mut out);
    let as_k = |e: &CInstr| match *e {
        CInstr::LoadIntK { k, .. } | CInstr::LoadIntKR { k, .. } => Some(i64::from(k)),
        _ => None,
    };
    assert_eq!(as_k(&out[0]), Some(i64::from(i32::MIN)));
    assert_eq!(as_k(&out[1]), Some(i64::from(i32::MAX)));
    assert_eq!(as_k(&out[2]), None);
    assert_eq!(as_k(&out[3]), None);
    assert_eq!(as_k(&out[4]), Some(0));
}

/// A stream for the marking pass: `x` an extension operation, `s` a simple instruction, `c` a call, `g` an
/// instruction of the general dispatch, `r` a return, and a digit `d` a jump to entry `d` (`J` after a digit: the
/// fused compare-and-jump form).
fn stream(spec: &str) -> Vec<CInstr> {
    let r = Reg(0);
    let mut out = Vec::new();
    for ch in spec.chars() {
        let entry = match ch {
            'x' => CInstr::Ext {
                label: ExtLabel::new(5).expect("a family id"),
                op: 0,
                x: 0,
                a: r,
                b: r,
                c: r,
            },
            's' => CInstr::Move { dst: r, src: r },
            'c' => CInstr::Call {
                func: pura_bytecode::FuncIdx(0),
                base: r,
                argc: 0,
                dst: r,
            },
            'f' => CInstr::CallFast {
                func: pura_bytecode::FuncIdx(0),
                nregs: 1,
                base: 0,
                argc: 0,
                dst: 0,
                residues: false,
            },
            'i' => CInstr::CallIndirect {
                base: r,
                argc: 0,
                callee: r,
                proven: false,
            },
            'g' => CInstr::General,
            'r' => CInstr::Return { src: None },
            'q' => CInstr::ReturnFast {
                src: None,
                refs: false,
            },
            'J' => {
                let Some(CInstr::Jump { target }) = out.pop() else {
                    panic!("`J` follows a digit");
                };
                CInstr::IntCmpJf {
                    le: false,
                    dst: 0,
                    a: 0,
                    b: 0,
                    target: target.0,
                }
            }
            d => CInstr::Jump {
                target: CodeOffset(d.to_digit(10).expect("a digit")),
            },
        };
        out.push(entry);
    }
    out
}

/// The entries the pass marked, as a string over the stream: `X` marked, `x` an unmarked extension operation, `.`
/// anything else (which must be unchanged).
fn marked(spec: &str) -> String {
    let before = stream(spec);
    let mut after = before.clone();
    assert!(mark_contained_loops(&mut after, u64::MAX), "the pass ran");
    assert_eq!(before.len(), after.len());
    before
        .iter()
        .zip(&after)
        .map(|(b, a)| match (*b, *a) {
            (
                CInstr::Ext {
                    label: before,
                    op,
                    x,
                    a,
                    b,
                    c,
                },
                CInstr::Ext {
                    label,
                    op: o2,
                    x: x2,
                    a: a2,
                    b: b2,
                    c: c2,
                },
            ) => {
                assert!(!before.in_contained_loop());
                assert_eq!(
                    (label.family(), o2, x2, a2, b2, c2),
                    (before.family(), op, x, a, b, c),
                    "marking changes only the mark"
                );
                if label.in_contained_loop() {
                    'X'
                } else {
                    'x'
                }
            }
            _ => {
                assert_eq!(b, a, "only extension operations change");
                '.'
            }
        })
        .collect()
}

/// The marking rule at its boundaries: exactly the extension operations inside a backward jump's range that holds no
/// call, return or general-dispatch instruction are marked; the entry just before the range and the jump's own
/// position are the edges.
#[test]
fn only_the_extension_operations_of_contained_loops_are_marked() {
    // No loop, a forward jump, an empty stream: nothing.
    assert_eq!(marked(""), "");
    assert_eq!(marked("xsx"), "x.x");
    assert_eq!(marked("x3sxs"), "x..x.");
    // A contained loop [1, 4]: its operations are marked, the ones before and after it are not.
    assert_eq!(marked("xsxx1x"), "x.XX.x");
    // The range's first entry is inside it; a leaving entry one position before the range does not matter.
    assert_eq!(marked("cxs1"), ".X..");
    assert_eq!(marked("xcs0"), "x...");
    // Each form that leaves the simple loop, anywhere in the range, keeps the loop unmarked.
    for leave in ['c', 'f', 'i', 'g', 'r', 'q'] {
        assert_eq!(
            marked(&format!("x{leave}x0")),
            "x.x.",
            "first/middle: {leave}"
        );
        assert_eq!(
            marked(&format!("{leave}xx0")),
            ".xx.",
            "at the target: {leave}"
        );
        assert_eq!(
            marked(&format!("xx{leave}0")),
            "xx..",
            "just before the jump: {leave}"
        );
    }
    // The fused compare-and-jump closes a loop like a jump.
    assert_eq!(marked("sxs1J"), ".X..");
    // A jump to itself is a range of one entry (the jump): nothing to mark, nothing else touched.
    assert_eq!(marked("x1x"), "x.x");
    // Nested: a contained inner loop [2, 4] inside an outer loop [0, 7] that calls.
    assert_eq!(marked("xsxs2cx0"), "x.X...x.");
    // Nested, both contained: the union.
    assert_eq!(marked("xsxs2sx0x"), "X.X...X.x");
    // Overlapping contained ranges [0, 3] and [2, 5]: the union; and two ranges from one target: the widest.
    assert_eq!(marked("xsx0x2x"), "X.X.X.x");
    assert_eq!(marked("xs0x0x"), "X..X.x");
    // A contained loop after a calling loop, and the reverse.
    assert_eq!(marked("xc0xs3"), "x..X..");
    assert_eq!(marked("xs0xc3"), "X..x..");
}

/// The seam's extremes mark nothing and everything, whatever the loops are.
#[test]
fn the_marking_seam_marks_nothing_or_everything() {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            MARKING.with(|c| c.set(Marking::Loops));
        }
    }
    let _reset = Reset;
    MARKING.with(|c| c.set(Marking::Never));
    assert_eq!(marked("xsxx1xcx"), "x.xx.x.x");
    MARKING.with(|c| c.set(Marking::Always));
    assert_eq!(marked("xsxx1xcx"), "X.XX.X.X");
}

/// The label keeps the family beside the mark at both ends of the id range and refuses an id that would collide with
/// the mark.
#[test]
fn an_extension_label_keeps_its_family_beside_the_mark() {
    for family in [0u8, 1, 126, 127] {
        let mut l = ExtLabel::new(family).expect("fits");
        assert_eq!((l.family(), l.in_contained_loop()), (family, false));
        l.mark();
        assert_eq!((l.family(), l.in_contained_loop()), (family, true));
        l.mark();
        assert_eq!((l.family(), l.in_contained_loop()), (family, true));
    }
    for family in [128u8, 129, 255] {
        assert_eq!(ExtLabel::new(family), None);
    }
}

/// The marking pass's temporary stays inside the decoded-byte room it is given, at the exact boundary: with 4 bytes
/// per entry of room the loop is marked; with one byte less, and with none, the pass reports that it did not run and
/// the stream is untouched (every operation then runs alone). A stream without an extension operation needs no
/// temporary, so it "runs" with no room at all.
#[test]
fn the_marking_temporary_fits_the_decoded_byte_room_or_nothing_is_marked() {
    let spec = "xsxx1x";
    let need = 4 * spec.len() as u64;
    let run = |room: u64| {
        let before = stream(spec);
        let mut after = before.clone();
        let ran = mark_contained_loops(&mut after, room);
        (ran, after != before)
    };
    assert_eq!(run(need), (true, true), "exactly enough room");
    assert_eq!(run(need + 1), (true, true));
    assert_eq!(run(u64::MAX), (true, true));
    assert_eq!(
        run(need - 1),
        (false, false),
        "one byte short: nothing is marked"
    );
    assert_eq!(run(1), (false, false));
    assert_eq!(run(0), (false, false));
    let mut plain = stream("ss0");
    assert!(
        mark_contained_loops(&mut plain, 0),
        "no extension operation: no temporary"
    );
    assert_eq!(plain, stream("ss0"));
}

/// The `NewRecK` form at its boundaries — field count 0, 4 (represented) and 5 (general); registers 0xFFFF
/// (represented) and 0x10000 (general, destination and field); an open type (general).
#[test]
fn new_record_lowering_boundaries() {
    let rec = |dst: u32, ty: TypeRef, regs: Vec<u32>| Instr::NewRecord {
        dst: Reg(dst),
        ty,
        field_regs: regs.into_iter().map(Reg).collect(),
    };
    let inst = TypeRef::Instance(u32::MAX);
    for i in [
        rec(0, inst, vec![]),
        rec(0xFFFF, inst, vec![0xFFFF, 0, 1, 0xFFFE]),
        rec(3, TypeRef::Instance(0), vec![7]),
    ] {
        let c = lower(&i);
        assert!(matches!(c, CInstr::NewRecK { .. }), "{i:?}");
        assert_eq!(raise(&c), Some(i.clone()), "round trip of {i:?}");
    }
    for i in [
        rec(0, inst, vec![1, 2, 3, 4, 5]),
        rec(0x1_0000, inst, vec![1]),
        rec(0, inst, vec![1, 0x1_0000]),
        rec(0, TypeRef::Open(0), vec![1]),
    ] {
        assert!(matches!(lower(&i), CInstr::General), "{i:?} stays general");
    }
    assert_eq!(std::mem::size_of::<CInstr>(), 16);
}

/// `IntCmp` `>=` / `>` followed by `JumpIfFalse` on its result fuse into `IntCmpGeJf` (two registers) or, after a small
/// `LoadConst` into the right operand, `IntCmpGeKJf`; without the jump they stay unfused (no `IntOpK` form exists).
#[test]
fn greater_comparisons_fuse_with_their_jump() {
    let consts = pura_bytecode::ConstPool::default();
    for (op, ge) in [
        (pura_bytecode::CmpOp::Ge, true),
        (pura_bytecode::CmpOp::Gt, false),
    ] {
        let code = [
            Instr::IntCmp {
                op,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::JumpIfFalse {
                cond: Reg(2),
                target: CodeOffset(0),
            },
            Instr::Return { src: Some(Reg(0)) },
        ];
        let mut out = lower_slice(&code);
        fuse(&code, &consts, &mut out);
        assert_eq!(
            out[0],
            CInstr::IntCmpGeJf {
                ge,
                dst: 2,
                a: 0,
                b: 1,
                target: 0
            }
        );
        let alone = [
            Instr::IntCmp {
                op,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::Return { src: Some(Reg(0)) },
        ];
        let mut out = lower_slice(&alone);
        fuse(&alone, &consts, &mut out);
        assert_eq!(out[0], lower(&alone[0]), "no fusion without the jump");
    }
}

/// `FloatCmp` (`<`, `<=`, `>`, `>=`) followed by `JumpIfFalse` on its result fuses into `FloatCmpJf`; `==`/`!=` and a
/// comparison not followed by its jump stay unfused.
#[test]
fn float_comparisons_fuse_with_their_jump() {
    let consts = pura_bytecode::ConstPool::default();
    for op in [CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge] {
        let code = [
            Instr::FloatCmp {
                op,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::JumpIfFalse {
                cond: Reg(2),
                target: CodeOffset(0),
            },
            Instr::Return { src: Some(Reg(0)) },
        ];
        let mut out = lower_slice(&code);
        fuse(&code, &consts, &mut out);
        assert_eq!(
            out[0],
            CInstr::FloatCmpJf {
                op,
                dst: 2,
                a: 0,
                b: 1,
                target: 0
            }
        );
        assert_eq!(out[1], lower(&code[1]), "the jump stays in the stream");
    }
    for op in [CmpOp::Eq, CmpOp::Ne] {
        let code = [
            Instr::FloatCmp {
                op,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::JumpIfFalse {
                cond: Reg(2),
                target: CodeOffset(0),
            },
            Instr::Return { src: Some(Reg(0)) },
        ];
        let mut out = lower_slice(&code);
        fuse(&code, &consts, &mut out);
        assert_eq!(out[0], lower(&code[0]), "{op:?} is not fused");
    }
}

/// A `LoadConst` of the `Unit` constant becomes `LoadUnit` (1:1); followed by a `Move` of exactly that
/// register it becomes `LoadUnitMove` at the `LoadConst`'s pc, and the `Move` itself stays in the stream unchanged at
/// `pc + 1` (a jump landing there runs the original `Move`). A `Move` of another register, an `Int` constant and a
/// `Move` already fused into something else are not touched.
#[test]
fn a_unit_constant_load_is_specialized_and_the_following_move_kept() {
    let mut consts = pura_bytecode::ConstPool::new();
    let unit = consts.intern(pura_bytecode::Const::Unit);
    let seven = consts.intern(pura_bytecode::Const::Int(7));
    let code = [
        Instr::LoadConst {
            dst: Reg(1),
            k: unit,
        },
        Instr::Move {
            dst: Reg(2),
            src: Reg(1),
        },
        Instr::LoadConst {
            dst: Reg(3),
            k: unit,
        },
        Instr::Move {
            dst: Reg(4),
            src: Reg(5),
        },
        Instr::LoadConst {
            dst: Reg(6),
            k: unit,
        },
        Instr::LoadConst {
            dst: Reg(7),
            k: seven,
        },
        Instr::Return { src: Some(Reg(7)) },
    ];
    let mut out = lower_slice(&code);
    fuse(&code, &consts, &mut out);
    assert_eq!(out[0], CInstr::LoadUnitMove { s: 1, d: 2 });
    assert_eq!(
        out[1],
        lower(&code[1]),
        "the Move stays at pc + 1 for other paths"
    );
    assert_eq!(
        out[2],
        CInstr::LoadUnit { dst: Reg(3) },
        "a Move of another register is not fused"
    );
    assert_eq!(out[3], lower(&code[3]));
    assert_eq!(out[4], CInstr::LoadUnit { dst: Reg(6) });
    assert_eq!(out[5], CInstr::LoadIntK { dst: 7, k: 7 });
    // `s == d`: `LoadConst r1 <- Unit; Move r1 <- r1` fuses (both halves write `Unit` to r1), the Move kept.
    let code = [
        Instr::LoadConst {
            dst: Reg(1),
            k: unit,
        },
        Instr::Move {
            dst: Reg(1),
            src: Reg(1),
        },
        Instr::Return { src: None },
    ];
    let mut out = lower_slice(&code);
    fuse(&code, &consts, &mut out);
    assert_eq!(out[0], CInstr::LoadUnitMove { s: 1, d: 1 });
    assert_eq!(out[1], lower(&code[1]));
}

/// The receiver copy before a fused call is elidable only when no jump lands strictly after the copy up to
/// the call; a jump into the middle (here a back edge to the key computation) refuses it, and so do a read of the base
/// in between, a write of the map register in between and a heap constant loaded in between.
#[test]
fn receiver_copy_elision_respects_jump_targets_and_operands() {
    let mut consts = pura_bytecode::ConstPool::new();
    let one = consts.intern(pura_bytecode::Const::Int(1));
    let text = consts.intern(pura_bytecode::Const::Str("s".into()));
    let call = Instr::CallNativeT {
        native: NativeIdx(0),
        base: Reg(9),
        argc: 2,
        dst: Reg(9),
        ret: TypeRef::Instance(0),
    };
    let body = |mid: Instr| {
        vec![
            Instr::Move {
                dst: Reg(9),
                src: Reg(0),
            },
            mid,
            call.clone(),
            Instr::Return { src: None },
        ]
    };
    let key = Instr::IntArith {
        op: pura_bytecode::NumBinOp::Rem,
        dst: Reg(10),
        a: Reg(1),
        b: Reg(2),
    };
    // Plain shape: elidable, the map is r0.
    let code = body(key.clone());
    assert_eq!(
        elidable_receiver_copy(&code, &consts, &jump_targets(&code), 2, Reg(9)),
        Some((0, 0))
    );
    // A jump landing on the key instruction (pc 1): refused.
    let mut code = body(key.clone());
    code.push(Instr::Jump {
        target: pura_bytecode::CodeOffset(1),
    });
    assert_eq!(
        elidable_receiver_copy(&code, &consts, &jump_targets(&code), 2, Reg(9)),
        None
    );
    // A jump landing on the call itself (pc 2): refused.
    let mut code = body(key.clone());
    code.push(Instr::Jump {
        target: pura_bytecode::CodeOffset(2),
    });
    assert_eq!(
        elidable_receiver_copy(&code, &consts, &jump_targets(&code), 2, Reg(9)),
        None
    );
    // A jump landing on the copy (pc 0): allowed (every path still passes the copy's pc).
    let mut code = body(key.clone());
    code.push(Instr::Jump {
        target: pura_bytecode::CodeOffset(0),
    });
    assert_eq!(
        elidable_receiver_copy(&code, &consts, &jump_targets(&code), 2, Reg(9)),
        Some((0, 0))
    );
    // The base read in between: refused.
    let code = body(Instr::IntArith {
        op: pura_bytecode::NumBinOp::Add,
        dst: Reg(10),
        a: Reg(9),
        b: Reg(2),
    });
    assert_eq!(
        elidable_receiver_copy(&code, &consts, &jump_targets(&code), 2, Reg(9)),
        None
    );
    // A heap constant loaded in between: refused; an Int constant: allowed.
    let code = body(Instr::LoadConst {
        dst: Reg(10),
        k: text,
    });
    assert_eq!(
        elidable_receiver_copy(&code, &consts, &jump_targets(&code), 2, Reg(9)),
        None
    );
    let code = body(Instr::LoadConst {
        dst: Reg(10),
        k: one,
    });
    assert_eq!(
        elidable_receiver_copy(&code, &consts, &jump_targets(&code), 2, Reg(9)),
        Some((0, 0))
    );
}
