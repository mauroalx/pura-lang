//! Cross-crate corroboration: the bytecode verifier's capability decisions agree with the semantic
//! analyzer's established capability model.
//!
//! The expected outcome of every case is computed from `pura_sema::identity::primitive_capabilities` and
//! the analyzer's composite rule (a composite provides `Equatable`/`Hashable`/`Printable` iff every
//! component does, and is never `Comparable`). The verifier is exercised only through its public `verify`
//! entry point, on hand-built v4 modules, so the two implementations are compared by behavior.

use pura_bytecode::{
    verify, BytecodeModule, CapabilityBits, ClosedArg, CmpOp, FunctionChunk, InstanceEntry, Instr,
    NativeArity, NativeRegistry, NativeSig, PrimTy, Reg, TypeDef, TypeExpr, ValTy,
};
use pura_sema::identity::{primitive_capabilities, Capability};
use pura_sema::Ty;

const PRIMS: [(PrimTy, Ty); 5] = [
    (PrimTy::Int, Ty::Int),
    (PrimTy::Float, Ty::Float),
    (PrimTy::Bool, Ty::Bool),
    (PrimTy::Str, Ty::Str),
    (PrimTy::Unit, Ty::Unit),
];

const CAPS: [(CapabilityBits, Capability); 4] = [
    (CapabilityBits::EQUATABLE, Capability::Equatable),
    (CapabilityBits::HASHABLE, Capability::Hashable),
    (CapabilityBits::COMPARABLE, Capability::Comparable),
    (CapabilityBits::PRINTABLE, Capability::Printable),
];

fn natives() -> NativeRegistry {
    NativeRegistry::from_sigs(vec![NativeSig {
        arity: NativeArity::AtLeast(0),
        ret: pura_bytecode::NativeRet::Val(ValTy::Unit),
        arg_caps: CapabilityBits::PRINTABLE,
    }])
}

/// A module with `Need<T: bound>{v: T}` (def 0) and `Box<T>{v: T}` (def 1), whose serialized instance
/// table holds `Need<p>` (or `Need<Box<p>>` when `boxed`). The instance's bound entailment is decided by the
/// derived capabilities of its argument.
fn need_instance(bound: CapabilityBits, p: PrimTy, boxed: bool) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    let def = |name: &str, params: Vec<CapabilityBits>| TypeDef::Record {
        name: name.into(),
        params,
        fields: vec![("v".into(), TypeExpr::Param(0))],
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    };
    m.type_defs = vec![
        def("Need", vec![bound]),
        def("Box", vec![CapabilityBits::empty()]),
    ];
    m.closed = (if boxed {
        vec![
            InstanceEntry {
                base: 1,
                args: vec![ClosedArg::Prim(p)],
            },
            InstanceEntry {
                base: 0,
                args: vec![ClosedArg::Ref(0)],
            },
        ]
    } else {
        vec![InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(p)],
        }]
    })
    .into_iter()
    .map(pura_bytecode::ClosedEntry::from)
    .collect::<Vec<_>>();
    m
}

#[test]
fn bound_entailment_matches_sema_for_every_primitive_and_capability() {
    let reg = natives();
    for (p, ty) in PRIMS {
        let sema = primitive_capabilities(ty);
        for (bit, cap) in CAPS {
            // Direct: Need<p> is well-formed iff p provides the capability.
            let direct = verify(&need_instance(bit, p, false), &reg).is_ok();
            assert_eq!(direct, sema.contains(cap), "{p:?} / {cap:?} (direct)");
            // Through a composite: Box<p> provides Eq/Hash/Print iff p does, and never Comparable.
            let expected_boxed = cap != Capability::Comparable && sema.contains(cap);
            let boxed = verify(&need_instance(bit, p, true), &reg).is_ok();
            assert_eq!(
                boxed, expected_boxed,
                "{p:?} / {cap:?} (inside a composite)"
            );
        }
    }
}

#[test]
fn value_op_capabilities_match_sema_for_every_primitive() {
    // f(a: p, b: p) -> Bool { return a == b } / { return a < b }.
    let reg = natives();
    for (p, ty) in PRIMS {
        let sema = primitive_capabilities(ty);
        for (op, cap) in [
            (
                Instr::ValueEq {
                    ne: false,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Capability::Equatable,
            ),
            (
                Instr::ValueCmp {
                    op: CmpOp::Lt,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Capability::Comparable,
            ),
        ] {
            let mut m = BytecodeModule::new();
            let mut f = FunctionChunk::new("f", 2);
            f.params_ty = vec![TypeExpr::Prim(p), TypeExpr::Prim(p)];
            f.ret_ty = TypeExpr::Prim(PrimTy::Bool);
            f.num_registers = 3;
            f.code = vec![op, Instr::Return { src: Some(Reg(2)) }];
            m.functions.push(f);
            assert_eq!(
                verify(&m, &reg).is_ok(),
                sema.contains(cap),
                "{p:?} / {cap:?}"
            );
        }
    }
}
