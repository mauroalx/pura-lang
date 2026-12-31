//! Conformance tests for generic (bytecode v4) verification on the **integrated** verifier path.
//!
//! Expected outcomes are derived independently of the implementation under test:
//! - capability derivation is checked against a **direct transcription** of the derivation definition (substitute
//!   the arguments into each slot, recurse) written here with its own copy of the primitive dictionary;
//! - every resource-limit boundary uses a count worked out by hand from the documented accounting units
//!   (the derivation is written next to each assertion) and is asserted at the exact value (accepted) and
//!   at value − 1 (the specific budget error);
//! - each negative test asserts the specific error variant that proves the intended rejection reason.

use super::*;
use crate::verify::{verify_impl, PhaseStats};
use crate::{
    verify, CmpOp, CodeOffset, ConstIdx, EnumVariant, FuncIdx, FunctionChunk, NativeArity,
    NativeIdx, NativeRegistry, NativeSig, NumBinOp, Reg, VerifyLimits,
};

// ---- builders ----------------------------------------------------------------------------------

const NONE: CapabilityBits = CapabilityBits(0);
const EQ: CapabilityBits = CapabilityBits::EQUATABLE;
const HASH: CapabilityBits = CapabilityBits::HASHABLE;
const CMP: CapabilityBits = CapabilityBits::COMPARABLE;
const PRINT: CapabilityBits = CapabilityBits::PRINTABLE;

fn caps(bits: &[CapabilityBits]) -> CapabilityBits {
    bits.iter().fold(NONE, |a, b| a.union(*b))
}

fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
}
fn float() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Float)
}
fn boolean() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Bool)
}
fn unit() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Unit)
}
fn p(k: u16) -> TypeExpr {
    TypeExpr::Param(k)
}
fn app(base: u32, args: Vec<TypeExpr>) -> TypeExpr {
    TypeExpr::App { base, args }
}

fn rec(name: &str, params: Vec<CapabilityBits>, fields: Vec<TypeExpr>) -> TypeDef {
    TypeDef::Record {
        name: name.into(),
        params,
        fields: fields
            .into_iter()
            .enumerate()
            .map(|(i, t)| (format!("f{i}"), t))
            .collect(),
        visibility: crate::FieldVisibility::ALL_PUBLIC,
    }
}

fn enm(name: &str, params: Vec<CapabilityBits>, variants: Vec<Vec<TypeExpr>>) -> TypeDef {
    TypeDef::Enum {
        name: name.into(),
        params,
        variants: variants
            .into_iter()
            .enumerate()
            .map(|(i, payloads)| EnumVariant {
                name: format!("V{i}"),
                payloads,
            })
            .collect(),
        intrinsic: None,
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
        kind: crate::FunctionKind::Plain,
        generic_params: gp,
        params_ty: params,
        ret_ty: ret,
        type_exprs: Vec::new(),
        captures: Vec::new(),
        code,
    }
}

fn ret(r: u32) -> Instr {
    Instr::Return { src: Some(Reg(r)) }
}
fn ret_unit() -> Instr {
    Instr::Return { src: None }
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

fn module(defs: Vec<TypeDef>, funcs: Vec<FunctionChunk>) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.type_defs = defs;
    m.functions = funcs;
    m
}

/// A registry with one `print`-like native at index 0 (variadic, `Unit`, abstract args must be `Printable`).
fn natives() -> NativeRegistry {
    NativeRegistry::from_sigs(vec![NativeSig {
        arity: NativeArity::AtLeast(0),
        ret: crate::NativeRet::Val(ValTy::Unit),
        arg_caps: PRINT,
    }])
}

/// Verify on the integrated path with explicit limits, returning the result (generated-instance count)
/// and the recorded aggregate-budget snapshots.
fn run(m: &BytecodeModule, limits: &VerifyLimits) -> (Result<usize, VerifyError>, PhaseStats) {
    let reg = natives();
    let mut stats = PhaseStats::default();
    let __imp1 = crate::test_imported(m, &reg);
    let r = verify_impl(&__imp1, &reg, limits, &mut stats).map(|v| v.generated_instances());
    (r, stats)
}

fn ok(m: &BytecodeModule) -> usize {
    match run(m, &VerifyLimits::default()).0 {
        Ok(n) => n,
        Err(e) => panic!("expected the module to verify, got {e:?}"),
    }
}

fn err(m: &BytecodeModule) -> VerifyError {
    match run(m, &VerifyLimits::default()).0 {
        Ok(_) => panic!("expected a verification error"),
        Err(e) => e,
    }
}

fn limits_with(f: impl FnOnce(&mut VerifyLimits)) -> VerifyLimits {
    let mut l = VerifyLimits::default();
    f(&mut l);
    l
}

// ---- Derivation reference (direct transcription, independent of the evaluator) ------------------

/// The ratified primitive dictionary, restated literally (not taken from the implementation).
fn ref_prim(p: PrimTy) -> CapabilityBits {
    match p {
        PrimTy::Int | PrimTy::Str => caps(&[EQ, HASH, CMP, PRINT]),
        PrimTy::Bool => caps(&[EQ, HASH, PRINT]),
        PrimTy::Float => caps(&[EQ, CMP, PRINT]),
        PrimTy::Unit => EQ,
        // v6: `Error` is printable only; a handle provides no capability.
        PrimTy::Error => PRINT,
        PrimTy::Handle(_) => caps(&[]),
        // The reference evaluator has no registry: an opaque value type has no capability (the registry's
        // declarations are tested through `verify` with a registry that declares value types).
        PrimTy::Opaque(_) => caps(&[]),
    }
}

fn ref_subst(te: &TypeExpr, args: &[TypeExpr]) -> TypeExpr {
    match te {
        TypeExpr::Prim(_) => te.clone(),
        TypeExpr::Param(k) => args[*k as usize].clone(),
        TypeExpr::App { base, args: inner } => TypeExpr::App {
            base: *base,
            args: inner.iter().map(|a| ref_subst(a, args)).collect(),
        },
        TypeExpr::Func { params, ret } => TypeExpr::Func {
            params: params.iter().map(|a| ref_subst(a, args)).collect(),
            ret: Box::new(ref_subst(ret, args)),
        },
        TypeExpr::Coll { ctor, args: inner } => TypeExpr::Coll {
            ctor: *ctor,
            args: inner.iter().map(|a| ref_subst(a, args)).collect(),
        },
    }
}

/// `caps_sym(te, Γ)`: primitive → dictionary; `Param(k)` → `Γ(k)`; `App(b, args)` → the intersection of
/// `{Equatable, Hashable, Printable}` with the capabilities of every slot of `b` after substituting `args`.
fn ref_caps(defs: &[TypeDef], te: &TypeExpr, gamma: &[CapabilityBits]) -> CapabilityBits {
    match te {
        TypeExpr::Prim(p) => ref_prim(*p),
        TypeExpr::Param(k) => gamma[*k as usize],
        TypeExpr::Func { .. } => {
            CapabilityBits(CapabilityBits::EQUATABLE.0 | CapabilityBits::PRINTABLE.0)
        }
        // Reference model of the collection rule: a weak reference is {Equatable, Printable}; a list, map or set is
        // that set intersected with every argument's capabilities.
        TypeExpr::Coll { ctor, args } => {
            let mut acc = caps(&[EQ, PRINT]);
            if *ctor != crate::CollCtor::Weak {
                for a in args {
                    acc = acc.intersect(ref_caps(defs, a, gamma));
                }
            }
            acc
        }
        TypeExpr::App { base, args } => {
            let def = &defs[*base as usize];
            let slot_types: Vec<TypeExpr> = match def {
                TypeDef::Record { fields, .. } => fields.iter().map(|(_, t)| t.clone()).collect(),
                TypeDef::Enum { variants, .. } => variants
                    .iter()
                    .flat_map(|v| v.payloads.iter().cloned())
                    .collect(),
            };
            let mut acc = caps(&[EQ, HASH, PRINT]);
            for s in &slot_types {
                acc = acc.intersect(ref_caps(defs, &ref_subst(s, args), gamma));
            }
            acc
        }
    }
}

/// A definition set covering every derivation shape: parameter slots, primitive slots of each kind, an
/// unused parameter, an empty record, enum variants (incl. an empty one), nested applications, `Unit`.
fn caps_defs() -> Vec<TypeDef> {
    vec![
        rec("Box", vec![NONE], vec![p(0)]),               // 0
        rec("Pair", vec![NONE, NONE], vec![p(0), p(1)]),  // 1
        rec("Ph", vec![NONE], vec![int()]),               // 2 (unused param)
        rec("E", vec![], vec![]),                         // 3 (empty)
        enm("Opt", vec![NONE], vec![vec![], vec![p(0)]]), // 4
        rec(
            "Nest",
            vec![NONE],
            vec![app(0, vec![app(1, vec![p(0), float()])])],
        ), // 5
        rec("Uni", vec![NONE], vec![unit(), p(0)]),       // 6
        rec(
            "Deep",
            vec![NONE, NONE],
            vec![
                app(4, vec![app(1, vec![p(1), app(0, vec![p(0)])])]),
                app(2, vec![p(0)]),
            ],
        ), // 7
    ]
}

fn big_limits() -> VerifyLimits {
    limits_with(|l| {
        l.max_capability_derivation_work = u64::MAX;
        l.max_substitution_work = u64::MAX;
        l.max_type_expr_nodes = u64::MAX;
        l.max_generic_metadata_bytes = u64::MAX;
    })
}

#[test]
fn caps_hand_derived_values() {
    // Each expected set is reasoned from the rule, not computed: a composite keeps Eq/Hash/Print only if
    // every component has it, and is never Comparable.
    let defs = caps_defs();
    let limits = big_limits();
    let mut b = Budget::new(&limits);
    let mut ev = CapsEval::default();
    let mut c = |te: TypeExpr, gamma: &[CapabilityBits]| {
        ev.type_expr(&defs, &te, gamma, false, &mut b).unwrap()
    };
    assert_eq!(c(app(0, vec![int()]), &[]), caps(&[EQ, HASH, PRINT])); // Box<Int>: Comparable stripped
    assert_eq!(c(app(0, vec![float()]), &[]), caps(&[EQ, PRINT])); // Float is not Hashable
    assert_eq!(c(app(0, vec![unit()]), &[]), EQ); // Unit is Equatable only
    assert_eq!(c(app(0, vec![p(0)]), &[NONE]), NONE); // unconstrained parameter
    assert_eq!(c(app(0, vec![p(0)]), &[caps(&[EQ, CMP])]), EQ); // bound minus Comparable
    assert_eq!(c(app(1, vec![int(), float()]), &[]), caps(&[EQ, PRINT]));
    assert_eq!(c(app(2, vec![p(0)]), &[NONE]), caps(&[EQ, HASH, PRINT])); // unused param ignored
    assert_eq!(c(app(3, vec![]), &[]), caps(&[EQ, HASH, PRINT])); // genuinely empty record
    assert_eq!(c(app(4, vec![boolean()]), &[]), caps(&[EQ, HASH, PRINT]));
    assert_eq!(c(app(4, vec![float()]), &[]), caps(&[EQ, PRINT]));
    assert_eq!(c(app(5, vec![int()]), &[]), caps(&[EQ, PRINT])); // nested Float component
    assert_eq!(c(app(6, vec![int()]), &[]), EQ); // the Unit field strips Hash/Print
    assert_eq!(c(int(), &[]), caps(&[EQ, HASH, CMP, PRINT]));
}

#[test]
fn caps_match_direct_definition_transcription_exhaustively() {
    // Differential check over every type expression up to application depth 2 built from the leaves
    // {Int, Float, Bool, String, Unit, P0, P1} and the definitions above, under several bound
    // environments. One evaluator (one memo) answers every query, so cache reuse is exercised too.
    let defs = caps_defs();
    let leaves = vec![
        int(),
        float(),
        boolean(),
        TypeExpr::Prim(PrimTy::Str),
        unit(),
        p(0),
        p(1),
    ];
    let arity: Vec<usize> = defs.iter().map(|d| d.n_params()).collect();
    let apps_over = |pool: &[TypeExpr], second: &[TypeExpr]| -> Vec<TypeExpr> {
        let mut out = Vec::new();
        for (b, &n) in arity.iter().enumerate() {
            match n {
                0 => out.push(app(b as u32, vec![])),
                1 => out.extend(pool.iter().map(|a| app(b as u32, vec![a.clone()]))),
                _ => {
                    for a in pool {
                        for c in second {
                            out.push(app(b as u32, vec![a.clone(), c.clone()]));
                        }
                    }
                }
            }
        }
        out
    };
    let level1 = apps_over(&leaves, &leaves);
    let mut level2 = apps_over(&level1, &leaves);
    level2.extend(apps_over(&leaves, &level1));
    let gammas: Vec<[CapabilityBits; 2]> = vec![
        [NONE, NONE],
        [caps(&[EQ, HASH, CMP, PRINT]), caps(&[EQ, HASH, CMP, PRINT])],
        [EQ, CMP],
        [caps(&[HASH, PRINT]), caps(&[EQ, PRINT])],
    ];
    let limits = big_limits();
    let mut b = Budget::new(&limits);
    let mut ev = CapsEval::default();
    let mut checked = 0usize;
    for g in &gammas {
        for te in leaves.iter().chain(&level1).chain(&level2) {
            let got = ev.type_expr(&defs, te, g, false, &mut b).unwrap();
            assert_eq!(got, ref_caps(&defs, te, g), "{te:?} under {g:?}");
            checked += 1;
        }
    }
    assert!(
        checked > 10_000,
        "differential coverage too small: {checked}"
    );
}

#[test]
fn bound_entailment_is_checked_on_arguments_separately_from_derivation() {
    // Key<T: Hashable>; Ph<T>{x: Int}. Key<Ph<P0>> with P0 unconstrained is well-formed: Ph's capabilities do
    // not depend on its (unused) argument. Key<P0> is not: P0 provides nothing.
    let defs = vec![
        rec("Key", vec![HASH], vec![p(0)]),
        rec("Ph", vec![NONE], vec![int()]),
    ];
    let limits = big_limits();
    let mut b = Budget::new(&limits);
    let mut ev = CapsEval::default();
    let ok = ev.type_expr(
        &defs,
        &app(0, vec![app(1, vec![p(0)])]),
        &[NONE],
        true,
        &mut b,
    );
    assert_eq!(ok, Ok(caps(&[EQ, HASH, PRINT])));
    let bad = ev.type_expr(&defs, &app(0, vec![p(0)]), &[NONE], true, &mut b);
    assert!(matches!(bad, Err(VerifyError::BoundNotSatisfied { .. })));
}

// ---- Capability derivation on the real path --------------------------------------------------

/// `n` chained definitions `D0<T>{f: D1<T>} … D(n-1)<T>{f: T}`, plus `Box<T: Equatable>{v: T}` and
/// `W<U: Equatable>{b: Box<D0<U>>}`: entailment of `Box<D0<U>>` derives `caps(D0<U>)`, which descends the
/// whole chain although every slot has `App` depth ≤ 2.
fn deep_chain_module(n: u32) -> BytecodeModule {
    let mut defs = Vec::new();
    for i in 0..n {
        let slot = if i + 1 < n {
            app(i + 1, vec![p(0)])
        } else {
            p(0)
        };
        defs.push(rec(&format!("D{i}"), vec![NONE], vec![slot]));
    }
    defs.push(rec("Box", vec![EQ], vec![p(0)])); // index n
    defs.push(rec("W", vec![EQ], vec![app(n, vec![app(0, vec![p(0)])])]));
    module(defs, vec![])
}

#[test]
fn deep_definition_chain_with_shallow_nesting_is_stack_safe() {
    // 20 000 chained definitions (40 001 serialized nodes, within L5). Run on a thread with a deliberately
    // small stack: a derivation that recursed once per definition would abort the process; the explicit
    // stack completes. The chain is Equatable under U: Equatable, so the module is accepted.
    let m = deep_chain_module(20_000);
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || run(&m, &VerifyLimits::default()).0)
        .unwrap();
    assert_eq!(handle.join().expect("no stack overflow"), Ok(0));
}

#[test]
fn deep_definition_chain_exhausting_l9_is_a_controlled_rejection() {
    let m = deep_chain_module(20_000);
    let (r, _) = run(
        &m,
        &limits_with(|l| l.max_capability_derivation_work = 10_000),
    );
    assert_eq!(r, Err(VerifyError::CapabilityBudget));
}

/// `S_i<T>{a: S_{i+1}<T>, b: S_{i+1}<T>}` for `levels` levels, with `W<U: Eq>{b: Box<S0<U>>}`.
fn shared_dag(levels: u32) -> BytecodeModule {
    let mut defs = Vec::new();
    for i in 0..levels {
        let s = if i + 1 < levels {
            app(i + 1, vec![p(0)])
        } else {
            p(0)
        };
        defs.push(rec(&format!("S{i}"), vec![NONE], vec![s.clone(), s]));
    }
    defs.push(rec("Box", vec![EQ], vec![p(0)]));
    defs.push(rec(
        "W",
        vec![EQ],
        vec![app(levels, vec![app(0, vec![p(0)])])],
    ));
    module(defs, vec![])
}

#[test]
fn shared_definition_dag_is_linear_not_exponential() {
    // A substitution-based derivation of S0<U> makes 2^levels calls (2^60 here); the memoized one handles
    // each (definition, argument capabilities) frame a bounded number of times, so doubling the depth
    // roughly doubles the work.
    let (r60, s60) = run(&shared_dag(60), &VerifyLimits::default());
    let (r120, s120) = run(&shared_dag(120), &VerifyLimits::default());
    assert_eq!((r60, r120), (Ok(0), Ok(0)));
    assert!(
        s120.l9 <= 2 * s60.l9 + 64,
        "not linear: {} vs {}",
        s60.l9,
        s120.l9
    );
}

/// `D_i<T>{f: D_{i+1}<Pair<T,T>>}` for `levels` levels, with `W<U: Eq>{b: Box<D0<U>>}`.
fn duplicating_chain(levels: u32) -> BytecodeModule {
    let pair = levels; // index of Pair
    let mut defs = Vec::new();
    for i in 0..levels {
        let s = if i + 1 < levels {
            app(i + 1, vec![app(pair, vec![p(0), p(0)])])
        } else {
            p(0)
        };
        defs.push(rec(&format!("D{i}"), vec![NONE], vec![s]));
    }
    defs.push(rec("Pair", vec![NONE, NONE], vec![p(0), p(1)])); // levels
    defs.push(rec("Box", vec![EQ], vec![p(0)])); // levels + 1
    defs.push(rec(
        "W",
        vec![EQ],
        vec![app(levels + 1, vec![app(0, vec![p(0)])])],
    ));
    module(defs, vec![])
}

#[test]
fn argument_duplication_does_not_expand_substitution_trees() {
    // Substituting would double the argument at every level (2^25 nodes after 25 levels, 2^50 after 50).
    // The compositional derivation only ever handles capability sets: the work grows linearly.
    let (r25, s25) = run(&duplicating_chain(25), &VerifyLimits::default());
    let (r50, s50) = run(&duplicating_chain(50), &VerifyLimits::default());
    assert_eq!((r25, r50), (Ok(0), Ok(0)));
    assert!(
        s50.l9 <= 2 * s25.l9 + 64,
        "not linear: {} vs {}",
        s25.l9,
        s50.l9
    );
}

#[test]
fn constrained_versus_unconstrained_parameter_in_nested_application() {
    // Box<T: Equatable>; Outer<U>{x: Box<Box<U>>}: the inner Box<U> needs U: Equatable.
    let boxd = rec("Box", vec![EQ], vec![p(0)]);
    let bad = module(
        vec![
            boxd.clone(),
            rec("Outer", vec![NONE], vec![app(0, vec![app(0, vec![p(0)])])]),
        ],
        vec![],
    );
    assert!(matches!(err(&bad), VerifyError::BoundNotSatisfied { .. }));
    let good = module(
        vec![
            boxd,
            rec("Outer", vec![EQ], vec![app(0, vec![app(0, vec![p(0)])])]),
        ],
        vec![],
    );
    assert_eq!(ok(&good), 0);
}

#[test]
fn closed_instance_argument_entailment_positive_and_negative() {
    // Key<T: Hashable>; Box<T>{v: T}. Key<Box<Int>> is fine (Box<Int> is Hashable); Key<Box<Float>> is not.
    let defs = vec![
        rec("Key", vec![HASH], vec![p(0)]),
        rec("Box", vec![NONE], vec![p(0)]),
    ];
    let with_instances = |inner: PrimTy| {
        let mut m = module(defs.clone(), vec![]);
        m.closed = (vec![
            InstanceEntry {
                base: 1,
                args: vec![ClosedArg::Prim(inner)],
            },
            InstanceEntry {
                base: 0,
                args: vec![ClosedArg::Ref(0)],
            },
        ])
        .into_iter()
        .map(crate::ClosedEntry::from)
        .collect::<Vec<_>>();
        m
    };
    assert_eq!(ok(&with_instances(PrimTy::Int)), 0);
    assert!(matches!(
        err(&with_instances(PrimTy::Float)),
        VerifyError::BoundNotSatisfied { .. }
    ));
}

#[test]
fn l9_exact_boundary() {
    // Box<T: Equatable>{v: T}; W<U: Equatable>{b: Box<U>}. Hand count (L9 units):
    //   Box slot `T` under Γ=[Eq]: 1 node                                                  = 1
    //   W slot `Box<U>`: App node 1 + arg `U` 1 + derive(Box,[Eq]): entry 1 + one pass 1 + slot node 1 = 5
    // No instances, no functions. Total 6.
    let m = module(
        vec![
            rec("Box", vec![EQ], vec![p(0)]),
            rec("W", vec![EQ], vec![app(0, vec![p(0)])]),
        ],
        vec![],
    );
    let (r, st) = run(&m, &VerifyLimits::default());
    assert_eq!(r, Ok(0));
    assert_eq!(st.l9, 6);
    assert_eq!(
        run(&m, &limits_with(|l| l.max_capability_derivation_work = 6)).0,
        Ok(0)
    );
    assert_eq!(
        run(&m, &limits_with(|l| l.max_capability_derivation_work = 5)).0,
        Err(VerifyError::CapabilityBudget)
    );
}

// ---- Frozen universe and closure completeness ------------------------------------------------

#[test]
fn pre_interned_instance_dependencies_are_traversed() {
    // Box<T>{v: T}; Wrapper<T>{w: Box<T>}. Only Wrapper<Int> is serialized; the closure must still visit
    // its slots and generate Box<Int> (skip on processed, never on interned). The function reads the field
    // and the nested field, which requires Box<Int> to exist in the universe.
    let defs = vec![
        rec("Box", vec![NONE], vec![p(0)]),
        rec("Wrapper", vec![NONE], vec![app(0, vec![p(0)])]),
    ];
    let mut m = module(
        defs,
        vec![func(
            "f",
            vec![],
            vec![app(1, vec![int()])],
            int(),
            3,
            vec![
                Instr::GetField {
                    dst: Reg(1),
                    src: Reg(0),
                    field_idx: 0,
                },
                Instr::GetField {
                    dst: Reg(2),
                    src: Reg(1),
                    field_idx: 0,
                },
                ret(2),
            ],
        )],
    );
    m.closed = (vec![InstanceEntry {
        base: 1,
        args: vec![ClosedArg::Prim(PrimTy::Int)],
    }])
    .into_iter()
    .map(crate::ClosedEntry::from)
    .collect::<Vec<_>>();
    assert_eq!(ok(&m), 1); // exactly Box<Int> was generated
}

#[test]
fn serialized_instances_are_roots_even_when_unreferenced() {
    // R1: a serialized instance nothing else names (no function, no slot) is still processed: its slot
    // dependency Box<Int> joins the universe. Without R1, the universe would hold Wrapper<Int> with an
    // unresolvable component.
    let mut m = module(
        vec![
            rec("Box", vec![NONE], vec![p(0)]),
            rec("Wrapper", vec![NONE], vec![app(0, vec![p(0)])]),
        ],
        vec![],
    );
    m.closed = (vec![InstanceEntry {
        base: 1,
        args: vec![ClosedArg::Prim(PrimTy::Int)],
    }])
    .into_iter()
    .map(crate::ClosedEntry::from)
    .collect::<Vec<_>>();
    assert_eq!(ok(&m), 1);
}

#[test]
fn param_slot_substituting_to_a_composite_joins_the_closure() {
    // Cell<T>{v: T} at Cell<Box<Int>>: the Param slot resolves to the composite Box<Int>. Nothing is
    // serialized; the signature root generates Cell<Box<Int>> and Box<Int>.
    let defs = vec![
        rec("Box", vec![NONE], vec![p(0)]),
        rec("Cell", vec![NONE], vec![p(0)]),
    ];
    let m = module(
        defs,
        vec![func(
            "f",
            vec![],
            vec![app(1, vec![app(0, vec![int()])])],
            int(),
            3,
            vec![
                Instr::GetField {
                    dst: Reg(1),
                    src: Reg(0),
                    field_idx: 0,
                },
                Instr::GetField {
                    dst: Reg(2),
                    src: Reg(1),
                    field_idx: 0,
                },
                ret(2),
            ],
        )],
    );
    assert_eq!(ok(&m), 2);
}

#[test]
fn nested_concrete_type_arguments_join_the_closure() {
    // Pair<A,B>; Opt<T>. Signature Pair<Int, Opt<Bool>> generates Pair<…> and the nested Opt<Bool>.
    let defs = vec![
        rec("Pair", vec![NONE, NONE], vec![p(0), p(1)]),
        enm("Opt", vec![NONE], vec![vec![], vec![p(0)]]),
    ];
    let m = module(
        defs,
        vec![func(
            "f",
            vec![],
            vec![app(0, vec![int(), app(1, vec![boolean()])])],
            unit(),
            1,
            vec![ret_unit()],
        )],
    );
    assert_eq!(ok(&m), 2);
}

#[test]
fn equal_structures_canonicalize_to_one_instance() {
    // Two functions name Box<Int>: one generated instance, not two.
    let defs = vec![rec("Box", vec![NONE], vec![p(0)])];
    let f = |n: &str| {
        func(
            n,
            vec![],
            vec![app(0, vec![int()])],
            unit(),
            1,
            vec![ret_unit()],
        )
    };
    assert_eq!(ok(&module(defs, vec![f("a"), f("b")])), 1);
}

#[test]
fn serialized_table_defects_are_rejected() {
    let defs = vec![rec("Box", vec![NONE], vec![p(0)])];
    let bx = |a: ClosedArg| InstanceEntry {
        base: 0,
        args: vec![a],
    };
    let mut dup = module(defs.clone(), vec![]);
    dup.closed = (vec![
        bx(ClosedArg::Prim(PrimTy::Int)),
        bx(ClosedArg::Prim(PrimTy::Int)),
    ])
    .into_iter()
    .map(crate::ClosedEntry::from)
    .collect::<Vec<_>>();
    assert_eq!(
        err(&dup),
        VerifyError::InstanceMalformed {
            what: "duplicate canonical instance in the serialized table"
        }
    );
    let mut fwd = module(defs.clone(), vec![]);
    fwd.closed = (vec![bx(ClosedArg::Ref(0))])
        .into_iter()
        .map(crate::ClosedEntry::from)
        .collect::<Vec<_>>();
    assert_eq!(
        err(&fwd),
        VerifyError::InstanceMalformed {
            what: "instance reference is not acyclic / topologically ordered"
        }
    );
    let mut arity = module(defs, vec![]);
    arity.closed = (vec![InstanceEntry {
        base: 0,
        args: vec![],
    }])
    .into_iter()
    .map(crate::ClosedEntry::from)
    .collect::<Vec<_>>();
    assert_eq!(
        err(&arity),
        VerifyError::InstanceMalformed {
            what: "instance argument count does not match the base's parameter count"
        }
    );
}

/// A generic `mk<T>(x: T) -> Unit` whose body constructs the closed `Box<Int>` through its open table.
fn generic_with_closed_open_construction() -> FunctionChunk {
    let mut f = func(
        "mk",
        vec![NONE],
        vec![p(0)],
        unit(),
        3,
        vec![
            Instr::LoadConst {
                dst: Reg(1),
                k: ConstIdx(0),
            },
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(1)],
            },
            ret_unit(),
        ],
    );
    f.type_exprs = vec![app(0, vec![int()])];
    f
}

#[test]
fn reachability_is_explicit_unreached_open_constructions_generate_nothing() {
    // An open construction is not a root: in a generic function nobody calls, the closed Box<Int> it builds
    // is not added to the universe (it is verified symbolically). Once a non-generic caller instantiates
    // the function, the construction is resolved under the concrete environment and Box<Int> is generated.
    let defs = vec![rec("Box", vec![NONE], vec![p(0)])];
    let mut unreached = module(defs.clone(), vec![generic_with_closed_open_construction()]);
    unreached.consts.intern(crate::Const::Int(1));
    assert_eq!(ok(&unreached), 0);

    let caller = func(
        "main",
        vec![],
        vec![],
        unit(),
        2,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            call(0, 0, 1, 1, vec![int()]),
            ret_unit(),
        ],
    );
    let mut reached = module(defs, vec![generic_with_closed_open_construction(), caller]);
    reached.consts.intern(crate::Const::Int(1));
    assert_eq!(ok(&reached), 1);
}

#[test]
fn recursion_through_an_application_argument_is_a_cyclic_definition() {
    // R{f: Box<R>}: the base R occurs nested inside Box's argument.
    let m = module(
        vec![
            rec("Box", vec![NONE], vec![p(0)]),
            rec("R", vec![], vec![app(0, vec![app(1, vec![])])]),
        ],
        vec![],
    );
    assert_eq!(
        err(&m),
        VerifyError::TypeDefMalformed {
            what: "recursive (cyclic) type definition"
        }
    );
}

// ---- Growth check ------------------------------------------------------------------------------

fn gfun(
    name: &str,
    n_tp: usize,
    params: Vec<TypeExpr>,
    code: Vec<Instr>,
    nreg: u32,
) -> FunctionChunk {
    func(name, vec![NONE; n_tp], params, unit(), nreg, code)
}

fn assert_expanding(m: &BytecodeModule) {
    assert!(
        matches!(err(m), VerifyError::ExpandingInstantiation { .. }),
        "expected the growth check to reject"
    );
}

#[test]
fn growth_direct_recursion_with_deepening_is_rejected() {
    // f<T>(x: T) calls f::<Box<T>>.
    let defs = vec![rec("Box", vec![NONE], vec![p(0)])];
    let f = gfun(
        "f",
        1,
        vec![],
        vec![call(0, 0, 0, 0, vec![app(0, vec![p(0)])]), ret_unit()],
        1,
    );
    assert_expanding(&module(defs, vec![f]));
}

#[test]
fn growth_mutual_and_indirect_recursion_is_rejected() {
    // f<T> calls g::<Box<T>>; g<U> calls h::<U>; h<V> calls f::<V>.
    let defs = vec![rec("Box", vec![NONE], vec![p(0)])];
    let f = gfun(
        "f",
        1,
        vec![],
        vec![call(1, 0, 0, 0, vec![app(0, vec![p(0)])]), ret_unit()],
        1,
    );
    let g = gfun(
        "g",
        1,
        vec![],
        vec![call(2, 0, 0, 0, vec![p(0)]), ret_unit()],
        1,
    );
    let h = gfun(
        "h",
        1,
        vec![],
        vec![call(0, 0, 0, 0, vec![p(0)]), ret_unit()],
        1,
    );
    assert_expanding(&module(defs.clone(), vec![f.clone(), g.clone(), h]));
    // Two-function mutual recursion.
    let g2 = gfun(
        "g",
        1,
        vec![],
        vec![call(0, 0, 0, 0, vec![p(0)]), ret_unit()],
        1,
    );
    assert_expanding(&module(defs, vec![f, g2]));
}

#[test]
fn growth_alternating_call_sites_are_rejected() {
    // f<T,U> calls f::<Box<U>, Int> and f::<Int, T>; each call alone stabilizes, together they expand.
    let defs = vec![rec("Box", vec![NONE], vec![p(0)])];
    let f = gfun(
        "f",
        2,
        vec![],
        vec![
            call(0, 0, 0, 0, vec![app(0, vec![p(1)]), int()]),
            call(0, 0, 0, 0, vec![int(), p(0)]),
            ret_unit(),
        ],
        1,
    );
    assert_expanding(&module(defs, vec![f]));
}

#[test]
fn growth_nested_deepening_inside_a_type_argument_is_rejected() {
    // f<T> calls f::<Pair<Int, Box<T>>> (depth 2).
    let defs = vec![
        rec("Box", vec![NONE], vec![p(0)]),
        rec("Pair", vec![NONE, NONE], vec![p(0), p(1)]),
    ];
    let f = gfun(
        "f",
        1,
        vec![],
        vec![
            call(0, 0, 0, 0, vec![app(1, vec![int(), app(0, vec![p(0)])])]),
            ret_unit(),
        ],
        1,
    );
    assert_expanding(&module(defs, vec![f]));
}

#[test]
fn growth_permutation_and_grounding_are_accepted() {
    // Permutation: f<T,U> calls f::<U,T> (weight-0 cycle). Grounding: g<T> calls g::<Int>. A non-generic
    // caller instantiates both, so the closure runs and terminates.
    let f = gfun(
        "f",
        2,
        vec![],
        vec![call(0, 0, 0, 0, vec![p(1), p(0)]), ret_unit()],
        1,
    );
    let g = gfun(
        "g",
        1,
        vec![],
        vec![call(1, 0, 0, 0, vec![int()]), ret_unit()],
        1,
    );
    let main = func(
        "main",
        vec![],
        vec![],
        unit(),
        1,
        vec![
            call(0, 0, 0, 0, vec![int(), boolean()]),
            call(1, 0, 0, 0, vec![float()]),
            ret_unit(),
        ],
    );
    assert_eq!(ok(&module(vec![], vec![f, g, main])), 0);
}

// ---- Entailment, exact operand types, shared bodies ---------------------------------------------

#[test]
fn slot_application_requires_the_enclosing_bound() {
    // Key<T: Hashable>{v: T}; Wrapper<U>{key: Key<U>} is rejected; Wrapper<U: Hashable> is accepted.
    let key = rec("Key", vec![HASH], vec![p(0)]);
    let bad = module(
        vec![
            key.clone(),
            rec("Wrapper", vec![NONE], vec![app(0, vec![p(0)])]),
        ],
        vec![],
    );
    assert!(matches!(err(&bad), VerifyError::BoundNotSatisfied { .. }));
    let good = module(
        vec![key, rec("Wrapper", vec![HASH], vec![app(0, vec![p(0)])])],
        vec![],
    );
    assert_eq!(ok(&good), 0);
}

#[test]
fn signature_application_requires_the_function_bound() {
    let key = rec("Key", vec![HASH], vec![p(0)]);
    let f = |b: CapabilityBits| {
        func(
            "f",
            vec![b],
            vec![app(0, vec![p(0)])],
            unit(),
            1,
            vec![ret_unit()],
        )
    };
    assert!(matches!(
        err(&module(vec![key.clone()], vec![f(NONE)])),
        VerifyError::BoundNotSatisfied { .. }
    ));
    assert_eq!(ok(&module(vec![key], vec![f(HASH)])), 0);
}

#[test]
fn call_type_argument_must_satisfy_the_callee_bound() {
    // g<T: Comparable>; main calls g::<Bool> (Bool is not Comparable) → rejected; g::<Int> accepted.
    // A generic caller h<U> passing its own U needs U: Comparable.
    let g = func("g", vec![CMP], vec![], unit(), 1, vec![ret_unit()]);
    let caller = |targ: TypeExpr| {
        func(
            "main",
            vec![],
            vec![],
            unit(),
            1,
            vec![call(0, 0, 0, 0, vec![targ]), ret_unit()],
        )
    };
    assert_eq!(
        err(&module(vec![], vec![g.clone(), caller(boolean())])),
        VerifyError::BoundNotSatisfied {
            what: "call type argument does not satisfy the callee's bound"
        }
    );
    assert_eq!(ok(&module(vec![], vec![g.clone(), caller(int())])), 0);
    let h = |b: CapabilityBits| {
        func(
            "h",
            vec![b],
            vec![],
            unit(),
            1,
            vec![call(0, 0, 0, 0, vec![p(0)]), ret_unit()],
        )
    };
    assert!(matches!(
        err(&module(vec![], vec![g.clone(), h(NONE)])),
        VerifyError::BoundNotSatisfied { .. }
    ));
    assert_eq!(ok(&module(vec![], vec![g, h(CMP)])), 0);
}

/// `f<…>(a, b) -> Bool { r2 := op(a, b); return r2 }` over the given parameter types and bounds.
fn binop_fn(gp: Vec<CapabilityBits>, a: TypeExpr, b: TypeExpr, op: Instr) -> FunctionChunk {
    func("f", gp, vec![a, b], boolean(), 3, vec![op, ret(2)])
}
fn value_eq() -> Instr {
    Instr::ValueEq {
        ne: false,
        dst: Reg(2),
        a: Reg(0),
        b: Reg(1),
    }
}
fn value_cmp() -> Instr {
    Instr::ValueCmp {
        op: CmpOp::Lt,
        dst: Reg(2),
        a: Reg(0),
        b: Reg(1),
    }
}

#[test]
fn value_eq_and_cmp_require_the_same_static_type_and_the_capability() {
    // Same Param with the bound → accepted.
    assert_eq!(
        ok(&module(
            vec![],
            vec![binop_fn(vec![EQ], p(0), p(0), value_eq())]
        )),
        0
    );
    assert_eq!(
        ok(&module(
            vec![],
            vec![binop_fn(vec![CMP], p(0), p(0), value_cmp())]
        )),
        0
    );
    // Distinct symbolic types, each Equatable → rejected for the type mismatch, not a capability.
    assert_eq!(
        err(&module(
            vec![],
            vec![binop_fn(vec![EQ, EQ], p(0), p(1), value_eq())]
        )),
        VerifyError::OperandTypeMismatch { what: "ValueEq" }
    );
    // Int vs Float (both Comparable) → type mismatch.
    assert_eq!(
        err(&module(
            vec![],
            vec![binop_fn(vec![], int(), float(), value_cmp())]
        )),
        VerifyError::OperandTypeMismatch { what: "ValueCmp" }
    );
    // Same Param without the bound → capability error.
    assert_eq!(
        err(&module(
            vec![],
            vec![binop_fn(vec![NONE], p(0), p(0), value_eq())]
        )),
        VerifyError::CapabilityNotAvailable { what: "ValueEq" }
    );
    // Bool is Equatable but not Comparable; a record is never Comparable.
    assert_eq!(
        err(&module(
            vec![],
            vec![binop_fn(vec![], boolean(), boolean(), value_cmp())]
        )),
        VerifyError::CapabilityNotAvailable { what: "ValueCmp" }
    );
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let m = module(
        vec![boxd.clone()],
        vec![binop_fn(
            vec![],
            app(0, vec![int()]),
            app(0, vec![int()]),
            value_cmp(),
        )],
    );
    assert_eq!(
        err(&m),
        VerifyError::CapabilityNotAvailable { what: "ValueCmp" }
    );
    // An open application is Equatable only through its argument's bound.
    let open_eq = |b: CapabilityBits| {
        module(
            vec![boxd.clone()],
            vec![binop_fn(
                vec![b],
                app(0, vec![p(0)]),
                app(0, vec![p(0)]),
                value_eq(),
            )],
        )
    };
    assert_eq!(
        err(&open_eq(NONE)),
        VerifyError::CapabilityNotAvailable { what: "ValueEq" }
    );
    assert_eq!(ok(&open_eq(EQ)), 0);
}

#[test]
fn open_applications_from_signature_and_table_share_one_identity() {
    // f<T: Eq>(a: Box<T>, x: T): construct Box<T> through the open table and compare it with the
    // signature-derived Box<T> using CompositeEq — the two must be the same canonical symbolic type.
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let mut f = func(
        "f",
        vec![EQ],
        vec![app(0, vec![p(0)]), p(0)],
        boolean(),
        4,
        vec![
            Instr::NewRecord {
                dst: Reg(2),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(1)],
            },
            Instr::CompositeEq {
                ne: false,
                dst: Reg(3),
                a: Reg(0),
                b: Reg(2),
            },
            ret(3),
        ],
    );
    f.type_exprs = vec![app(0, vec![p(0)])];
    assert_eq!(ok(&module(vec![boxd], vec![f])), 0);
}

#[test]
fn distinct_symbolic_types_with_equal_capabilities_stay_distinct() {
    // f<T: Eq, U: Eq>(a: Box<T>, b: Box<U>): CompositeEq a b — same capabilities, different types.
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let f = func(
        "f",
        vec![EQ, EQ],
        vec![app(0, vec![p(0)]), app(0, vec![p(1)])],
        boolean(),
        3,
        vec![
            Instr::CompositeEq {
                ne: false,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            ret(2),
        ],
    );
    assert_eq!(
        err(&module(vec![boxd], vec![f])),
        VerifyError::CompositeContract {
            func: 0,
            pc: 0,
            what: "CompositeEq operands are different composite types"
        }
    );
}

#[test]
fn type_agnostic_ops_preserve_exact_parameter_identity() {
    // f<T, U>(a: T, b: U) -> T: returning b (a U) is rejected; returning a moved copy of a is accepted.
    let bad = func(
        "f",
        vec![NONE, NONE],
        vec![p(0), p(1)],
        p(0),
        2,
        vec![ret(1)],
    );
    assert_eq!(
        err(&module(vec![], vec![bad])),
        VerifyError::ReturnTypeMismatch {
            func: 0,
            pc: 0,
            expected: "type parameter",
            found: "type parameter"
        }
    );
    let good = func(
        "f",
        vec![NONE, NONE],
        vec![p(0), p(1)],
        p(0),
        3,
        vec![
            Instr::Move {
                dst: Reg(2),
                src: Reg(0),
            },
            ret(2),
        ],
    );
    assert_eq!(ok(&module(vec![], vec![good])), 0);
}

#[test]
fn conflicting_join_in_a_generic_body_is_rejected() {
    // if c { r2 := a (T) } else { r2 := 1 (Int) }; return r2 — the join is neither T nor Int.
    let mut m = module(
        vec![],
        vec![func(
            "f",
            vec![NONE],
            vec![p(0), boolean()],
            p(0),
            3,
            vec![
                Instr::JumpIfFalse {
                    cond: Reg(1),
                    target: CodeOffset(3),
                },
                Instr::Move {
                    dst: Reg(2),
                    src: Reg(0),
                },
                Instr::Jump {
                    target: CodeOffset(4),
                },
                Instr::LoadConst {
                    dst: Reg(2),
                    k: ConstIdx(0),
                },
                ret(2),
            ],
        )],
    );
    m.consts.intern(crate::Const::Int(1));
    assert_eq!(
        err(&m),
        VerifyError::OperandTypeMismatch {
            what: "conflicting control-flow join in a generic function body"
        }
    );
}

#[test]
fn print_of_an_abstract_type_requires_printable() {
    // print(x: T): needs T: Printable; Box<T> is Printable iff T is.
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let pr = |b: CapabilityBits, t: TypeExpr| {
        module(
            vec![boxd.clone()],
            vec![func(
                "f",
                vec![b],
                vec![t],
                unit(),
                2,
                vec![
                    Instr::CallNative {
                        native: NativeIdx(0),
                        base: Reg(0),
                        argc: 1,
                        dst: Reg(1),
                    },
                    ret_unit(),
                ],
            )],
        )
    };
    assert_eq!(ok(&pr(PRINT, p(0))), 0);
    assert_eq!(
        err(&pr(NONE, p(0))),
        VerifyError::CapabilityNotAvailable {
            what: "native argument of an abstract type lacks a required capability"
        }
    );
    assert_eq!(ok(&pr(PRINT, app(0, vec![p(0)]))), 0);
    assert!(matches!(
        err(&pr(EQ, app(0, vec![p(0)]))),
        VerifyError::CapabilityNotAvailable { .. }
    ));
}

#[test]
fn closed_types_in_unreached_generic_bodies_get_the_same_verdict() {
    // g<T>() builds the closed Box<Unit> through its table and prints it. Box<Unit> is not Printable, but it
    // is a concrete type: like any concrete argument, its printability is the runtime contract's business,
    // whether or not the function is reached (a reached copy holds a frozen instance instead).
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let mut g = func(
        "g",
        vec![NONE],
        vec![],
        unit(),
        3,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            },
            Instr::CallNative {
                native: NativeIdx(0),
                base: Reg(1),
                argc: 1,
                dst: Reg(2),
            },
            ret_unit(),
        ],
    );
    g.type_exprs = vec![app(0, vec![unit()])];
    let main = func(
        "main",
        vec![],
        vec![],
        unit(),
        1,
        vec![call(0, 0, 0, 0, vec![int()]), ret_unit()],
    );
    let mut unreached = module(vec![boxd.clone()], vec![g.clone()]);
    unreached.consts.intern(crate::Const::Unit);
    let mut reached = module(vec![boxd], vec![g, main]);
    reached.consts.intern(crate::Const::Unit);
    assert_eq!(ok(&unreached), 0);
    assert_eq!(ok(&reached), 1);
}

#[test]
fn per_call_substitution_types_arguments_and_results() {
    // id<T>(x: T) -> T. main: r1 := id::<Int>(1); r2 := r1 + r1 — the result is an Int.
    let id = func("id", vec![NONE], vec![p(0)], p(0), 1, vec![ret(0)]);
    let main = |targ: TypeExpr| {
        func(
            "main",
            vec![],
            vec![],
            unit(),
            3,
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(0),
                },
                call(0, 0, 1, 1, vec![targ]),
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: Reg(2),
                    a: Reg(1),
                    b: Reg(1),
                },
                ret_unit(),
            ],
        )
    };
    let mut good = module(vec![], vec![id.clone(), main(int())]);
    good.consts.intern(crate::Const::Int(1));
    assert_eq!(ok(&good), 0);
    // id::<Bool> with an Int argument: the substituted parameter type is Bool.
    let mut bad = module(vec![], vec![id, main(boolean())]);
    bad.consts.intern(crate::Const::Int(1));
    assert_eq!(
        err(&bad),
        VerifyError::CallArgTypeMismatch {
            func: 1,
            pc: 1,
            arg: 0,
            expected: "Bool",
            found: "Int"
        }
    );
}

#[test]
fn generic_caller_passes_its_parameter_through() {
    // id<T>(x: T) -> T; g<U>(u: U) -> U { return id::<U>(u) } accepted; id::<Int>(u) rejected.
    let id = func("id", vec![NONE], vec![p(0)], p(0), 1, vec![ret(0)]);
    let g = |targ: TypeExpr| {
        func(
            "g",
            vec![NONE],
            vec![p(0)],
            p(0),
            2,
            vec![call(0, 0, 1, 1, vec![targ]), ret(1)],
        )
    };
    assert_eq!(ok(&module(vec![], vec![id.clone(), g(p(0))])), 0);
    assert_eq!(
        err(&module(vec![], vec![id, g(int())])),
        VerifyError::CallArgTypeMismatch {
            func: 1,
            pc: 0,
            arg: 0,
            expected: "Int",
            found: "type parameter"
        }
    );
}

#[test]
fn field_projection_and_open_construction_on_symbolic_types() {
    // get<T>(b: Box<T>) -> T { return b.v } accepted; declaring -> Int rejected.
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let get = |r: TypeExpr| {
        func(
            "get",
            vec![NONE],
            vec![app(0, vec![p(0)])],
            r,
            2,
            vec![
                Instr::GetField {
                    dst: Reg(1),
                    src: Reg(0),
                    field_idx: 0,
                },
                ret(1),
            ],
        )
    };
    assert_eq!(ok(&module(vec![boxd.clone()], vec![get(p(0))])), 0);
    assert!(matches!(
        err(&module(vec![boxd.clone()], vec![get(int())])),
        VerifyError::ReturnTypeMismatch { .. }
    ));
    // mk<T>(x: T) -> Box<T> builds Box<T> from x; building it from an Int is a wrong field type.
    let mk = |field_from_const: bool| {
        let mut f = func(
            "mk",
            vec![NONE],
            vec![p(0)],
            app(0, vec![p(0)]),
            3,
            vec![
                Instr::LoadConst {
                    dst: Reg(1),
                    k: ConstIdx(0),
                },
                Instr::NewRecord {
                    dst: Reg(2),
                    ty: TypeRef::Open(0),
                    field_regs: vec![Reg(if field_from_const { 1 } else { 0 })],
                },
                ret(2),
            ],
        );
        f.type_exprs = vec![app(0, vec![p(0)])];
        let mut m = module(vec![boxd.clone()], vec![f]);
        m.consts.intern(crate::Const::Int(1));
        m
    };
    assert_eq!(ok(&mk(false)), 0);
    assert_eq!(
        err(&mk(true)),
        VerifyError::CompositeContract {
            func: 0,
            pc: 1,
            what: "field/payload value has the wrong type"
        }
    );
}

#[test]
fn open_construction_in_a_non_generic_function_is_rejected() {
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let f = func(
        "f",
        vec![],
        vec![int()],
        unit(),
        2,
        vec![
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Open(0),
                field_regs: vec![Reg(0)],
            },
            ret_unit(),
        ],
    );
    // No open table on the non-generic function (that is its own, earlier error): the construction alone.
    assert_eq!(
        err(&module(vec![boxd], vec![f])),
        VerifyError::CompositeContract {
            func: 0,
            pc: 0,
            what: "open TypeRef in a non-generic function"
        }
    );
}

// ---- Resource limits on the integrated path --------------------------------------------------

#[test]
fn l1_type_parameters_per_declaration_boundary() {
    let def = |n: usize| module(vec![rec("R", vec![NONE; n], vec![])], vec![]);
    assert_eq!(ok(&def(16)), 0);
    assert_eq!(
        err(&def(17)),
        VerifyError::TooManyTypeParams {
            what: "type definition"
        }
    );
    let fun = |n: usize| {
        module(
            vec![],
            vec![func(
                "f",
                vec![NONE; n],
                vec![],
                unit(),
                1,
                vec![ret_unit()],
            )],
        )
    };
    assert_eq!(ok(&fun(16)), 0);
    assert_eq!(
        err(&fun(17)),
        VerifyError::TooManyTypeParams { what: "function" }
    );
}

#[test]
fn l2_arity_and_scope_errors() {
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let sig = |t: TypeExpr| {
        module(
            vec![boxd.clone()],
            vec![func("f", vec![], vec![t], unit(), 1, vec![ret_unit()])],
        )
    };
    assert_eq!(
        err(&sig(app(0, vec![int(), int()]))),
        VerifyError::TypeArityMismatch {
            what: "application arity != base parameter count"
        }
    );
    assert_eq!(
        err(&sig(p(0))),
        VerifyError::TypeArityMismatch {
            what: "type parameter index out of its enclosing scope"
        }
    );
    assert_eq!(
        err(&sig(app(7, vec![]))),
        VerifyError::TypeArityMismatch {
            what: "type application base out of range"
        }
    );
}

/// `f(a: Box<Int>, b: Box<Bool>, c: Box<Float>) -> Unit` — three generated instances.
fn three_instances() -> BytecodeModule {
    module(
        vec![rec("Box", vec![NONE], vec![p(0)])],
        vec![func(
            "f",
            vec![],
            vec![
                app(0, vec![int()]),
                app(0, vec![boolean()]),
                app(0, vec![float()]),
            ],
            unit(),
            3,
            vec![ret_unit()],
        )],
    )
}

#[test]
fn l3_frozen_universe_boundary() {
    let m = three_instances();
    assert_eq!(
        run(&m, &limits_with(|l| l.max_distinct_instantiations = 3)).0,
        Ok(3)
    );
    assert_eq!(
        run(&m, &limits_with(|l| l.max_distinct_instantiations = 2)).0,
        Err(VerifyError::InstantiationBudget)
    );
}

/// `g0<T>()` … `g{n}<T>()`, each `g_i` calling `g_{i+1}::<Box<T>>()`; `main` calls `g0::<Int>()`. The
/// closure instantiates every `g_i` once and generates `Box^j<Int>` for j = 1..=n (depth j). The chain has
/// no cycle, so the growth check accepts it.
fn deepening_chain(n: u32) -> BytecodeModule {
    let mut funcs = Vec::new();
    for i in 0..=n {
        let code = if i < n {
            vec![call(i + 1, 0, 0, 0, vec![app(0, vec![p(0)])]), ret_unit()]
        } else {
            vec![ret_unit()]
        };
        funcs.push(func(&format!("g{i}"), vec![NONE], vec![], unit(), 1, code));
    }
    funcs.push(func(
        "main",
        vec![],
        vec![],
        unit(),
        1,
        vec![call(0, 0, 0, 0, vec![int()]), ret_unit()],
    ));
    module(vec![rec("Box", vec![NONE], vec![p(0)])], funcs)
}

#[test]
fn l4_generated_instance_depth_boundary() {
    // Box^32<Int> has depth 32 (accepted); Box^33<Int> exceeds L4.
    assert_eq!(ok(&deepening_chain(32)), 32);
    assert_eq!(err(&deepening_chain(33)), VerifyError::InstantiationTooDeep);
}

#[test]
fn l4_serialized_depth_boundary() {
    // A signature with 32 nested applications is accepted; 33 exceed L4 (decode convention).
    let nest = |n: usize| {
        let mut t = int();
        for _ in 0..n {
            t = app(0, vec![t]);
        }
        module(
            vec![rec("Box", vec![NONE], vec![p(0)])],
            vec![func("f", vec![], vec![t], unit(), 1, vec![ret_unit()])],
        )
    };
    assert_eq!(ok(&nest(32)), 32);
    assert_eq!(err(&nest(33)), VerifyError::InstantiationTooDeep);
}

#[test]
fn l5_counts_serialized_plus_generated_nodes_exactly() {
    // Box<T>{v: T}: slot `T` = 1 node. f(x: Box<Int>) -> Unit: Box<Int> = 2 nodes, Unit = 1 → S = 4.
    // The closure creates Box<Int>: 1 application + 1 primitive argument → G = 2. Total 6.
    let one = module(
        vec![rec("Box", vec![NONE], vec![p(0)])],
        vec![func(
            "f",
            vec![],
            vec![app(0, vec![int()])],
            unit(),
            1,
            vec![ret_unit()],
        )],
    );
    let (r, st) = run(&one, &VerifyLimits::default());
    assert_eq!((r, st.l5), (Ok(1), 6));
    assert_eq!(
        run(&one, &limits_with(|l| l.max_type_expr_nodes = 6)).0,
        Ok(1)
    );
    assert_eq!(
        run(&one, &limits_with(|l| l.max_type_expr_nodes = 5)).0,
        Err(VerifyError::TypeExprBudget)
    );
    // A second function naming Box<Int> adds its 3 serialized nodes; re-reaching Box<Int> is an interning
    // hit and creates nothing: 6 + 3 = 9 (not 11).
    let mut two = one.clone();
    two.functions.push(func(
        "g",
        vec![],
        vec![app(0, vec![int()])],
        unit(),
        1,
        vec![ret_unit()],
    ));
    assert_eq!(run(&two, &VerifyLimits::default()).1.l5, 9);
}

#[test]
fn l5_counts_symbolic_arena_nodes_once() {
    // get<T>(b: Box<T>) -> T { r1 := b.v; r2 := b.v; return r1 }: S = slot 1 + Box<T> 2 + T 1 = 4. The
    // function's arena creates Box<T> once: 1 application + 1 parameter argument → 2. The repeated field
    // read is a memo hit. Total 6.
    let m = module(
        vec![rec("Box", vec![NONE], vec![p(0)])],
        vec![func(
            "get",
            vec![NONE],
            vec![app(0, vec![p(0)])],
            p(0),
            3,
            vec![
                Instr::GetField {
                    dst: Reg(1),
                    src: Reg(0),
                    field_idx: 0,
                },
                Instr::GetField {
                    dst: Reg(2),
                    src: Reg(0),
                    field_idx: 0,
                },
                ret(1),
            ],
        )],
    );
    assert_eq!(run(&m, &VerifyLimits::default()).1.l5, 6);
}

/// `n_calls` non-generic call sites `main` makes to `f<T>(…)` with the given type arguments.
fn instantiations(targs: Vec<TypeExpr>) -> BytecodeModule {
    let f = func("f", vec![NONE], vec![], unit(), 1, vec![ret_unit()]);
    let mut code: Vec<Instr> = targs
        .into_iter()
        .map(|t| call(0, 0, 0, 0, vec![t]))
        .collect();
    code.push(ret_unit());
    module(
        vec![],
        vec![f, func("main", vec![], vec![], unit(), 1, code)],
    )
}

#[test]
fn l6_generic_instantiations_boundary_and_deduplication() {
    // f::<Int>, f::<Bool>, f::<Int> (duplicate), f::<Float> → 3 distinct concrete instantiations.
    let m = instantiations(vec![int(), boolean(), int(), float()]);
    assert_eq!(
        run(&m, &limits_with(|l| l.max_function_instantiations = 3)).0,
        Ok(0)
    );
    assert_eq!(
        run(&m, &limits_with(|l| l.max_function_instantiations = 2)).0,
        Err(VerifyError::FunctionInstantiationBudget)
    );
}

#[test]
fn l6_single_call_site_generating_many_instantiations() {
    // The deepening chain instantiates g0..g10 once each (11 distinct (FuncIdx, args)).
    let m = deepening_chain(10);
    assert_eq!(
        run(&m, &limits_with(|l| l.max_function_instantiations = 11)).0,
        Ok(10)
    );
    assert_eq!(
        run(&m, &limits_with(|l| l.max_function_instantiations = 10)).0,
        Err(VerifyError::FunctionInstantiationBudget)
    );
}

#[test]
fn l6_non_generic_functions_do_not_consume_the_budget() {
    // 5 000 non-generic functions (well over the 4 096 default), each also calling f::<Int>: accepted,
    // with exactly one generic instantiation. Mixed traversal + generic calls from non-generic code.
    let mut funcs = vec![func("f", vec![NONE], vec![], unit(), 1, vec![ret_unit()])];
    for i in 0..5_000 {
        funcs.push(func(
            &format!("n{i}"),
            vec![],
            vec![],
            unit(),
            1,
            vec![call(0, 0, 0, 0, vec![int()]), ret_unit()],
        ));
    }
    let m = module(vec![], funcs);
    assert_eq!(run(&m, &VerifyLimits::default()).0, Ok(0));
    assert_eq!(
        run(&m, &limits_with(|l| l.max_function_instantiations = 1)).0,
        Ok(0)
    );
    assert_eq!(
        run(&m, &limits_with(|l| l.max_function_instantiations = 0)).0,
        Err(VerifyError::FunctionInstantiationBudget)
    );
    // Purely non-generic: L6 = 0 still accepts.
    let plain: Vec<FunctionChunk> = (0..5_000)
        .map(|i| {
            func(
                &format!("n{i}"),
                vec![],
                vec![],
                unit(),
                1,
                vec![ret_unit()],
            )
        })
        .collect();
    assert_eq!(
        run(
            &module(vec![], plain),
            &limits_with(|l| l.max_function_instantiations = 0)
        )
        .0,
        Ok(0)
    );
}

#[test]
fn l7_is_one_aggregate_budget_with_an_exact_boundary() {
    // Box<T>{v: T}; f(x: Box<Int>) -> Unit { return }. Hand count (L7 units):
    //   growth: 1 vertex (Box.T) + scan of Box's slot `T` (1 node); no edges, no relaxations      =  2
    //   closure: R3 is_closed(Box<Int>) 2 + subst 2 → Box<Int>, whose interning attempt charges
    //            1 + 1 (one argument; a miss); pop f 1 + subst Box<Int> 2 with its interning attempt
    //            1 + 1 (a hit, never free) + subst Unit 1; pop Box<Int> 1 + subst slot `T` 1          = 14
    //   universe: Box<Int>.v resolve 1; f's concrete signature: Box<Int> 2 + Unit 1                  =  4
    // Total 20. (v5: every interning attempt of a generated entry charges `1 + n` before hashing.)
    let m = module(
        vec![rec("Box", vec![NONE], vec![p(0)])],
        vec![func(
            "f",
            vec![],
            vec![app(0, vec![int()])],
            unit(),
            1,
            vec![ret_unit()],
        )],
    );
    let (r, st) = run(&m, &VerifyLimits::default());
    assert_eq!(r, Ok(1));
    assert_eq!(st.l7_after_growth, 2);
    assert_eq!(st.l7_after_closure - st.l7_after_growth, 14);
    assert_eq!(st.l7, 20);
    assert_eq!(
        run(&m, &limits_with(|l| l.max_substitution_work = 20)).0,
        Ok(1)
    );
    assert_eq!(
        run(&m, &limits_with(|l| l.max_substitution_work = 19)).0,
        Err(VerifyError::SubstitutionBudget)
    );
    // Combined-phase exhaustion: with L7 = 14, growth (2) and closure (14) each fit, but not their sum
    // with the later phases — a single aggregate counter must reject.
    assert_eq!(
        run(&m, &limits_with(|l| l.max_substitution_work = 14)).0,
        Err(VerifyError::SubstitutionBudget)
    );
}

#[test]
fn l7_growth_and_closure_share_the_counter() {
    // The growth analysis alone needs far more than half of the budget here, and so does the closure: with
    // separate allowances both would pass; with one aggregate counter the module is rejected.
    let m = deepening_chain(30);
    let (r, st) = run(&m, &VerifyLimits::default());
    assert_eq!(r, Ok(30));
    let growth = st.l7_after_growth;
    let closure = st.l7_after_closure - st.l7_after_growth;
    let cap = growth.max(closure);
    assert!(cap < growth + closure);
    assert_eq!(
        run(&m, &limits_with(|l| l.max_substitution_work = cap)).0,
        Err(VerifyError::SubstitutionBudget)
    );
}

#[test]
fn l10_counts_serialized_plus_generated_bytes_exactly() {
    // Box<T>{v: T}: Param 3. f(x: Box<Int>) -> Unit: App 7 + Int 1 + Unit 1 = 9. Generated Box<Int>:
    // kind+base+count 7 + one primitive 1 = 8 (v5: one byte more than v4, the closed-entry kind byte).
    // Total 20.
    let m = module(
        vec![rec("Box", vec![NONE], vec![p(0)])],
        vec![func(
            "f",
            vec![],
            vec![app(0, vec![int()])],
            unit(),
            1,
            vec![ret_unit()],
        )],
    );
    assert_eq!(run(&m, &VerifyLimits::default()).1.l10, 20);
    assert_eq!(
        run(&m, &limits_with(|l| l.max_generic_metadata_bytes = 20)).0,
        Ok(1)
    );
    assert_eq!(
        run(&m, &limits_with(|l| l.max_generic_metadata_bytes = 19)).0,
        Err(VerifyError::MetadataBudget)
    );
}

#[test]
fn rejected_modules_produce_no_witness_and_other_budget_errors_stay_controlled() {
    // A budget failure in one phase is reported as that phase's specific error, before any later phase.
    let m = deepening_chain(30);
    assert_eq!(
        run(&m, &limits_with(|l| l.max_distinct_instantiations = 5)).0,
        Err(VerifyError::InstantiationBudget)
    );
    assert_eq!(
        run(&m, &limits_with(|l| l.max_type_expr_nodes = 20)).0,
        Err(VerifyError::TypeExprBudget)
    );
    let reg = natives();
    assert!(verify(&crate::test_imported(&m, &reg), &reg).is_ok());
}

#[test]
fn unsupported_depth_configuration_is_rejected_before_any_verification_work() {
    // The supported maximum configured L4 is accepted; one above it, and u32::MAX, are a configuration
    // error reported before any analysis — even for a module that would otherwise fail verification
    // (an empty function), so no work runs first. Never clamped.
    let max = crate::MAX_SUPPORTED_INSTANTIATION_DEPTH;
    let good = module(
        vec![],
        vec![func("main", vec![], vec![], unit(), 1, vec![ret_unit()])],
    );
    let bad = module(
        vec![],
        vec![func("main", vec![], vec![], unit(), 1, vec![])],
    );
    assert!(
        run(&good, &limits_with(|l| l.max_instantiation_depth = max))
            .0
            .is_ok()
    );
    assert_eq!(
        run(&bad, &limits_with(|l| l.max_instantiation_depth = max))
            .0
            .unwrap_err(),
        VerifyError::EmptyFunctionCode { func: 0 }
    );
    for configured in [max + 1, u32::MAX] {
        let expected = VerifyError::UnsupportedLimit {
            what: "max_instantiation_depth",
            configured: u64::from(configured),
            supported_max: u64::from(max),
        };
        for m in [&good, &bad] {
            let (r, stats) = run(m, &limits_with(|l| l.max_instantiation_depth = configured));
            assert_eq!(r.unwrap_err(), expected);
            assert_eq!(stats, PhaseStats::default(), "no budget was consumed");
        }
    }
}

#[test]
fn l3_is_bounded_before_the_rest_of_the_structural_prepass() {
    // Three serialized entries that apply a definition, with L3 = 2, and that definition also declares 17
    // type parameters (over L1 = 16). The serialized L3 count is checked first, so the module is rejected
    // for L3 before any per-definition work; without that early bound the L1 error would surface instead.
    let def = rec("Wide", vec![NONE; 17], vec![]);
    let mut m = module(
        vec![def],
        vec![func("main", vec![], vec![], unit(), 1, vec![ret_unit()])],
    );
    m.closed = ((0..3)
        .map(|_| InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Int)],
        })
        .collect::<Vec<InstanceEntry>>())
    .into_iter()
    .map(crate::ClosedEntry::from)
    .collect::<Vec<_>>();
    let l3 = |n: u32| limits_with(|l| l.max_distinct_instantiations = n);
    assert_eq!(
        run(&m, &l3(2)).0.unwrap_err(),
        VerifyError::InstantiationBudget
    );
    assert_eq!(
        run(&m, &l3(3)).0.unwrap_err(),
        VerifyError::TooManyTypeParams {
            what: "type definition"
        }
    );
}

// ---- Acceptance matrix (A–E) cases not covered elsewhere -----------------------------------------

/// `Pair<A,B>{a: A, b: B}` (0), `Opt<T>{None | Some(T)}` (1); serialized `Opt<Bool>` (id 0) and the nested
/// `Pair<Int, Opt<Bool>>` (id 1); `main` calls `id::<Int>`, `equals::<Int>` (`T: Equatable`, `ValueEq`),
/// `wrap::<Int>` (open `Opt<T>` construction from a populated open table) and `less::<Int>` (`T:
/// Comparable`, `ValueCmp`) — every call carries type arguments.
fn k0(r: u32) -> Instr {
    Instr::LoadConst {
        dst: Reg(r),
        k: ConstIdx(0),
    }
}

fn acceptance_module() -> BytecodeModule {
    let pair = rec("Pair", vec![NONE, NONE], vec![p(0), p(1)]);
    let opt = enm("Opt", vec![NONE], vec![vec![], vec![p(0)]]);
    let mut m = module(
        vec![pair, opt],
        vec![
            func(
                "main",
                vec![],
                vec![],
                unit(),
                6,
                vec![
                    // v7: every call's argument window (base r0) is invalidated by the call, so the arguments are
                    // reloaded before each call (as the compiler evaluates them into the window per call).
                    k0(0),
                    k0(1),
                    call(1, 0, 1, 2, vec![int()]),
                    k0(0),
                    k0(1),
                    call(2, 0, 2, 3, vec![int()]),
                    k0(0),
                    call(3, 0, 1, 4, vec![int()]),
                    k0(0),
                    k0(1),
                    call(4, 0, 2, 5, vec![int()]),
                    ret_unit(),
                ],
            ),
            func("id", vec![NONE], vec![p(0)], p(0), 1, vec![ret(0)]),
            func(
                "equals",
                vec![EQ],
                vec![p(0), p(0)],
                boolean(),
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
            ),
            {
                let mut f = func(
                    "wrap",
                    vec![NONE],
                    vec![p(0)],
                    app(1, vec![p(0)]),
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
                f.type_exprs = vec![app(1, vec![p(0)])];
                f
            },
            func(
                "less",
                vec![CMP],
                vec![p(0), p(0)],
                boolean(),
                3,
                vec![
                    Instr::ValueCmp {
                        op: CmpOp::Lt,
                        dst: Reg(2),
                        a: Reg(0),
                        b: Reg(1),
                    },
                    ret(2),
                ],
            ),
        ],
    );
    m.consts.intern(crate::Const::Int(1));
    m.closed = (vec![
        InstanceEntry {
            base: 1,
            args: vec![ClosedArg::Prim(PrimTy::Bool)],
        },
        InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Int), ClosedArg::Ref(0)],
        },
    ])
    .into_iter()
    .map(crate::ClosedEntry::from)
    .collect::<Vec<_>>();
    m
}

#[test]
fn acceptance_generic_shapes_round_trip_byte_exact_and_verify() {
    // (A) encode → decode → verify, and the decoded module re-encodes to the same bytes.
    let m = acceptance_module();
    let r = run(&m, &VerifyLimits::default()).0;
    assert!(r.is_ok(), "{:?}", r.err());
    let bytes = crate::encode(&m).unwrap();
    let decoded = crate::decode(&bytes).unwrap();
    assert_eq!(crate::encode(&decoded).unwrap(), bytes);
    assert!(run(&decoded, &VerifyLimits::default()).0.is_ok());
}

#[test]
fn acceptance_every_truncation_of_a_generic_module_is_a_controlled_error() {
    // (B) every proper prefix — so every cut inside or between the type-definition, instance, function,
    // signature, open-table and code sections — is a decode error, never a module and never a panic.
    let bytes = crate::encode(&acceptance_module()).unwrap();
    for cut in 0..bytes.len() {
        assert!(
            crate::decode(&bytes[..cut]).is_err(),
            "prefix of {cut} bytes decoded"
        );
    }
}

#[test]
fn acceptance_reserved_type_expression_tags_are_rejected() {
    // (C) a TypeExpr tag outside the defined set (`0x05`, `0x08`, `0x10..=0xFF`; `0x09` is the v5 function
    // type, `0x0A` the v6 `Error` leaf, `0x0B` the v6 handle leaf, `0x0C..=0x0F` the v8 collection types) is
    // `UnknownTypeExprTag`. The tag is located by encoding a parameter type of Int against one of Bool
    // (they differ in exactly that byte).
    let sig = |t: TypeExpr| {
        crate::encode(&module(
            vec![],
            vec![func("f", vec![], vec![t], unit(), 1, vec![ret_unit()])],
        ))
        .unwrap()
    };
    let (a, b) = (sig(int()), sig(boolean()));
    let diffs: Vec<usize> = (0..a.len()).filter(|&i| a[i] != b[i]).collect();
    assert_eq!(diffs.len(), 1);
    // `0x10` is the v13 opaque value leaf (followed by its `u16` id), so the first reserved tag above it is `0x11`.
    for tag in [0x05u8, 0x08, 0x11, 0x7f, 0xff] {
        let mut x = a.clone();
        x[diffs[0]] = tag;
        assert_eq!(
            crate::decode(&x).unwrap_err(),
            crate::DecodeError::UnknownTypeExprTag { value: tag }
        );
    }
    // `0x0A` is the v6 `Error` leaf: the same one-byte mutation decodes to an `Error` parameter.
    let mut x = a.clone();
    x[diffs[0]] = 0x0a;
    let back = crate::decode(&x).expect("0x0A is the Error leaf");
    assert_eq!(
        back.functions[0].params_ty,
        vec![TypeExpr::Prim(PrimTy::Error)]
    );
    // `0x0B` is the v6 handle leaf: it is followed by a `u16` handle-type id and round-trips exactly.
    let h = sig(TypeExpr::Prim(PrimTy::Handle(0x0102)));
    assert_eq!(h[diffs[0]], 0x0b);
    assert_eq!(&h[diffs[0] + 1..diffs[0] + 3], &[0x02, 0x01]);
    assert_eq!(
        crate::decode(&h).unwrap().functions[0].params_ty,
        vec![TypeExpr::Prim(PrimTy::Handle(0x0102))]
    );
    // `0x09` is a defined tag now: in that position it starts a function type, so the same mutation is no
    // longer an unknown tag (here the bytes that follow are not a well-formed function type).
    let mut x = a.clone();
    x[diffs[0]] = 0x09;
    assert_ne!(
        crate::decode(&x).unwrap_err(),
        crate::DecodeError::UnknownTypeExprTag { value: 0x09 }
    );
}

#[test]
fn acceptance_parameter_scope_is_checked_in_every_position() {
    // (C) Param(k) with k ≥ the enclosing arity, in a definition slot, an open table and a call's type
    // arguments (the signature case is in `l2_arity_and_scope_errors`).
    let scope = VerifyError::TypeArityMismatch {
        what: "type parameter index out of its enclosing scope",
    };
    let main = || func("main", vec![], vec![], unit(), 1, vec![ret_unit()]);
    let slot = module(vec![rec("Bad", vec![NONE], vec![p(1)])], vec![main()]);
    assert_eq!(err(&slot), scope);
    let mut g = func("g", vec![NONE], vec![p(0)], unit(), 1, vec![ret_unit()]);
    g.type_exprs = vec![app(0, vec![p(1)])];
    let table = module(vec![rec("Box", vec![NONE], vec![p(0)])], vec![main(), g]);
    assert_eq!(err(&table), scope);
    let caller = func(
        "main",
        vec![],
        vec![],
        unit(),
        2,
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(0),
            },
            call(1, 0, 1, 1, vec![p(0)]),
            ret_unit(),
        ],
    );
    let mut targs = module(
        vec![],
        vec![
            caller,
            func("id", vec![NONE], vec![p(0)], p(0), 1, vec![ret(0)]),
        ],
    );
    targs.consts.intern(crate::Const::Int(1));
    assert_eq!(err(&targs), scope);
}

#[test]
fn acceptance_open_type_reference_out_of_range_is_rejected() {
    // (C) an open construction naming an entry past the function's open table: the decoder rejects the
    // bytes at reference resolution; the verifier rejects the same module built in memory.
    let mut h = func(
        "h",
        vec![NONE],
        vec![p(0)],
        unit(),
        2,
        vec![
            Instr::NewRecord {
                dst: Reg(1),
                ty: TypeRef::Open(3),
                field_regs: vec![Reg(0)],
            },
            ret_unit(),
        ],
    );
    h.type_exprs = vec![app(0, vec![p(0)])];
    let m = module(
        vec![rec("Box", vec![NONE], vec![p(0)])],
        vec![func("main", vec![], vec![], unit(), 1, vec![ret_unit()]), h],
    );
    assert_eq!(
        crate::decode(&crate::encode(&m).unwrap()).err(),
        Some(crate::DecodeError::IndexOutOfRange {
            what: "open type expr"
        })
    );
    assert_eq!(
        err(&m),
        VerifyError::CompositeContract {
            func: 1,
            pc: 0,
            what: "open-TypeExpr index out of range"
        }
    );
}

#[test]
fn acceptance_forward_type_definition_references_resolve_after_the_section() {
    // (C2) definition 0 refers to definition 1 (declared later): decoded and verified. The same reference
    // to a non-existent definition decodes (resolution is a later stage) and is rejected by verification,
    // before any execution.
    let holder = |base: u32| {
        module(
            vec![
                rec("Holder", vec![], vec![app(base, vec![int()])]),
                rec("Box", vec![NONE], vec![p(0)]),
            ],
            vec![func("main", vec![], vec![], unit(), 1, vec![ret_unit()])],
        )
    };
    let ok = crate::decode(&crate::encode(&holder(1)).unwrap()).unwrap();
    assert!(run(&ok, &VerifyLimits::default()).0.is_ok());
    let bad = crate::decode(&crate::encode(&holder(5)).unwrap()).unwrap();
    assert_eq!(
        err(&bad),
        VerifyError::TypeArityMismatch {
            what: "type application base out of range"
        }
    );
}

#[test]
fn acceptance_non_expanding_mutual_recursion_is_accepted() {
    // (E) a<T> calls b::<T>; b<U> calls a::<U>: a weight-0 cycle, accepted (only positive-weight cycles
    // are expanding).
    let mut m = module(
        vec![],
        vec![
            func(
                "main",
                vec![],
                vec![],
                unit(),
                2,
                vec![
                    Instr::LoadConst {
                        dst: Reg(0),
                        k: ConstIdx(0),
                    },
                    call(1, 0, 1, 1, vec![int()]),
                    ret_unit(),
                ],
            ),
            func(
                "a",
                vec![NONE],
                vec![p(0)],
                unit(),
                2,
                vec![call(2, 0, 1, 1, vec![p(0)]), ret_unit()],
            ),
            func(
                "b",
                vec![NONE],
                vec![p(0)],
                unit(),
                2,
                vec![call(1, 0, 1, 1, vec![p(0)]), ret_unit()],
            ),
        ],
    );
    m.consts.intern(crate::Const::Int(1));
    assert!(run(&m, &VerifyLimits::default()).0.is_ok());
}

#[test]
fn acceptance_signature_introduced_composite_joins_the_closure_through_the_instantiation() {
    // (D2 d) `mk<T>() -> Box<T>` never constructs a value: its body is an infinite loop, which the verifier
    // accepts (it does not prove termination). `main` calls `mk::<Int>()`. No other closure root introduces
    // `Box<Int>`: no serialized instance (R1), no closed definition slot (R2), only `Unit` non-generic
    // signatures (R3), no construction (R4), a primitive type argument and no open table. The closure rules
    // visit the substituted signature of every reached function instantiation, so `Box<Int>` must be in
    // the frozen universe — and it can only have come from `mk<Int>`'s substituted return type.
    let m = module(
        vec![rec("Box", vec![NONE], vec![p(0)])],
        vec![
            func(
                "main",
                vec![],
                vec![],
                unit(),
                1,
                vec![call(1, 0, 0, 0, vec![int()]), ret_unit()],
            ),
            func(
                "mk",
                vec![NONE],
                vec![],
                app(0, vec![p(0)]),
                1,
                vec![Instr::Jump {
                    target: CodeOffset(0),
                }],
            ),
        ],
    );
    assert!(m.closed.is_empty());
    let reg = natives();
    let mut stats = PhaseStats::default();
    let m = crate::test_imported(&m, &reg);
    let v =
        verify_impl(&m, &reg, &VerifyLimits::default(), &mut stats).expect("the module verifies");
    // The only generated entry is `Box<Int>`, from `mk<Int>`'s substituted return type. (No function value is
    // made and no body uses `LoadSelf`, so no signature identity is interned.)
    assert_eq!(
        v.frozen_instances(),
        &[crate::ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Prim(PrimTy::Int)],
        })][..]
    );
    assert_eq!(v.generated_instances(), 1);
}

// ---- Closure, join and arena-depth cases isolated by dedicated tests -------------------------------

fn box_n(n: usize, inner: TypeExpr) -> TypeExpr {
    (0..n).fold(inner, |t, _| app(0, vec![t]))
}

#[test]
fn nested_argument_of_a_phantom_parameter_joins_the_closure() {
    // Box<T>{v: T}; Wrapper<T>{b: Box<T>}; Tag<T>{x: Int} with T unused. f(x: Tag<Wrapper<Int>>):
    // Wrapper<Int> is reachable only as a nested argument (no slot of Tag substitutes it), so the closure
    // must visit nested arguments to reach it and then its field Box<Int>. Frozen: Tag<…>, Wrapper<Int>,
    // Box<Int> = 3 generated instances.
    let m = module(
        vec![
            rec("Box", vec![NONE], vec![p(0)]),
            rec("Wrapper", vec![NONE], vec![app(0, vec![p(0)])]),
            rec("Tag", vec![NONE], vec![int()]),
        ],
        vec![func(
            "f",
            vec![],
            vec![app(2, vec![app(1, vec![int()])])],
            unit(),
            1,
            vec![ret_unit()],
        )],
    );
    assert_eq!(ok(&m), 3);
}

#[test]
fn generic_caller_passing_a_join_conflict_to_a_concrete_parameter_is_rejected() {
    // Inside f<T>, r2 is Int on one path and Bool on the other; passing it to g(x: Int) is the conflicting
    // join a generic body must reject (it cannot be deferred as a runtime obligation there).
    let g = func("g", vec![], vec![int()], unit(), 1, vec![ret_unit()]);
    let f = func(
        "f",
        vec![NONE],
        vec![p(0), boolean()],
        unit(),
        4,
        vec![
            Instr::JumpIfFalse {
                cond: Reg(1),
                target: CodeOffset(3),
            },
            Instr::LoadConst {
                dst: Reg(2),
                k: ConstIdx(0),
            },
            Instr::Jump {
                target: CodeOffset(4),
            },
            Instr::LoadConst {
                dst: Reg(2),
                k: ConstIdx(1),
            },
            call(0, 2, 1, 3, vec![]),
            ret_unit(),
        ],
    );
    let mut m = module(vec![], vec![g, f]);
    m.consts.intern(crate::Const::Int(1));
    m.consts.intern(crate::Const::Bool(true));
    assert_eq!(
        err(&m),
        VerifyError::OperandTypeMismatch {
            what: "conflicting control-flow join in a generic function body"
        }
    );
}

#[test]
fn closed_call_in_an_uninstantiated_generic_function_is_a_closure_root() {
    // g<U>() -> Box<U> (never returns); f<T>() calls g::<Int>() and is itself never instantiated. The closed
    // call is still a root, so (g, [Int]) is instantiated and its signature contributes Box<Int>.
    let g = func(
        "g",
        vec![NONE],
        vec![],
        app(0, vec![p(0)]),
        1,
        vec![Instr::Jump {
            target: CodeOffset(0),
        }],
    );
    let f = func(
        "f",
        vec![NONE],
        vec![],
        unit(),
        1,
        vec![call(0, 0, 0, 0, vec![int()]), ret_unit()],
    );
    let m = module(vec![rec("Box", vec![NONE], vec![p(0)])], vec![g, f]);
    assert_eq!(ok(&m), 1);
}

#[test]
fn symbolic_application_depth_exact_boundary() {
    // g<U>(x: Box<U>); f<T> calls g::<Box^k<T>> with an argument typed Box^(k+1)<T>. Substituting the type
    // argument into g's parameter builds a symbolic application of depth k + 1 in f's arena: k = 31 (depth
    // 32 = L4) is accepted, k = 32 (depth 33) is InstantiationTooDeep.
    let mk = |k: usize| {
        let g = func(
            "g",
            vec![NONE],
            vec![app(0, vec![p(0)])],
            unit(),
            1,
            vec![ret_unit()],
        );
        let f = func(
            "f",
            vec![NONE],
            vec![box_n((k + 1).min(32), p(0))],
            unit(),
            2,
            vec![call(0, 0, 1, 1, vec![box_n(k, p(0))]), ret_unit()],
        );
        module(vec![rec("Box", vec![NONE], vec![p(0)])], vec![g, f])
    };
    assert_eq!(ok(&mk(31)), 0);
    assert_eq!(err(&mk(32)), VerifyError::InstantiationTooDeep);
}

#[test]
fn non_generic_function_type_table_holds_only_closed_entries() {
    // A function without type parameters may carry a type table of closed entries (used by `CellNew`), also in a
    // module built directly (not decoded). Closed entries verify, used or not — an unused entry is still validated
    // and charged; an entry mentioning a type parameter is rejected, naming the function, before the table is
    // otherwise examined; a closed but malformed entry gets its own error.
    let boxd = rec("Box", vec![NONE], vec![p(0)]);
    let main = func("main", vec![], vec![], unit(), 1, vec![ret_unit()]);
    let f = func("f", vec![], vec![int()], unit(), 1, vec![ret_unit()]);
    assert_eq!(
        ok(&module(vec![boxd.clone()], vec![main.clone(), f.clone()])),
        0
    );
    for table in [vec![app(0, vec![int()])], vec![int()]] {
        let mut g = f.clone();
        g.type_exprs = table;
        assert!(run(
            &module(vec![boxd.clone()], vec![main.clone(), g]),
            &VerifyLimits::default()
        )
        .0
        .is_ok());
    }
    for table in [
        vec![p(0)],
        vec![app(0, vec![p(0)])],
        vec![int(), app(0, vec![p(0)])],
    ] {
        let mut g = f.clone();
        g.type_exprs = table;
        assert_eq!(
            err(&module(vec![boxd.clone()], vec![main.clone(), g])),
            VerifyError::OpenTableInNonGeneric { func: 1 }
        );
    }
    let mut g = f.clone();
    g.type_exprs = vec![app(99, vec![])];
    assert_ne!(
        err(&module(vec![boxd.clone()], vec![main.clone(), g])),
        VerifyError::OpenTableInNonGeneric { func: 1 }
    );
}
