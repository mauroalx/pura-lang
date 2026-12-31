//! The format-v8 bytecode seed corpus for the `decode`, `verify` and `exec` fuzz targets: a fixed list of
//! public conformance programs, compiled with the production pipeline and encoded. Generation is
//! deterministic (the compiler is), so the corpus is reproduced from source instead of being stored as
//! binary files. Shared by the `fuzz_seeds` example (which writes the files) and its integration test.

use std::path::{Path, PathBuf};

/// Conformance programs (relative to the repository root) compiled into the corpus, in output order. The
/// generic runtime programs that compile — the positive ones and the prohibited-growth module (rejected by
/// the verifier) — three non-generic programs, and the
/// function-value programs (function types, closed function-type entries, `MakeFunc`, `CallIndirect`), the closure
/// programs (captures, cells, named self-reference, closures and function values in generic code), and the error and
/// cleanup programs (`Error` values, `defer`, `using` and the exit protocol; those under `conformance/resources/` are
/// compiled against the conformance native catalog).
pub const PROGRAMS: &[&str] = &[
    "conformance/runtime/eq_record.pr",
    "conformance/runtime/factorial.pr",
    "conformance/runtime/fn_cross_feature.pr",
    "conformance/runtime/fn_lexical_resolution.pr",
    "conformance/runtime/fn_postfix_chain.pr",
    "conformance/runtime/fn_value_identity_generic.pr",
    "conformance/runtime/fn_values_and_indirect_calls.pr",
    "conformance/runtime/generic_activation_isolation.pr",
    "conformance/runtime/generic_bounds_ops.pr",
    "conformance/runtime/generic_cross_feature.pr",
    "conformance/runtime/generic_enum_match.pr",
    "conformance/runtime/generic_fn_calls.pr",
    "conformance/runtime/generic_multi_param.pr",
    "conformance/runtime/generic_mutation_inference.pr",
    "conformance/runtime/generic_printable.pr",
    "conformance/runtime/generic_prohibited_growth.pr",
    "conformance/runtime/generic_record_basic.pr",
    "conformance/runtime/match_nested.pr",
    "conformance/runtime/closure_captures_and_escape.pr",
    "conformance/runtime/closure_cells_composites.pr",
    "conformance/runtime/closure_cells_fresh_per_iteration.pr",
    "conformance/runtime/closure_cells_shared.pr",
    "conformance/runtime/closure_identity.pr",
    "conformance/runtime/closure_named_self.pr",
    "conformance/runtime/fn_value_expected_type.pr",
    "conformance/runtime/generic_closures.pr",
    "conformance/runtime/generic_fn_types_and_values.pr",
    "conformance/runtime/prelude_option_result.pr",
    "conformance/runtime/prelude_in_generic_body.pr",
    "conformance/runtime/try_operator.pr",
    "conformance/runtime/try_in_generic_closure.pr",
    "conformance/runtime/try_and_match_in_later_operands.pr",
    "conformance/runtime/prelude_in_unused_generic_slot.pr",
    "conformance/runtime/error_values.pr",
    "conformance/runtime/if_return_without_else.pr",
    "conformance/resources/defer_lifo_and_captures.pr",
    "conformance/resources/defer_generic_and_closures.pr",
    "conformance/resources/using_disposes_at_scope_end.pr",
    "conformance/resources/exit_protocol_errors.pr",
    "conformance/resources/exit_protocol_none_and_loops.pr",
    "conformance/resources/using_in_closures_and_generics.pr",
    "conformance/resources/try_in_borrow_argument.pr",
];

/// The repository root (two levels above this crate).
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .expect("crate lives two levels below the repository root")
        .to_path_buf()
}

/// Seed file name for a program path: `v8_<file stem>.bc`.
pub fn seed_name(program: &str) -> String {
    let stem = Path::new(program)
        .file_stem()
        .and_then(|s| s.to_str())
        .expect("program path has a UTF-8 file stem");
    format!("v8_{stem}.bc")
}

/// Compiles one program to encoded bytecode. The module is named by its file name only, so the bytes do
/// not depend on where the repository is checked out.
pub fn compile_seed(program: &str) -> Result<Vec<u8>, String> {
    let path = repo_root().join(program);
    let src = std::fs::read_to_string(&path).map_err(|e| format!("{program}: {e}"))?;
    let name = Path::new(program)
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| format!("{program}: no file name"))?;
    let (_, parsed) = pura_parser::parse_source(name, &src);
    if parsed.diagnostics.has_errors() {
        return Err(format!("{program}: parse errors"));
    }
    let options = pura_sema::AnalysisOptions {
        conformance_catalog: program.starts_with("conformance/resources/")
            || program.starts_with("fuzz/seeds/exec_programs/"),
    };
    let model = pura_sema::analyze_with_options(
        &parsed.program,
        pura_diagnostics::DEFAULT_DIAGNOSTIC_BUDGET,
        options,
    )
    .model
    .ok_or_else(|| format!("{program}: semantic errors"))?;
    let consts = pura_compile::evaluate_consts(&parsed.program, &model);
    let low = pura_compile::lower_module(&parsed.program, &model, &consts, name);
    if low.diagnostics.has_errors() {
        return Err(format!("{program}: lowering errors"));
    }
    pura_bytecode::encode(&low.module).map_err(|e| format!("{program}: encode: {e:?}"))
}

/// Programs that reach the extension tier of the `exec` target on the conformance catalog with the collection
/// natives (loops over collections, failures inside loops, ownership of collections, step budget inside a stretch).
/// Compiled with the conformance catalog, written as `x_<file stem>.bc`. Each was first produced as an external
/// corrective seed; the generator's output is pinned by the manifest, which changes when the conformance catalog's
/// native indices do (a seed records the indices of the natives it calls).
pub const EXEC_PROGRAMS: &[&str] = &[
    "fuzz/seeds/exec_programs/budget_in_stretch.pr",
    "fuzz/seeds/exec_programs/contained_list.pr",
    "fuzz/seeds/exec_programs/contained_map_set.pr",
    "fuzz/seeds/exec_programs/err_after_work.pr",
    "fuzz/seeds/exec_programs/index_error_in_loop.pr",
    "fuzz/seeds/exec_programs/loop_with_call.pr",
    "fuzz/seeds/exec_programs/missing_key_in_loop.pr",
    "fuzz/seeds/exec_programs/mutation_in_loop.pr",
    "fuzz/seeds/exec_programs/nested_loops.pr",
    "fuzz/seeds/exec_programs/own_list.pr",
    "fuzz/seeds/exec_programs/own_map.pr",
    "fuzz/seeds/exec_programs/probe_ext.pr",
    // Format 11: the compiled map match (`get` / `remove`; `Int`, `Float` and `Bool` values; `Some` first and
    // `None` first; a bound, an unbound and a wildcard arm).
    "fuzz/seeds/exec_programs/map_match.pr",
    // A self-recursive function whose body is a loop: the loop latch runs inside the typed switch window of a
    // recursive call chain.
    "fuzz/seeds/exec_programs/switch_window_latch.pr",
    // Format 13: the integer bit operation (every sub-operation, in a contained loop and in a callee), ending with a
    // shift count out of range.
    "fuzz/seeds/exec_programs/int_bits.pr",
    // Format 13: records with private fields printed (public fields then `..`), nested, generic and in collections.
    "fuzz/seeds/exec_programs/private_print.pr",
    // Format 13: opaque value leaves (the test-only `TestPath`) inside the open type expressions of generic functions:
    // signatures, a type application beside a type parameter, a collection type and an enum payload.
    "fuzz/seeds/exec_programs/opaque_open.pr",
];

/// Seed file name of an [`EXEC_PROGRAMS`] entry: `x_<file stem>.bc`.
pub fn exec_seed_name(program: &str) -> String {
    format!("x_{}", &seed_name(program)[3..])
}

/// The whole corpus, as `(seed file name, bytes)`: the compiled programs in [`PROGRAMS`] order, the extension-tier
/// programs in [`EXEC_PROGRAMS`] order, then the malformed and boundary families ([`malformed`]).
pub fn generate() -> Result<Vec<(String, Vec<u8>)>, String> {
    let mut out: Vec<(String, Vec<u8>)> = PROGRAMS
        .iter()
        .map(|p| Ok((seed_name(p), compile_seed(p)?)))
        .collect::<Result<_, String>>()?;
    for p in EXEC_PROGRAMS {
        out.push((exec_seed_name(p), compile_seed(p)?));
    }
    out.extend(malformed().into_iter().map(|(n, b, _)| (n, b)));
    out.extend(collections().into_iter().map(|(n, b, _)| (n, b)));
    Ok(out)
}

// ---- Malformed and boundary families (hand-constructed modules) ----------------------------------------------------

use pura_bytecode::{
    BytecodeModule, CaptureKind, CaptureSlot, ClosedArg, ClosedEntry, Const, ConstIdx, FuncIdx,
    FuncTypeEntry, FunctionChunk, FunctionKind, InstanceEntry, Instr, NativeIdx, PrimTy, Reg,
    TypeDef, TypeExpr, TypeRef,
};

/// What a malformed or boundary seed must produce: a decoder rejection, a verifier rejection (both named by the
/// error's variant), or acceptance by the decoder with the verifier's verdict left to the test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    Decode(&'static str),
    Verify(&'static str),
    /// Verified, then refused by executable admission with this error variant.
    Run(&'static str),
}

fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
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

fn body(captures: Vec<CaptureSlot>) -> FunctionChunk {
    let mut f = func("body", vec![], unit(), 1, vec![Instr::Return { src: None }]);
    f.kind = FunctionKind::ClosureBody;
    f.captures = captures;
    f
}

fn slot(kind: CaptureKind, ty: TypeExpr) -> CaptureSlot {
    CaptureSlot { kind, ty }
}

fn module(funcs: Vec<FunctionChunk>) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.functions = funcs;
    m.consts.intern(Const::Int(1));
    m
}

fn main_with(code: Vec<Instr>, regs: u32) -> FunctionChunk {
    func("main", vec![], unit(), regs, code)
}

/// Encodes a hand-built seed with the imports (format v13) of the natives and handle types it uses, as the conformance
/// catalog with the collection natives defines them (the catalogs the seeds are verified against agree with it on every
/// index they share). A native index or handle type that catalog does not have is left unimported, so a seed that uses
/// one is still rejected for the reason it was built for (the out-of-range check precedes the import check).
/// The catalog the seeds are built against: the conformance language catalog (the catalog programs compiled for the
/// conformance suite use; its host needs the injected kernels).
pub(crate) const SEED_CATALOG: pura_natives::Catalog = pura_natives::Catalog::language(true);

fn enc(m: &BytecodeModule) -> Vec<u8> {
    use pura_bytecode::{ImportError, Imports};
    let registry = pura_bytecode::NativeRegistry::of_catalog(SEED_CATALOG);
    // The imports are computed on a probe copy from which each use the catalog cannot name is removed.
    let mut probe = m.clone();
    let imports = loop {
        match Imports::required(&probe, &registry) {
            Ok(i) => break i,
            Err(e) => {
                let mut replaced = false;
                for f in &mut probe.functions {
                    for i in &mut f.code {
                        let unknown = match (&e, &*i) {
                            (
                                ImportError::UnknownNative { index },
                                Instr::CallNative { native, .. }
                                | Instr::CallNativeT { native, .. },
                            ) => native.0 == *index,
                            (
                                ImportError::UnknownHandleType { handle },
                                Instr::CleanupPushDispose { ty, .. },
                            ) => ty == handle,
                            _ => false,
                        };
                        if unknown {
                            *i = Instr::Return { src: None };
                            replaced = true;
                        }
                    }
                }
                assert!(replaced, "an import error names a use of the seed: {e}");
            }
        }
    };
    let mut m = m.clone();
    m.imports = imports;
    pura_bytecode::encode(&m).expect("a hand-built seed encodes")
}

/// Encodes `a`, then sets to `value` the single byte where `a` and `b` (which differ in one encoded byte) differ.
fn patched(a: &BytecodeModule, b: &BytecodeModule, value: u8) -> Vec<u8> {
    let (mut x, y) = (enc(a), enc(b));
    assert_eq!(x.len(), y.len());
    let diffs: Vec<usize> = (0..x.len()).filter(|&i| x[i] != y[i]).collect();
    assert_eq!(diffs.len(), 1, "the two modules differ in exactly one byte");
    x[diffs[0]] = value;
    x
}

/// `B₀ = Int`, `Bₖ₊₁ = fn(Bₖ, Bₖ) -> Bₖ`: a serialized tree of `(3^(k+1) − 1) / 2` nodes.
fn b_tree(k: u32) -> TypeExpr {
    let mut t = int();
    for _ in 0..k {
        t = fty(vec![t.clone(), t.clone()], t);
    }
    t
}

/// A module whose serialized type expressions total exactly `65_536 + extra` nodes (the default node budget):
/// `main() -> Unit` (1) and `g(B₉, B₉, F₂₅₄ × 25, Fₙ) -> Unit` with `Fₚ = fn(Int × p) -> Int` (p + 2 nodes), where
/// 2 · 29,524 + 25 · 256 + (n + 2) + 1 + 1 = 65,536 for n = 84.
fn l5_boundary(extra: usize) -> BytecodeModule {
    let wide = |p: usize| fty(vec![int(); p], int());
    let mut params = vec![b_tree(9), b_tree(9)];
    params.extend((0..25).map(|_| wide(254)));
    params.push(wide(84 + extra));
    let n = params.len() as u32;
    let g = func("g", params, unit(), n, vec![Instr::Return { src: None }]);
    module(vec![main_with(vec![Instr::Return { src: None }], 1), g])
}

/// A closed-table DAG of 32 shared function types (`Cₖ₊₁ = fn(Cₖ, Cₖ) -> Cₖ` by reference, depth 32 = the
/// default depth limit): its expansion would exceed every node budget, but shared references are never expanded.
fn shared_closed_dag() -> BytecodeModule {
    let mut m = module(vec![main_with(vec![Instr::Return { src: None }], 1)]);
    m.closed.push(ClosedEntry::Func(FuncTypeEntry {
        params: vec![ClosedArg::Prim(PrimTy::Int)],
        ret: ClosedArg::Prim(PrimTy::Int),
    }));
    for k in 0..31u32 {
        m.closed.push(ClosedEntry::Func(FuncTypeEntry {
            params: vec![ClosedArg::Ref(k), ClosedArg::Ref(k)],
            ret: ClosedArg::Ref(k),
        }));
    }
    m
}

/// The malformed and boundary families of the v8 corpus, with their required outcome.
pub fn malformed() -> Vec<(String, Vec<u8>, Expect)> {
    let ret = Instr::Return { src: None };
    let load = Instr::LoadConst {
        dst: Reg(0),
        k: ConstIdx(0),
    };
    let mut out: Vec<(&str, Vec<u8>, Expect)> = Vec::new();
    // Function kinds and capture slots.
    let plain_f = module(vec![main_with(vec![ret.clone()], 1), body(vec![])]);
    let mut as_plain = plain_f.clone();
    as_plain.functions[1].kind = FunctionKind::Plain;
    out.push((
        "kind_invalid",
        patched(&plain_f, &as_plain, 2),
        Expect::Decode("MalformedFunctionKind"),
    ));
    let mut plain_caps = module(vec![
        main_with(vec![ret.clone()], 1),
        func("f", vec![], unit(), 1, vec![ret.clone()]),
    ]);
    plain_caps.functions[1].captures = vec![slot(CaptureKind::Value, int())];
    out.push((
        "plain_with_captures",
        enc(&plain_caps),
        Expect::Decode("MalformedFunctionKind"),
    ));
    let value_slot = module(vec![
        main_with(vec![ret.clone()], 1),
        body(vec![slot(CaptureKind::Value, int())]),
    ]);
    let mut cell_slot = value_slot.clone();
    cell_slot.functions[1].captures[0].kind = CaptureKind::Cell;
    out.push((
        "capture_slot_kind_invalid",
        patched(&value_slot, &cell_slot, 2),
        Expect::Decode("MalformedCaptureSlot"),
    ));
    // Target restrictions.
    out.push((
        "make_closure_on_plain",
        enc(&module(vec![
            main_with(
                vec![
                    Instr::MakeClosure {
                        dst: Reg(0),
                        func: FuncIdx(1),
                        targs: vec![],
                        caps: vec![],
                    },
                    ret.clone(),
                ],
                1,
            ),
            func("f", vec![], unit(), 1, vec![ret.clone()]),
        ])),
        Expect::Verify("MakeClosureOnPlain"),
    ));
    out.push((
        "direct_call_of_closure_body",
        enc(&module(vec![
            main_with(
                vec![
                    Instr::Call {
                        func: FuncIdx(1),
                        base: Reg(0),
                        argc: 0,
                        dst: Reg(0),
                        targs: vec![],
                    },
                    ret.clone(),
                ],
                1,
            ),
            body(vec![]),
        ])),
        Expect::Verify("DirectCallToClosureBody"),
    ));
    out.push((
        "make_func_on_closure_body",
        enc(&module(vec![
            main_with(
                vec![
                    Instr::MakeFunc {
                        dst: Reg(0),
                        func: FuncIdx(1),
                        targs: vec![],
                    },
                    ret.clone(),
                ],
                1,
            ),
            body(vec![]),
        ])),
        Expect::Verify("MakeFuncOnClosureBody"),
    ));
    out.push((
        "get_capture_outside_closure",
        enc(&module(vec![main_with(
            vec![
                Instr::GetCapture {
                    dst: Reg(0),
                    idx: 0,
                },
                ret.clone(),
            ],
            1,
        )])),
        Expect::Verify("GetCaptureInvalid"),
    ));
    // Cells.
    let mut cell_print = module(vec![main_with(
        vec![
            load.clone(),
            Instr::CellNew {
                dst: Reg(1),
                src: Reg(0),
                ty: TypeRef::Open(0),
            },
            Instr::CallNative {
                native: NativeIdx(0),
                base: Reg(1),
                argc: 1,
                dst: Reg(2),
            },
            ret.clone(),
        ],
        3,
    )]);
    cell_print.functions[0].type_exprs = vec![int()];
    out.push((
        "cell_used_as_value",
        enc(&cell_print),
        Expect::Verify("CellMisuse"),
    ));
    let mut cell_fn = module(vec![
        main_with(
            vec![
                Instr::MakeFunc {
                    dst: Reg(0),
                    func: FuncIdx(1),
                    targs: vec![],
                },
                Instr::CellNew {
                    dst: Reg(1),
                    src: Reg(0),
                    ty: TypeRef::Open(0),
                },
                ret.clone(),
            ],
            2,
        ),
        func(
            "inc",
            vec![int()],
            int(),
            1,
            vec![Instr::Return { src: Some(Reg(0)) }],
        ),
    ]);
    cell_fn.functions[0].type_exprs = vec![fty(vec![int()], int())];
    out.push((
        "cell_of_function_type",
        enc(&cell_fn),
        Expect::Verify("CellNotFunctionFree"),
    ));
    let mut cell_in_value_slot = module(vec![
        main_with(
            vec![
                load.clone(),
                Instr::CellNew {
                    dst: Reg(1),
                    src: Reg(0),
                    ty: TypeRef::Open(0),
                },
                Instr::MakeClosure {
                    dst: Reg(2),
                    func: FuncIdx(1),
                    targs: vec![],
                    caps: vec![Reg(1)],
                },
                ret.clone(),
            ],
            3,
        ),
        body(vec![slot(CaptureKind::Value, int())]),
    ]);
    cell_in_value_slot.functions[0].type_exprs = vec![int()];
    out.push((
        "cell_in_value_slot",
        enc(&cell_in_value_slot),
        Expect::Verify("CellMisuse"),
    ));
    // A cell whose element is a closed instance with a function argument (`Box<fn() -> Int>`), named by the closed table.
    let mut closed_fn_cell = module(vec![
        main_with(
            vec![
                Instr::MakeFunc {
                    dst: Reg(0),
                    func: FuncIdx(1),
                    targs: vec![],
                },
                Instr::NewRecord {
                    dst: Reg(1),
                    ty: TypeRef::Instance(1),
                    field_regs: vec![Reg(0)],
                },
                Instr::CellNew {
                    dst: Reg(2),
                    src: Reg(1),
                    ty: TypeRef::Instance(1),
                },
                ret.clone(),
            ],
            3,
        ),
        func(
            "k",
            vec![],
            int(),
            1,
            vec![load.clone(), Instr::Return { src: Some(Reg(0)) }],
        ),
    ]);
    closed_fn_cell.type_defs = vec![TypeDef::Record {
        name: "Box".into(),
        params: vec![pura_bytecode::CapabilityBits::empty()],
        fields: vec![("v".into(), TypeExpr::Param(0))],
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    }];
    closed_fn_cell.closed = vec![
        ClosedEntry::Func(FuncTypeEntry {
            params: vec![],
            ret: ClosedArg::Prim(PrimTy::Int),
        }),
        ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![ClosedArg::Ref(0)],
        }),
    ];
    out.push((
        "cell_of_closed_instance_with_function",
        enc(&closed_fn_cell),
        Expect::Verify("CellNotFunctionFree"),
    ));
    let mut open_entry = module(vec![main_with(vec![ret.clone()], 1)]);
    open_entry.functions[0].type_exprs = vec![TypeExpr::Param(0)];
    out.push((
        "open_entry_in_non_generic_table",
        enc(&open_entry),
        Expect::Decode("OpenTableInNonGeneric"),
    ));
    // Function-type confusion.
    out.push((
        "call_indirect_on_int",
        enc(&module(vec![main_with(
            vec![
                load.clone(),
                Instr::CallIndirect {
                    base: Reg(1),
                    argc: 0,
                    callee: Reg(0),
                },
                ret.clone(),
            ],
            2,
        )])),
        Expect::Verify("TypeMismatch"),
    ));
    let mut construct_func = module(vec![main_with(
        vec![
            Instr::NewRecord {
                dst: Reg(0),
                ty: TypeRef::Instance(1),
                field_regs: vec![],
            },
            ret.clone(),
        ],
        1,
    )]);
    construct_func.type_defs = vec![TypeDef::Record {
        name: "R".into(),
        params: vec![],
        fields: vec![],
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    }];
    construct_func.closed = vec![
        ClosedEntry::Instance(InstanceEntry {
            base: 0,
            args: vec![],
        }),
        ClosedEntry::Func(FuncTypeEntry {
            params: vec![],
            ret: ClosedArg::Prim(PrimTy::Int),
        }),
    ];
    out.push((
        "construction_names_a_function_type",
        enc(&construct_func),
        Expect::Verify("CompositeContract"),
    ));
    // Function types at the node boundary: an exact tree (accepted by the decoder; the verifier's interning of the
    // closed signature types then exceeds the same budget), one node over (refused at decode), and a shared closed DAG
    // whose expansion is never materialized.
    out.push((
        "l5_tree_at_limit",
        enc(&l5_boundary(0)),
        Expect::Verify("TypeExprBudget"),
    ));
    out.push((
        "l5_tree_over_limit",
        enc(&l5_boundary(1)),
        Expect::Decode("TypeExprBudget"),
    ));
    out.push((
        "shared_closed_function_dag",
        enc(&shared_closed_dag()),
        Expect::Verify("none"),
    ));
    out.extend(v6_families());
    // v7 calling convention: a read of a caller register at or above a call's argument window base after the call is
    // rejected (the callee's window overlapped it); the call's result register and registers below the base are not.
    let callee = func(
        "g",
        vec![int()],
        int(),
        1,
        vec![Instr::Return { src: Some(Reg(0)) }],
    );
    let call = |dst: u32| Instr::Call {
        func: FuncIdx(1),
        base: Reg(1),
        argc: 1,
        dst: Reg(dst),
        targs: vec![],
    };
    let k = |r: u32| Instr::LoadConst {
        dst: Reg(r),
        k: ConstIdx(0),
    };
    let mut after_call = module(vec![
        main_with(
            vec![
                k(0),
                k(1),
                k(2),
                call(0),
                Instr::Return { src: Some(Reg(2)) },
            ],
            3,
        ),
        callee.clone(),
    ]);
    after_call.functions[0].ret_ty = int();
    out.push((
        "read_after_call_window",
        enc(&after_call),
        Expect::Verify("ReadAfterCallWindow"),
    ));
    let mut result_and_below = module(vec![
        main_with(
            vec![k(0), k(1), call(2), Instr::Return { src: Some(Reg(2)) }],
            3,
        ),
        callee,
    ]);
    result_and_below.functions[0].ret_ty = int();
    out.push((
        "call_result_in_window_is_valid",
        enc(&result_and_below),
        Expect::Verify("none"),
    ));
    // Executable admission (application entry): a generic plain `main` and two plain `main` functions verify (the
    // verifier requires no entry point) and are refused before execution.
    let mut generic_main = main_with(vec![ret.clone()], 1);
    generic_main.generic_params = vec![pura_bytecode::CapabilityBits::empty()];
    out.push((
        "entry_generic_main",
        enc(&module(vec![generic_main])),
        Expect::Run("BadEntryPointSignature"),
    ));
    out.push((
        "entry_two_plain_mains",
        enc(&module(vec![
            main_with(vec![ret.clone()], 1),
            main_with(vec![ret.clone()], 1),
        ])),
        Expect::Run("AmbiguousEntryPoint"),
    ));
    // Format 13: an integer bit operation with a sub-operation byte outside `0..=5`, and one with a `Float` operand.
    // (`module` interns `Int(1)` at index 0; a `Float` constant is interned at index 1.)
    let bits = |op: pura_bytecode::IntBitsOp, k: u32| {
        let mut m = module(vec![main_with(
            vec![
                Instr::LoadConst {
                    dst: Reg(0),
                    k: ConstIdx(k),
                },
                Instr::IntBits {
                    op,
                    dst: Reg(1),
                    a: Reg(0),
                    b: Reg(0),
                },
                ret.clone(),
            ],
            2,
        )]);
        m.consts
            .intern(Const::Float(pura_bytecode::FloatBits::from_f64(1.0)));
        m
    };
    out.push((
        "int_bits_op_invalid",
        patched(
            &bits(pura_bytecode::IntBitsOp::And, 0),
            &bits(pura_bytecode::IntBitsOp::Or, 0),
            6,
        ),
        Expect::Decode("BadTag"),
    ));
    out.push((
        "int_bits_float_operand",
        enc(&bits(pura_bytecode::IntBitsOp::Shl, 1)),
        Expect::Verify("TypeMismatch"),
    ));
    // Format 13: a record with private fields (type-definition kind 3, one flags byte per field). A reserved flag bit,
    // and a kind-3 record whose flags mark no field private (not the canonical encoding of any record).
    let flagged = |flags: [bool; 2]| {
        let mut m = module(vec![main_with(vec![ret.clone()], 1)]);
        m.type_defs.push(TypeDef::Record {
            name: "Priv".into(),
            params: vec![],
            fields: vec![("a".into(), int()), ("b".into(), int())],
            visibility: pura_bytecode::FieldVisibility::from_private_flags(flags),
        });
        m
    };
    out.push((
        "record_field_flags_reserved_bit",
        patched(&flagged([true, true]), &flagged([true, false]), 0x02),
        Expect::Decode("BadTag"),
    ));
    // Both flags bytes of the all-private record cleared: each is located against the unmodified encoding.
    let both = enc(&flagged([true, true]));
    let mut no_private = both.clone();
    for other in [flagged([false, true]), flagged([true, false])] {
        let y = enc(&other);
        let at = (0..y.len())
            .find(|&i| both[i] != y[i])
            .expect("the modules differ in one flags byte");
        no_private[at] = 0;
    }
    out.push((
        "record_kind3_without_private_field",
        no_private,
        Expect::Decode("BadTag"),
    ));
    out.into_iter()
        .map(|(n, b, e)| (format!("v8m_{n}.bc"), b, e))
        .collect()
}

/// The intrinsic `Option`/`Result` definitions (format v6).
fn intrinsic_defs() -> Vec<TypeDef> {
    let v = |name: &str, payloads: Vec<TypeExpr>| pura_bytecode::EnumVariant {
        name: name.into(),
        payloads,
    };
    vec![
        TypeDef::Enum {
            name: "Option".into(),
            params: vec![pura_bytecode::CapabilityBits::empty()],
            variants: vec![v("None", vec![]), v("Some", vec![TypeExpr::Param(0)])],
            intrinsic: Some(pura_bytecode::Intrinsic::Option),
        },
        TypeDef::Enum {
            name: "Result".into(),
            params: vec![pura_bytecode::CapabilityBits::empty(); 2],
            variants: vec![
                v("Ok", vec![TypeExpr::Param(0)]),
                v("Err", vec![TypeExpr::Param(1)]),
            ],
            intrinsic: Some(pura_bytecode::Intrinsic::Result),
        },
    ]
}

/// The format-v6 families, verified against the conformance catalog (natives: `test_open` 6, `test_lock` 11; handle
/// types: 0 `TestFile`, 1 `TestLock`): one per module-level v6 verifier rejection.
fn v6_families() -> Vec<(&'static str, Vec<u8>, Expect)> {
    let ret = Instr::Return { src: None };
    let lock = |dst: u32| {
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(1),
            },
            Instr::CallNative {
                native: NativeIdx(11),
                base: Reg(0),
                argc: 1,
                dst: Reg(dst),
            },
        ]
    };
    let with_consts = |funcs: Vec<FunctionChunk>| {
        let mut m = module(funcs);
        m.consts.intern(Const::Str("l".into()));
        m.consts.intern(Const::Bool(true));
        m
    };
    let push = |h: u32, ty: u16| Instr::CleanupPushDispose { handle: Reg(h), ty };
    let run = Instr::CleanupRun {
        dst: Reg(2),
        ctx: None,
    };
    let mut out: Vec<(&'static str, Vec<u8>, Expect)> = Vec::new();
    out.push((
        "cleanup_underflow",
        enc(&with_consts(vec![main_with(
            vec![run.clone(), ret.clone()],
            3,
        )])),
        Expect::Verify("CleanupUnderflow"),
    ));
    let mut pending = lock(1);
    pending.extend([push(1, 1), ret.clone()]);
    out.push((
        "cleanup_pending_at_return",
        enc(&with_consts(vec![main_with(pending, 3)])),
        Expect::Verify("CleanupPendingAtReturn"),
    ));
    let mut mismatch = lock(1);
    mismatch.extend([
        Instr::LoadConst {
            dst: Reg(2),
            k: ConstIdx(2),
        },
        Instr::JumpIfFalse {
            cond: Reg(2),
            target: pura_bytecode::CodeOffset(5),
        },
        push(1, 1),
        ret.clone(),
    ]);
    out.push((
        "cleanup_shape_mismatch",
        enc(&with_consts(vec![main_with(mismatch, 3)])),
        Expect::Verify("CleanupShapeMismatch"),
    ));
    let mut deep = lock(1);
    deep.extend((0..257).map(|_| push(1, 1)));
    deep.extend((0..257).map(|_| run.clone()));
    deep.push(ret.clone());
    out.push((
        "cleanup_depth_over_default",
        enc(&with_consts(vec![main_with(deep, 3)])),
        Expect::Verify("CleanupDepthExceeded"),
    ));
    let mut undeclared = lock(1);
    undeclared.extend([push(1, 9), run.clone(), ret.clone()]);
    out.push((
        "cleanup_undeclared_handle_type",
        enc(&with_consts(vec![main_with(undeclared, 3)])),
        Expect::Verify("CleanupEntryType"),
    ));
    let mut field = with_consts(vec![main_with(vec![ret.clone()], 1)]);
    field.type_defs.push(TypeDef::Record {
        name: "Holder".into(),
        params: vec![],
        fields: vec![("h".into(), TypeExpr::Prim(PrimTy::Handle(1)))],
        visibility: pura_bytecode::FieldVisibility::ALL_PUBLIC,
    });
    out.push((
        "handle_in_record_field",
        enc(&field),
        Expect::Verify("HandleConfinement"),
    ));
    let mut swapped = with_consts(vec![main_with(vec![ret.clone()], 1)]);
    swapped.type_defs = intrinsic_defs();
    if let TypeDef::Enum { variants, .. } = &mut swapped.type_defs[0] {
        variants.swap(0, 1);
    }
    out.push((
        "intrinsic_wrong_shape",
        enc(&swapped),
        Expect::Verify("IntrinsicMalformed"),
    ));
    // `test_open` returns `Result<TestFile, Error>`; the module has the intrinsic definitions but not that instance.
    let mut unresolved = with_consts(vec![main_with(
        vec![
            Instr::LoadConst {
                dst: Reg(0),
                k: ConstIdx(1),
            },
            Instr::CallNative {
                native: NativeIdx(6),
                base: Reg(0),
                argc: 1,
                dst: Reg(1),
            },
            ret,
        ],
        2,
    )]);
    unresolved.type_defs = intrinsic_defs();
    out.push((
        "native_return_unresolved",
        enc(&unresolved),
        Expect::Verify("NativeReturnUnresolved"),
    ));
    out
}

// ---- Format-v8 collection seeds --------------------------------------------------------------------------------------

/// What a collection seed must produce on the conformance catalog extended with the generic collection natives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollExpect {
    /// Verifies and runs to completion.
    Ok,
    /// Verifies, then stops with this controlled error variant.
    RunErr(&'static str),
    /// Rejected by the verifier with this error variant.
    Verify(&'static str),
    /// Rejected by the decoder with this error variant.
    Decode(&'static str),
}

/// Collection seeds (format v8), hand-built because no source program produces collections yet: construction,
/// index reads and writes, iteration in every mode, weak references, the typed generic natives, and the controlled
/// refusals and verifier rejections that the decoder, verifier and execution fuzz targets should start from.
pub fn collections() -> Vec<(String, Vec<u8>, CollExpect)> {
    use pura_bytecode::{CodeOffset, CollCtor, CollEntry, IterMode};
    const PRINT: u32 = 0;
    // Native indices of the conformance catalog extended with the collection natives (appended after its other
    // natives), computed from the catalog.
    const fn conformance_index(n: pura_natives::Native) -> u32 {
        match SEED_CATALOG.index_of(n) {
            Some(i) => i,
            None => panic!("a native of the conformance catalog"),
        }
    }
    const LIST_PUSH: u32 = conformance_index(pura_natives::Native::ListPush);
    const LIST_GET: u32 = conformance_index(pura_natives::Native::ListGet);
    const MAP_INSERT: u32 = conformance_index(pura_natives::Native::MapInsert);
    const SET_FROM: u32 = conformance_index(pura_natives::Native::SetFrom);
    let r = Reg;
    let ret = || Instr::Return { src: None };
    let load = |d: u32, k: u32| Instr::LoadConst {
        dst: Reg(d),
        k: ConstIdx(k),
    };
    let new = |d: u32, ty: u32, reserve: u32| Instr::CollNew {
        dst: Reg(d),
        ty: TypeRef::Instance(ty),
        reserve,
    };
    let extend = |c: u32, b: u32, n: u16| Instr::CollExtend {
        coll: Reg(c),
        base: Reg(b),
        count: n,
    };
    // Format 11: `match r0.get(r<key>)` binding `r2`, continuing at `none` when absent.
    let map_match = |key: u32, val: PrimTy, none: u32| Instr::MapMatch {
        op: pura_bytecode::MapMatchOp::Get,
        map: Reg(0),
        key: Reg(key),
        dst: Some(Reg(2)),
        val,
        none: CodeOffset(none),
    };
    let print = |b: u32, n: u16| Instr::CallNative {
        native: NativeIdx(PRINT),
        base: Reg(b),
        argc: n,
        dst: Reg(31),
    };
    let callt = |n: u32, b: u32, argc: u16, d: u32, ret: TypeRef| Instr::CallNativeT {
        native: NativeIdx(n),
        base: Reg(b),
        argc,
        dst: Reg(d),
        ret,
    };
    // Closed table: 0 Option<Int>, 1 List<Int>, 2 Map<Int, Str>, 3 Set<Int>, 4 Weak<List<Int>>, 5 Option<List<Int>>,
    // 6 Option<Str>; open table of main: 0 Bool, 1 Unit.
    let base = |code: Vec<Instr>| {
        let mut m = BytecodeModule::new();
        m.type_defs = intrinsic_defs();
        let p = ClosedArg::Prim;
        let opt = |a: ClosedArg| {
            ClosedEntry::Instance(InstanceEntry {
                base: 0,
                args: vec![a],
            })
        };
        let coll = |ctor, args| ClosedEntry::Coll(CollEntry { ctor, args });
        m.closed = vec![
            opt(p(PrimTy::Int)),
            coll(CollCtor::List, vec![p(PrimTy::Int)]),
            coll(CollCtor::Map, vec![p(PrimTy::Int), p(PrimTy::Str)]),
            coll(CollCtor::Set, vec![p(PrimTy::Int)]),
            coll(CollCtor::Weak, vec![ClosedArg::Ref(1)]),
            opt(ClosedArg::Ref(1)),
            opt(p(PrimTy::Str)),
        ];
        let mut f = main_with(code, 32);
        f.type_exprs = vec![TypeExpr::Prim(PrimTy::Bool), TypeExpr::Prim(PrimTy::Unit)];
        m.functions = vec![f];
        for c in [
            Const::Int(1),
            Const::Int(2),
            Const::Int(0),
            Const::Str("a".into()),
            Const::Int(-1),
        ] {
            m.consts.intern(c);
        }
        m
    };
    let out: Vec<(&str, BytecodeModule, CollExpect)> = vec![
        // A list literal, then an index write one past the end: the controlled `IndexOutOfBounds`.
        (
            "list_index_write_out_of_range",
            base(vec![
                new(0, 1, 2),
                load(1, 0),
                load(2, 1),
                extend(0, 1, 2),
                Instr::IndexSet {
                    coll: r(0),
                    key: r(2), // index 2 of a 2-element list
                    src: r(1),
                },
                ret(),
            ]),
            CollExpect::RunErr("IndexOutOfBounds"),
        ),
        (
            "list_enumerate_and_upgrade",
            base(vec![
                new(0, 1, 2),
                load(1, 0),
                load(2, 1),
                extend(0, 1, 2),
                Instr::IterInit {
                    state: r(3),
                    coll: r(0),
                    mode: IterMode::Enumerate,
                }, // 4
                Instr::IterNext {
                    state: r(3),
                    dst: r(6),
                    dst2: Some(r(7)),
                    exit: CodeOffset(8),
                }, // 5
                print(6, 2), // 6
                Instr::Jump {
                    target: CodeOffset(5),
                }, // 7
                Instr::MakeWeak {
                    dst: r(8),
                    src: r(0),
                }, // 8
                Instr::Upgrade {
                    dst: r(9),
                    src: r(8),
                    ty: TypeRef::Instance(5),
                },
                Instr::Len {
                    dst: r(10),
                    coll: r(0),
                },
                print(10, 1),
                ret(),
            ]),
            CollExpect::Ok,
        ),
        // A map literal with a repeated key, iterated over entries, read, then an absent key read.
        (
            "map_literal_entries_and_missing_key",
            base(vec![
                new(0, 2, 2),
                load(1, 0),
                load(2, 3),
                load(3, 0),
                load(4, 3),
                extend(0, 1, 2),
                Instr::IterInit {
                    state: r(5),
                    coll: r(0),
                    mode: IterMode::Entries,
                }, // 6
                Instr::IterNext {
                    state: r(5),
                    dst: r(8),
                    dst2: Some(r(9)),
                    exit: CodeOffset(10),
                }, // 7
                print(8, 2), // 8
                Instr::Jump {
                    target: CodeOffset(7),
                }, // 9
                load(10, 1), // 10
                Instr::IndexGet {
                    dst: r(11),
                    coll: r(0),
                    key: r(10),
                },
                ret(),
            ]),
            CollExpect::RunErr("KeyNotFound"),
        ),
        // A set literal iterated while it grows: invalidated at the next step.
        (
            "set_modified_during_iteration",
            base(vec![
                new(0, 3, 2),
                load(1, 0),
                extend(0, 1, 1),
                Instr::IterInit {
                    state: r(2),
                    coll: r(0),
                    mode: IterMode::Elements,
                }, // 3
                Instr::IterNext {
                    state: r(2),
                    dst: r(5),
                    dst2: None,
                    exit: CodeOffset(8),
                }, // 4
                load(6, 1),
                extend(0, 6, 1),
                Instr::Jump {
                    target: CodeOffset(4),
                }, // 7
                ret(), // 8
            ]),
            CollExpect::RunErr("CollectionModifiedDuringIteration"),
        ),
        // The typed generic natives: push (growth), get (None), Map.insert, Set.from, equality and printing.
        (
            "generic_natives_and_equality",
            base(vec![
                new(0, 1, 0),
                Instr::Move {
                    dst: r(1),
                    src: r(0),
                },
                load(2, 0),
                callt(LIST_PUSH, 1, 2, 3, TypeRef::Open(1)),
                Instr::Move {
                    dst: r(1),
                    src: r(0),
                },
                load(2, 1),
                callt(LIST_PUSH, 1, 2, 3, TypeRef::Open(1)),
                Instr::Move {
                    dst: r(1),
                    src: r(0),
                },
                load(2, 4),
                callt(LIST_GET, 1, 2, 4, TypeRef::Instance(0)),
                new(5, 2, 0),
                Instr::Move {
                    dst: r(6),
                    src: r(5),
                },
                load(7, 0),
                load(8, 3),
                callt(MAP_INSERT, 6, 3, 9, TypeRef::Instance(6)),
                Instr::Move {
                    dst: r(1),
                    src: r(0),
                },
                callt(SET_FROM, 1, 1, 10, TypeRef::Instance(3)),
                Instr::Move {
                    dst: r(11),
                    src: r(10),
                },
                Instr::ValueEq {
                    ne: false,
                    dst: r(12),
                    a: r(10),
                    b: r(11),
                },
                print(0, 1),
                print(5, 1),
                print(10, 1),
                print(12, 1),
                ret(),
            ]),
            CollExpect::Ok,
        ),
        // Key work bounded in ordinary execution is reached by the execution target's tight limit; here, the verifier
        // rejections: an element of the wrong type, hidden iteration state read by a move, a typed native call with a
        // wrong declared return.
        (
            "element_of_wrong_type",
            base(vec![new(0, 1, 1), load(1, 3), extend(0, 1, 1), ret()]),
            CollExpect::Verify("CollectionContract"),
        ),
        (
            "iteration_state_read",
            base(vec![
                new(0, 1, 0),
                Instr::IterInit {
                    state: r(1),
                    coll: r(0),
                    mode: IterMode::Elements,
                },
                Instr::Move {
                    dst: r(5),
                    src: r(1),
                },
                ret(),
            ]),
            CollExpect::Verify("IterStateMisuse"),
        ),
        (
            "typed_native_wrong_return",
            base(vec![
                new(0, 1, 0),
                load(1, 0),
                callt(LIST_GET, 0, 2, 3, TypeRef::Instance(6)),
                ret(),
            ]),
            CollExpect::Verify("NativeSignatureMismatch"),
        ),
        // Format 11: map match rejections — the declared value type differs from the map's, the key's type differs
        // from the map's, the operand is not a map; and two decoder rejections (a value type that is not an inline
        // scalar, a `none` target outside the code).
        (
            "map_match_value_type_differs",
            base(vec![
                new(0, 2, 0),
                load(1, 0),
                map_match(1, PrimTy::Int, 3),
                ret(),
            ]),
            CollExpect::Verify("CollectionContract"),
        ),
        (
            "map_match_key_type_differs",
            base(vec![
                new(0, 2, 0),
                load(1, 3),
                map_match(1, PrimTy::Int, 3),
                ret(),
            ]),
            CollExpect::Verify("CollectionContract"),
        ),
        (
            "map_match_on_a_list",
            base(vec![
                new(0, 1, 0),
                load(1, 0),
                map_match(1, PrimTy::Int, 3),
                ret(),
            ]),
            CollExpect::Verify("CollectionContract"),
        ),
        (
            "map_match_value_not_scalar",
            base(vec![
                new(0, 2, 0),
                load(1, 0),
                map_match(1, PrimTy::Str, 3),
                ret(),
            ]),
            CollExpect::Decode("BadTag"),
        ),
        (
            "map_match_target_out_of_range",
            base(vec![
                new(0, 2, 0),
                load(1, 0),
                map_match(1, PrimTy::Int, 99),
                ret(),
            ]),
            CollExpect::Decode("IndexOutOfRange"),
        ),
    ];
    let mut seeds: Vec<(String, Vec<u8>, CollExpect)> = out
        .into_iter()
        .map(|(n, m, e)| (format!("v8c_{n}.bc"), enc(&m), e))
        .collect();
    // A decoder rejection: a collection type tag whose constructor needs more arguments than the input holds.
    let mut trunc = enc(&base(vec![ret()]));
    trunc.truncate(trunc.len() - 1);
    seeds.push((
        "v8c_truncated.bc".into(),
        trunc,
        CollExpect::Decode("UnexpectedEof"),
    ));
    seeds
}
