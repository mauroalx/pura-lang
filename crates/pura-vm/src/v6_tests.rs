//! Format v6 execution tests on the conformance host: cleanup entries (disposal and closures, LIFO order, captures),
//! fallible and infallible disposers, the handle table (acquisition protocol, exhaustion, failure rollback, generations,
//! stale use and stale disposal), the live-entry limit (checked before registration, counting running entries), error
//! aggregation and its limits, the v6 limit configuration ranges, and the termination class of each new failure.

use std::io::Write;

use pura_bytecode::{
    verify, BytecodeModule, CapabilityBits, ClosedArg, ClosedEntry, Const, ConstIdx, EnumVariant,
    FuncIdx, FunctionChunk, FunctionKind, InstanceEntry, Instr, Intrinsic, NativeIdx, PrimTy, Reg,
    TypeDef, TypeExpr,
};

use crate::error::{TerminationClass, VmError};

use crate::limits::{self, Limits};
use crate::native::NativeHost;
use crate::value::Value;

// Native identities of the conformance host.
const PRINT: u32 = 0;
const ERROR: u32 = 1;
const ERROR_MESSAGE: u32 = 2;
const SECONDARY_COUNT: u32 = 3;
const OMITTED_COUNT: u32 = 5;
const OPEN: u32 = 6;
const OPEN_OPT: u32 = 7;
const OPEN_RAW: u32 = 8;
const WRITE: u32 = 9;
const CLOSE: u32 = 10;
const LOCK: u32 = 11;
// Handle types.
const FILE: u16 = 0;
const LOCK_TY: u16 = 1;

fn unit() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Unit)
}
fn int() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Int)
}
fn string() -> TypeExpr {
    TypeExpr::Prim(PrimTy::Str)
}

fn intrinsic_defs() -> Vec<TypeDef> {
    let variant = |name: &str, payloads: Vec<TypeExpr>| EnumVariant {
        name: name.into(),
        payloads,
    };
    vec![
        TypeDef::Enum {
            name: "Option".into(),
            params: vec![CapabilityBits::empty()],
            variants: vec![
                variant("None", vec![]),
                variant("Some", vec![TypeExpr::Param(0)]),
            ],
            intrinsic: Some(Intrinsic::Option),
        },
        TypeDef::Enum {
            name: "Result".into(),
            params: vec![CapabilityBits::empty(); 2],
            variants: vec![
                variant("Ok", vec![TypeExpr::Param(0)]),
                variant("Err", vec![TypeExpr::Param(1)]),
            ],
            intrinsic: Some(Intrinsic::Result),
        },
    ]
}

fn inst(base: u32, args: Vec<PrimTy>) -> ClosedEntry {
    ClosedEntry::Instance(InstanceEntry {
        base,
        args: args.into_iter().map(ClosedArg::Prim).collect(),
    })
}

/// The intrinsic definitions; closed `Result<Unit, Error>`, `Result<File, Error>`, `Option<File>`, `Option<Error>`.
fn module(funcs: Vec<FunctionChunk>, consts: &[&str]) -> BytecodeModule {
    let mut m = BytecodeModule::new();
    m.type_defs = intrinsic_defs();
    m.closed = vec![
        inst(1, vec![PrimTy::Unit, PrimTy::Error]),
        inst(1, vec![PrimTy::Handle(FILE), PrimTy::Error]),
        inst(0, vec![PrimTy::Handle(FILE)]),
        inst(0, vec![PrimTy::Error]),
    ];
    m.functions = funcs;
    for c in consts {
        m.consts.intern(Const::Str((*c).into()));
    }
    m
}

fn func(name: &str, ret: TypeExpr, regs: u32, code: Vec<Instr>) -> FunctionChunk {
    let mut f = FunctionChunk::new(name, 0);
    f.ret_ty = ret;
    f.num_registers = regs;
    f.code = code;
    f
}

fn closure(regs: u32, code: Vec<Instr>) -> FunctionChunk {
    let mut f = func("cleanup", unit(), regs, code);
    f.kind = FunctionKind::ClosureBody;
    f
}

fn r(i: u32) -> Reg {
    Reg(i)
}
fn load(dst: u32, k: u32) -> Instr {
    Instr::LoadConst {
        dst: r(dst),
        k: ConstIdx(k),
    }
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
fn push_closure(func: u32, caps: Vec<Reg>) -> Instr {
    Instr::CleanupPushClosure {
        func: FuncIdx(func),
        targs: vec![],
        caps,
    }
}
fn run(dst: u32) -> Instr {
    Instr::CleanupRun {
        dst: r(dst),
        ctx: None,
    }
}
fn tag(dst: u32, src: u32) -> Instr {
    Instr::GetTag {
        dst: r(dst),
        src: r(src),
    }
}
fn payload(dst: u32, src: u32, variant: u16) -> Instr {
    Instr::GetPayload {
        dst: r(dst),
        src: r(src),
        variant,
        slot: 0,
    }
}
fn mv(dst: u32, src: u32) -> Instr {
    Instr::Move {
        dst: r(dst),
        src: r(src),
    }
}
fn ret(src: u32) -> Instr {
    Instr::Return { src: Some(r(src)) }
}
fn ret_unit() -> Instr {
    Instr::Return { src: None }
}

/// Verifies `m` against the conformance catalog and executes function `entry`.
fn exec_with(m: &BytecodeModule, entry: u32, limits: &Limits) -> (Result<Value, VmError>, String) {
    let host = NativeHost::conformance();
    let reg = host.registry();
    let __imp1 = crate::test_imported(m, &reg);
    let v = verify(&__imp1, &reg).unwrap_or_else(|e| panic!("the module verifies: {e:?}"));
    let mut out: Vec<u8> = Vec::new();
    let res = crate::exec::execute_value(&v, &host, FuncIdx(entry), &[], &mut out, limits);
    out.flush().ok();
    (res, String::from_utf8(out).expect("utf-8 output"))
}

fn exec(m: &BytecodeModule) -> (Result<Value, VmError>, String) {
    exec_with(m, 0, &Limits::default())
}

fn int_of(v: &Result<Value, VmError>) -> i64 {
    match v {
        Ok(Value::Int(i)) => *i,
        other => panic!("expected an Int result, got {other:?}"),
    }
}

/// The string a run returns (inspected before teardown: only inline values leave a run).
fn str_of(run: impl FnOnce() -> Result<Value, VmError>) -> String {
    crate::exec::test_hooks::string_result(run).expect("expected a String result")
}

fn slots(n: u32) -> Limits {
    Limits {
        max_handle_slots: n,
        ..Limits::default()
    }
}

// ---- Disposal entries -------------------------------------------------------------------------------------------------

#[test]
fn infallible_disposal_runs_its_disposer_once() {
    let m = module(
        vec![func(
            "main",
            unit(),
            3,
            vec![
                load(0, 0),
                native(LOCK, 0, 1, 1),
                push_dispose(1, LOCK_TY),
                run(2),
                ret_unit(),
            ],
        )],
        &["a"],
    );
    let (res, out) = exec(&m);
    assert!(matches!(res, Ok(Value::Unit)));
    assert_eq!(out, "lock a\nunlock a\n");
}

/// open_raw(name) → push dispose → run → the run result's tag (0 = Ok, 1 = Err).
fn close_tag(name: &str) -> (Result<Value, VmError>, String) {
    let m = module(
        vec![func(
            "f",
            int(),
            4,
            vec![
                load(0, 0),
                native(OPEN_RAW, 0, 1, 1),
                push_dispose(1, FILE),
                run(2),
                tag(3, 2),
                ret(3),
            ],
        )],
        &[name],
    );
    exec(&m)
}

#[test]
fn fallible_disposal_yields_ok_or_err() {
    let (res, out) = close_tag("f");
    assert_eq!(int_of(&res), 0);
    assert_eq!(out, "open f\nclose f\n");
    let (res, out) = close_tag("fail-close");
    assert_eq!(int_of(&res), 1);
    assert_eq!(out, "open fail-close\nclose fail-close\n");
    // The `Err` payload is the disposer's error.
    let m = module(
        vec![func(
            "f",
            string(),
            5,
            vec![
                load(0, 0),
                native(OPEN_RAW, 0, 1, 1),
                push_dispose(1, FILE),
                run(2),
                payload(3, 2, 1),
                native(ERROR_MESSAGE, 3, 1, 4),
                ret(4),
            ],
        )],
        &["fail-close"],
    );
    assert_eq!(str_of(|| exec(&m).0), "close failed: fail-close");
}

#[test]
fn disposed_handles_are_stale() {
    // After disposal, a use is `Err("resource is closed")` (no host effect) and a direct second disposal is `Ok` and
    // does nothing (at-most-once effective disposal).
    let m = module(
        vec![
            func(
                "write_after_close",
                string(),
                8,
                vec![
                    load(0, 0),
                    native(OPEN_RAW, 0, 1, 1),
                    push_dispose(1, FILE),
                    run(2),
                    mv(4, 1),
                    load(5, 1),
                    native(WRITE, 4, 2, 6),
                    payload(7, 6, 1),
                    native(ERROR_MESSAGE, 7, 1, 7),
                    ret(7),
                ],
            ),
            func(
                "close_twice",
                int(),
                5,
                vec![
                    load(0, 0),
                    native(OPEN_RAW, 0, 1, 1),
                    native(CLOSE, 1, 1, 2),
                    native(CLOSE, 1, 1, 3),
                    tag(4, 3),
                    ret(4),
                ],
            ),
        ],
        &["f", "x"],
    );
    let mut out = String::new();
    let res = str_of(|| {
        let (r, o) = exec_with(&m, 0, &Limits::default());
        out = o;
        r
    });
    assert_eq!(res, "resource is closed");
    assert_eq!(out, "open f\nclose f\n");
    let (res, out) = exec_with(&m, 1, &Limits::default());
    assert_eq!(int_of(&res), 0);
    assert_eq!(out, "open f\nclose f\n");
}

// ---- Handle table -----------------------------------------------------------------------------------------------------

/// Calls acquisition native `n` on `"f"` and returns the result's tag.
fn acquire_tag(n: u32, name: &str, limits: &Limits) -> (Result<Value, VmError>, String) {
    let m = module(
        vec![func(
            "f",
            int(),
            3,
            vec![load(0, 0), native(n, 0, 1, 1), tag(2, 1), ret(2)],
        )],
        &[name],
    );
    exec_with(&m, 0, limits)
}

#[test]
fn exhaustion_is_err_none_or_resource_termination_without_host_effect() {
    // Zero slots: every acquisition exhausts before any host effect (no output line).
    let (res, out) = acquire_tag(OPEN, "f", &slots(0));
    assert_eq!((int_of(&res), out.as_str()), (1, ""));
    let (res, out) = acquire_tag(OPEN_OPT, "f", &slots(0));
    assert_eq!((int_of(&res), out.as_str()), (0, ""));
    let m = module(
        vec![func(
            "f",
            unit(),
            2,
            vec![load(0, 0), native(OPEN_RAW, 0, 1, 1), ret_unit()],
        )],
        &["f"],
    );
    let (res, out) = exec_with(&m, 0, &slots(0));
    let e = res.unwrap_err();
    assert_eq!(e, VmError::ResourceTableExhausted { func: 0, pc: 1 });
    assert_eq!(e.class(), TerminationClass::ResourceLimit);
    assert_eq!(out, "");
    // The `Err` message of the `Result` form.
    let m = module(
        vec![func(
            "f",
            string(),
            4,
            vec![
                load(0, 0),
                native(OPEN, 0, 1, 1),
                payload(2, 1, 1),
                native(ERROR_MESSAGE, 2, 1, 3),
                ret(3),
            ],
        )],
        &["f"],
    );
    assert_eq!(
        str_of(|| exec_with(&m, 0, &slots(0)).0),
        "resource table is full"
    );
}

#[test]
fn one_slot_is_reused_with_a_new_generation() {
    // open f (raw); open g → full; close f; open h (raw) → reuses the slot; writing through the old f handle is
    // `Err` (stale generation) and has no effect.
    let m = module(
        vec![func(
            "f",
            int(),
            12,
            vec![
                load(0, 0),
                native(OPEN_RAW, 0, 1, 1),
                load(2, 1),
                native(OPEN, 2, 1, 3),
                tag(4, 3), // 1 (full)
                native(CLOSE, 1, 1, 5),
                load(6, 2),
                native(OPEN_RAW, 6, 1, 7),
                mv(8, 1),
                load(9, 3),
                native(WRITE, 8, 2, 10),
                tag(11, 10), // 1 (stale)
                Instr::IntArith {
                    op: pura_bytecode::NumBinOp::Add,
                    dst: r(11),
                    a: r(11),
                    b: r(4),
                },
                ret(11),
            ],
        )],
        &["f", "g", "h", "x"],
    );
    let (res, out) = exec_with(&m, 0, &slots(1));
    assert_eq!(int_of(&res), 2);
    assert_eq!(out, "open f\nclose f\nopen h\n");
}

#[test]
fn failed_acquisition_rolls_the_reservation_back() {
    // With one slot, a failed `Result` acquisition does not leak it: the next acquisition succeeds.
    let m = module(
        vec![func(
            "f",
            string(),
            6,
            vec![
                load(0, 0),
                native(OPEN, 0, 1, 1),
                load(2, 1),
                native(OPEN_RAW, 2, 1, 3),
                payload(4, 1, 1),
                native(ERROR_MESSAGE, 4, 1, 5),
                ret(5),
            ],
        )],
        &["fail-open", "g"],
    );
    let mut out = String::new();
    let res = str_of(|| {
        let (r, o) = exec_with(&m, 0, &slots(1));
        out = o;
        r
    });
    assert_eq!(res, "cannot open fail-open");
    assert_eq!(out, "open g\n");
    // The `Option` form is `None`; the raw form is a controlled panic.
    let (res, out) = acquire_tag(OPEN_OPT, "fail-open", &slots(1));
    assert_eq!((int_of(&res), out.as_str()), (0, ""));
    let m = module(
        vec![func(
            "f",
            unit(),
            2,
            vec![load(0, 0), native(OPEN_RAW, 0, 1, 1), ret_unit()],
        )],
        &["fail-open"],
    );
    let e = exec_with(&m, 0, &slots(1)).0.unwrap_err();
    assert_eq!(e, VmError::AcquisitionFailed { func: 0, pc: 1 });
    assert_eq!(e.class(), TerminationClass::ControlledPanic);
}

// ---- Closure entries --------------------------------------------------------------------------------------------------

#[test]
fn closure_entries_run_last_in_first_out_with_their_captures() {
    // Entry 1 prints its capture (taken at registration); entry 2 prints a constant. Registration order 1, 2; runs
    // 2, then 1. The register captured by entry 1 is overwritten before the runs.
    let printer_capture = {
        let mut f = closure(
            2,
            vec![
                Instr::GetCapture { dst: r(0), idx: 0 },
                native(PRINT, 0, 1, 1),
                ret_unit(),
            ],
        );
        f.captures = vec![pura_bytecode::CaptureSlot {
            kind: pura_bytecode::CaptureKind::Value,
            ty: string(),
        }];
        f
    };
    let printer_const = closure(2, vec![load(0, 1), native(PRINT, 0, 1, 1), ret_unit()]);
    let m = module(
        vec![
            func(
                "main",
                unit(),
                2,
                vec![
                    load(0, 0),
                    push_closure(1, vec![r(0)]),
                    push_closure(2, vec![]),
                    load(0, 2),
                    run(1),
                    run(1),
                    ret_unit(),
                ],
            ),
            printer_capture,
            printer_const,
        ],
        &["captured", "second", "overwritten"],
    );
    let (res, out) = exec(&m);
    assert!(matches!(res, Ok(Value::Unit)));
    assert_eq!(out, "second\ncaptured\n");
}

// ---- Live-entry limit -------------------------------------------------------------------------------------------------

fn entries(n: u32) -> Limits {
    Limits {
        max_cleanup_entries: n,
        ..Limits::default()
    }
}

#[test]
fn live_entries_are_bounded_before_registration() {
    // Two nested disposal entries.
    let m = module(
        vec![func(
            "main",
            unit(),
            3,
            vec![
                load(0, 0),
                native(LOCK, 0, 1, 1),
                push_dispose(1, LOCK_TY),
                push_dispose(1, LOCK_TY),
                run(2),
                run(2),
                ret_unit(),
            ],
        )],
        &["a"],
    );
    // Limit 2 (exact): both run (the second disposal of the same handle is stale and silent).
    let (res, out) = exec_with(&m, 0, &entries(2));
    assert!(matches!(res, Ok(Value::Unit)));
    assert_eq!(out, "lock a\nunlock a\n");
    // Limit 1: the second registration is refused; a resource-limit termination runs no cleanup.
    let (res, out) = exec_with(&m, 0, &entries(1));
    let e = res.unwrap_err();
    assert_eq!(e, VmError::CleanupEntriesExceeded { max: 1 });
    assert_eq!(e.class(), TerminationClass::ResourceLimit);
    assert_eq!(out, "lock a\n");
    // Limit 0: the first registration is refused.
    let (res, out) = exec_with(&m, 0, &entries(0));
    assert_eq!(res.unwrap_err(), VmError::CleanupEntriesExceeded { max: 0 });
    assert_eq!(out, "lock a\n");
    // A closure registration is refused the same way (before its instance is built).
    let m = module(
        vec![
            func(
                "main",
                unit(),
                1,
                vec![push_closure(1, vec![]), run(0), ret_unit()],
            ),
            closure(1, vec![ret_unit()]),
        ],
        &[],
    );
    assert_eq!(
        exec_with(&m, 0, &entries(0)).0.unwrap_err(),
        VmError::CleanupEntriesExceeded { max: 0 }
    );
    assert!(matches!(exec_with(&m, 0, &entries(1)).0, Ok(Value::Unit)));
}

#[test]
fn a_running_cleanup_closure_is_still_live() {
    // main registers closure C and runs it; C registers and runs its own disposal entry. While C runs, its own entry
    // is live: with limit 1 the inner registration is refused; with limit 2 it succeeds.
    let inner = closure(
        3,
        vec![
            load(0, 0),
            native(LOCK, 0, 1, 1),
            push_dispose(1, LOCK_TY),
            run(2),
            ret_unit(),
        ],
    );
    let m = module(
        vec![
            func(
                "main",
                unit(),
                1,
                vec![push_closure(1, vec![]), run(0), ret_unit()],
            ),
            inner,
        ],
        &["a"],
    );
    let (res, out) = exec_with(&m, 0, &entries(1));
    assert_eq!(res.unwrap_err(), VmError::CleanupEntriesExceeded { max: 1 });
    assert_eq!(out, "lock a\n");
    let (res, out) = exec_with(&m, 0, &entries(2));
    assert!(matches!(res, Ok(Value::Unit)));
    assert_eq!(out, "lock a\nunlock a\n");
    // After the run completes, the count is back to zero: the same sequence twice in a row fits limit 2.
    let mut twice = m.clone();
    twice.functions[0].code = vec![
        push_closure(1, vec![]),
        run(0),
        push_closure(1, vec![]),
        run(0),
        ret_unit(),
    ];
    let (res, out) = exec_with(&twice, 0, &entries(2));
    assert!(matches!(res, Ok(Value::Unit)));
    assert_eq!(out, "lock a\nunlock a\nlock a\nunlock a\n");
}

// ---- Error aggregation ------------------------------------------------------------------------------------------------

/// error("p") ⊕ error("s"), then native `n` (a count) of the result.
fn appended_count(n: u32, limits: &Limits) -> i64 {
    let m = module(
        vec![func(
            "f",
            int(),
            6,
            vec![
                load(0, 0),
                native(ERROR, 0, 1, 1),
                load(2, 1),
                native(ERROR, 2, 1, 3),
                Instr::ErrAppend {
                    dst: r(4),
                    primary: r(1),
                    secondary: r(3),
                },
                native(n, 4, 1, 5),
                ret(5),
            ],
        )],
        &["p", "s"],
    );
    int_of(&exec_with(&m, 0, limits).0)
}

#[test]
fn error_aggregation_respects_the_secondary_and_weight_limits() {
    let d = Limits::default();
    assert_eq!(appended_count(SECONDARY_COUNT, &d), 1);
    assert_eq!(appended_count(OMITTED_COUNT, &d), 0);
    // No secondary may be stored: it is counted as omitted, never silently dropped.
    let zero = Limits {
        max_error_secondaries: 0,
        ..Limits::default()
    };
    assert_eq!(appended_count(SECONDARY_COUNT, &zero), 0);
    assert_eq!(appended_count(OMITTED_COUNT, &zero), 1);
    // Weight: the appended value would weigh 2; limit 1 omits it, limit 2 (exact) stores it.
    let w = |n: u64| Limits {
        max_error_weight: n,
        ..Limits::default()
    };
    assert_eq!(appended_count(SECONDARY_COUNT, &w(1)), 0);
    assert_eq!(appended_count(OMITTED_COUNT, &w(1)), 1);
    assert_eq!(appended_count(SECONDARY_COUNT, &w(2)), 1);
    assert_eq!(appended_count(OMITTED_COUNT, &w(2)), 0);
}

// ---- Limit configuration ----------------------------------------------------------------------------------------------

#[test]
fn v6_limits_have_validated_ranges() {
    type Set = fn(&mut Limits, u64);
    let cases: [(&str, Set, u64, u64); 5] = [
        (
            "max_cleanup_entries",
            |l, v| l.max_cleanup_entries = v as u32,
            0,
            u64::from(limits::MAX_SUPPORTED_CLEANUP_ENTRIES),
        ),
        (
            "max_error_secondaries",
            |l, v| l.max_error_secondaries = v as u32,
            0,
            u64::from(limits::MAX_SUPPORTED_ERROR_SECONDARIES),
        ),
        (
            "max_error_weight",
            |l, v| l.max_error_weight = v,
            1,
            limits::MAX_SUPPORTED_ERROR_WEIGHT,
        ),
        (
            "max_report_secondaries",
            |l, v| l.max_report_secondaries = v as u32,
            0,
            u64::from(limits::MAX_SUPPORTED_REPORT_SECONDARIES),
        ),
        (
            "max_handle_slots",
            |l, v| l.max_handle_slots = v as u32,
            0,
            u64::from(limits::MAX_SUPPORTED_HANDLE_SLOTS),
        ),
    ];
    for (what, set, min, max) in cases {
        for ok in [min, max] {
            let mut l = Limits::default();
            set(&mut l, ok);
            assert_eq!(l.validate(), Ok(()), "{what} = {ok}");
        }
        let mut l = Limits::default();
        set(&mut l, max + 1);
        assert_eq!(
            l.validate(),
            Err(VmError::UnsupportedLimit {
                what,
                configured: max + 1,
                supported_max: max,
            })
        );
    }
    let l = Limits {
        max_error_weight: 0,
        ..Limits::default()
    };
    assert_eq!(
        l.validate(),
        Err(VmError::UnsupportedLimit {
            what: "max_error_weight",
            configured: 0,
            supported_max: limits::MAX_SUPPORTED_ERROR_WEIGHT,
        })
    );
    // The defaults.
    let d = Limits::default();
    assert_eq!(
        (
            d.max_cleanup_entries,
            d.max_error_secondaries,
            d.max_error_weight,
            d.max_report_secondaries,
            d.max_handle_slots
        ),
        (65_536, 64, 4096, 64, 65_536)
    );
}

#[test]
fn unsupported_limits_are_rejected_before_execution() {
    // The module's first instruction would print; nothing is written.
    let m = module(
        vec![func(
            "main",
            unit(),
            2,
            vec![load(0, 0), native(PRINT, 0, 1, 1), ret_unit()],
        )],
        &["effect"],
    );
    let bad = Limits {
        max_handle_slots: limits::MAX_SUPPORTED_HANDLE_SLOTS + 1,
        ..Limits::default()
    };
    let (res, out) = exec_with(&m, 0, &bad);
    assert!(matches!(
        res,
        Err(VmError::UnsupportedLimit {
            what: "max_handle_slots",
            ..
        })
    ));
    assert_eq!(out, "");
    // The public entry point validates too.
    let host = NativeHost::conformance();
    let reg = host.registry();
    let __imp2 = crate::test_imported(&m, &reg);
    let v = verify(&__imp2, &reg).unwrap();
    let mut out = Vec::new();
    assert!(matches!(
        crate::run(&v, &host, &mut out, &bad),
        Err(VmError::UnsupportedLimit { .. })
    ));
    assert!(out.is_empty());
}

#[test]
fn a_module_verified_against_the_conformance_catalog_cannot_run_on_the_standard_host() {
    let m = module(
        vec![func(
            "main",
            unit(),
            3,
            vec![
                load(0, 0),
                native(LOCK, 0, 1, 1),
                push_dispose(1, LOCK_TY),
                run(2),
                ret_unit(),
            ],
        )],
        &["a"],
    );
    let reg = NativeHost::conformance().registry();
    let __imp3 = crate::test_imported(&m, &reg);
    let v = verify(&__imp3, &reg).unwrap();
    let mut out = Vec::new();
    assert_eq!(
        crate::exec::execute_value(
            &v,
            &NativeHost::standard(),
            FuncIdx(0),
            &[],
            &mut out,
            &Limits::default()
        )
        .unwrap_err(),
        VmError::NativeRegistryMismatch
    );
    assert!(out.is_empty());
}

// ---- Unwinding --------------------------------------------------------------------------------------------------------

/// `module` with an extra `Int` constant pool: `consts[k]` for each given string, then the integers.
fn module_with_ints(funcs: Vec<FunctionChunk>, strs: &[&str], ints: &[i64]) -> BytecodeModule {
    let mut m = module(funcs, strs);
    for i in ints {
        m.consts.intern(Const::Int(*i));
    }
    m
}

/// `dst := consts[a] / consts[b]` (a division by zero when `b` is 0).
fn div(dst: u32, a: u32, b: u32) -> Vec<Instr> {
    vec![
        load(dst, a),
        load(dst + 1, b),
        Instr::IntArith {
            op: pura_bytecode::NumBinOp::Div,
            dst: r(dst),
            a: r(dst),
            b: r(dst + 1),
        },
    ]
}

#[test]
fn entries_detached_or_running_while_unwinding_stay_live() {
    // main registers C1 (prints "a") and C2 (acquires a lock, registers and runs its disposal), then divides by zero.
    // While unwinding, C2 runs with C1 still pending: C1 (pending) + C2 (running) + C2's own entry = 3 live entries.
    let c1 = closure(2, vec![load(0, 0), native(PRINT, 0, 1, 1), ret_unit()]);
    let c2 = closure(
        3,
        vec![
            load(0, 1),
            native(LOCK, 0, 1, 1),
            push_dispose(1, LOCK_TY),
            run(2),
            ret_unit(),
        ],
    );
    let mut code = vec![push_closure(1, vec![]), push_closure(2, vec![])];
    code.extend(div(0, 2, 3));
    // Never reached (the division panics); the verifier requires every entry run before the return.
    code.extend([run(1), run(1), ret_unit()]);
    let m = module_with_ints(
        vec![func("main", unit(), 2, code), c1, c2],
        &["a", "l"],
        &[1, 0],
    );
    let (res, out) = exec_with(&m, 0, &entries(3));
    assert_eq!(res.unwrap_err(), VmError::DivByZero { func: 0, pc: 4 });
    assert_eq!(out, "lock l\nunlock l\na\n");
    let (res, out) = exec_with(&m, 0, &entries(2));
    let e = res.unwrap_err();
    assert_eq!(e.class(), TerminationClass::ResourceLimit);
    let VmError::Panicked(r) = e else {
        panic!("a report");
    };
    assert_eq!(r.primary, VmError::DivByZero { func: 0, pc: 4 });
    assert_eq!(
        r.terminated_by,
        Some(VmError::CleanupEntriesExceeded { max: 2 })
    );
    assert_eq!(out, "lock l\n", "C1 never runs once the unwinding stopped");
}

#[test]
fn a_function_value_taking_a_handle_borrows_it_through_an_indirect_call() {
    // A function value of type `fn(TestLock) -> Unit`, stored in a composite (`Option<fn(TestLock) -> Unit>`) and read
    // back, is called indirectly with the lock as a borrow: the callee uses it, and the lock is still live and disposed
    // exactly once afterwards. The composite holds the function, never the handle.
    const TOUCH: u32 = 14;
    let mut touch_it = FunctionChunk::new("touch_it", 1);
    touch_it.params_ty = vec![TypeExpr::Prim(PrimTy::Handle(LOCK_TY))];
    touch_it.ret_ty = unit();
    touch_it.num_registers = 2;
    touch_it.code = vec![native(TOUCH, 0, 1, 1), ret_unit()];
    let mut m = module(
        vec![
            func(
                "main",
                unit(),
                7,
                vec![
                    load(0, 0),
                    native(LOCK, 0, 1, 1),
                    Instr::MakeFunc {
                        dst: r(2),
                        func: FuncIdx(1),
                        targs: vec![],
                    },
                    Instr::NewEnum {
                        dst: r(3),
                        ty: pura_bytecode::TypeRef::Instance(5),
                        variant: 1,
                        arg_regs: vec![r(2)],
                    },
                    payload(4, 3, 1),
                    mv(5, 1),
                    Instr::CallIndirect {
                        base: r(5),
                        argc: 1,
                        callee: r(4),
                    },
                    push_dispose(1, LOCK_TY),
                    run(6),
                    ret_unit(),
                ],
            ),
            touch_it,
        ],
        &["l"],
    );
    m.closed
        .push(ClosedEntry::Func(pura_bytecode::FuncTypeEntry {
            params: vec![ClosedArg::Prim(PrimTy::Handle(LOCK_TY))],
            ret: ClosedArg::Prim(PrimTy::Unit),
        }));
    m.closed.push(inst(0, vec![]));
    if let Some(ClosedEntry::Instance(i)) = m.closed.last_mut() {
        i.args = vec![ClosedArg::Ref(4)];
    }
    let (res, out) = exec(&m);
    assert_eq!(res, Ok(Value::Unit));
    assert_eq!(out, "lock l\ntouch l\nunlock l\n");
}

/// Runs `m` with the unwinding peaks reset first; returns the result, the output and the peaks (levels, pending
/// entries, pending capacity, excess of levels over pending entries at the same moment).
fn exec_peaks(
    m: &BytecodeModule,
    limits: &Limits,
) -> (Result<Value, VmError>, String, (usize, usize, usize, usize)) {
    crate::exec::UNWIND_PEAKS.with(|c| c.set((0, 0, 0, 0)));
    let (res, out) = exec_with(m, 0, limits);
    (
        res,
        out,
        crate::exec::UNWIND_PEAKS.with(std::cell::Cell::get),
    )
}

/// `main` registers cleanup 1 and divides by zero; cleanup `i` prints `i`, registers cleanup `i + 1` (up to `k`) and
/// divides by zero: every cleanup panics while unwinding, each after registering the next one in its own frame.
fn panic_chain(k: u32) -> BytecodeModule {
    let ints_base = k + 1; // constants: the strings "1".."k", then the ints 1 and 0
    let strs: Vec<String> = (1..=k).map(|i| i.to_string()).collect();
    let strs: Vec<&str> = strs.iter().map(String::as_str).collect();
    let mut main = vec![push_closure(1, vec![])];
    main.extend(div(0, ints_base - 1, ints_base));
    main.extend([run(2), ret_unit()]);
    let mut funcs = vec![func("main", unit(), 3, main)];
    for i in 1..=k {
        let mut code = vec![load(0, i - 1), native(PRINT, 0, 1, 1)];
        if i < k {
            code.push(push_closure(i + 1, vec![]));
        }
        code.extend(div(2, ints_base - 1, ints_base));
        if i < k {
            code.push(run(1));
        }
        code.push(ret_unit());
        funcs.push(closure(4, code));
    }
    module_with_ints(funcs, &strs, &[1, 0])
}

#[test]
fn a_panic_chain_in_cleanups_adds_no_unwinding_level() {
    // Cleanup i panics after registering cleanup i + 1, with nothing else pending: running cleanup i + 1 next — after
    // popping cleanup i's frame — is exactly what the current level does anyway, so no level is nested: one level,
    // however long the chain. (Nesting one level per panic would keep k + 1 levels, with one live entry at a time.)
    let k = 200;
    let (res, out, (levels, pending, cap, excess)) = exec_peaks(&panic_chain(k), &entries(2));
    let expected: String = (1..=k).map(|i| format!("{i}\n")).collect();
    assert_eq!(out, expected, "every cleanup ran, in chain order");
    let VmError::Panicked(r) = res.unwrap_err() else {
        panic!("a report");
    };
    assert_eq!(r.primary, VmError::DivByZero { func: 0, pc: 3 });
    assert_eq!(r.secondaries.len(), 64);
    assert_eq!(r.omitted, u64::from(k) - 64);
    assert_eq!(r.terminated_by, None);
    assert_eq!(levels, 1);
    assert_eq!(pending, 1);
    assert_eq!(excess, 1);
    assert!(cap <= 4, "pending capacity {cap}");
}

#[test]
fn nested_levels_are_bounded_by_pending_entries() {
    // main registers A, B (B is run first); B registers C and D (D first), then panics; D panics. A level is nested
    // only above a level that still has a pending entry, and the inner entries run before the outer ones.
    //   main: push A(1), push B(2), 1/0
    //   B(2): print "B", push C(3), push D(4), 1/0
    //   D(4): print "D", 1/0
    //   A(1), C(3): print their name
    let print_closure = |k: u32| closure(2, vec![load(0, k), native(PRINT, 0, 1, 1), ret_unit()]);
    let mut b = vec![
        load(0, 1),
        native(PRINT, 0, 1, 1),
        push_closure(3, vec![]),
        push_closure(4, vec![]),
    ];
    b.extend(div(2, 4, 5));
    b.extend([run(1), run(1), ret_unit()]);
    let mut d = vec![load(0, 3), native(PRINT, 0, 1, 1)];
    d.extend(div(2, 4, 5));
    d.push(ret_unit());
    let mut main = vec![push_closure(1, vec![]), push_closure(2, vec![])];
    main.extend(div(0, 4, 5));
    main.extend([run(2), run(2), ret_unit()]);
    let m = module_with_ints(
        vec![
            func("main", unit(), 3, main),
            print_closure(0),
            closure(4, b),
            print_closure(2),
            closure(4, d),
        ],
        &["A", "B", "C", "D"],
        &[1, 0],
    );
    let (res, out, (levels, pending, cap, excess)) = exec_peaks(&m, &Limits::default());
    assert_eq!(out, "B\nD\nC\nA\n");
    let VmError::Panicked(r) = res.unwrap_err() else {
        panic!("a report");
    };
    assert_eq!(r.secondaries.len(), 2, "B and D panicked");
    // B's panic nests a level (A is pending in the outer one); D's nests another (C is pending in B's level): every
    // level below the top holds a pending entry, so levels <= pending entries + 1.
    assert_eq!(levels, 3);
    assert_eq!(pending, 3, "A, then C and D detached from B's frame");
    assert_eq!(excess, 1, "never more levels than pending entries + 1");
    assert!(cap <= 4, "pending capacity {cap}");
}

/// A writer that accepts `n` bytes, then fails.
struct FailAfter(usize, Vec<u8>);
impl std::io::Write for FailAfter {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        if self.1.len() + buf.len() > self.0 {
            return Err(std::io::Error::other("full"));
        }
        self.1.extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

#[test]
fn a_disposal_panic_on_an_exit_path_carries_the_error_in_flight() {
    // e := error("in flight"); lock "l" (7 bytes written); push its disposal; run it with ctx = e: the disposer's output
    // write fails (a controlled panic), whose report names `e` as the context.
    let m = module(
        vec![func(
            "main",
            unit(),
            4,
            vec![
                load(0, 0),
                native(ERROR, 0, 1, 1),
                load(2, 1),
                native(LOCK, 2, 1, 2),
                push_dispose(2, LOCK_TY),
                Instr::CleanupRun {
                    dst: r(3),
                    ctx: Some(r(1)),
                },
                ret_unit(),
            ],
        )],
        &["in flight", "l"],
    );
    let host = NativeHost::conformance();
    let reg = host.registry();
    let __imp4 = crate::test_imported(&m, &reg);
    let v = verify(&__imp4, &reg).unwrap();
    let mut out = FailAfter(7, Vec::new());
    let e = crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut out, &Limits::default())
        .unwrap_err();
    let VmError::Panicked(r) = e else {
        panic!("a report: {e:?}");
    };
    assert_eq!(r.primary, VmError::OutputWriteFailed { func: 0, pc: 5 });
    assert_eq!(
        r.context.as_ref().map(|c| c.message().to_string()),
        Some("in flight".into())
    );
    assert!(r.secondaries.is_empty() && r.terminated_by.is_none());
    assert_eq!(out.1, b"lock l\n");
}

#[test]
fn report_secondaries_are_bounded_and_the_rest_counted() {
    // Three fallible cleanups each return `Err(error("c"))` while unwinding.
    let failing = || {
        let mut c = closure(
            3,
            vec![
                load(0, 0),
                native(ERROR, 0, 1, 1),
                Instr::NewEnum {
                    dst: r(2),
                    ty: pura_bytecode::TypeRef::Instance(0),
                    variant: 1,
                    arg_regs: vec![r(1)],
                },
                ret(2),
            ],
        );
        c.ret_ty = TypeExpr::App {
            base: 1,
            args: vec![unit(), TypeExpr::Prim(PrimTy::Error)],
        };
        c
    };
    let mut code = vec![
        push_closure(1, vec![]),
        push_closure(1, vec![]),
        push_closure(1, vec![]),
    ];
    code.extend(div(0, 1, 2));
    code.extend([run(1), run(1), run(1), ret_unit()]);
    let m = module_with_ints(
        vec![func("main", unit(), 2, code), failing()],
        &["c"],
        &[1, 0],
    );
    let report = |n: u32| {
        let l = Limits {
            max_report_secondaries: n,
            ..Limits::default()
        };
        match exec_with(&m, 0, &l).0.unwrap_err() {
            VmError::Panicked(r) => *r,
            other => panic!("a report: {other:?}"),
        }
    };
    let r0 = report(0);
    assert_eq!((r0.secondaries.len(), r0.omitted), (0, 3));
    assert_eq!(r0.class(), TerminationClass::ControlledPanic);
    let r2 = report(2);
    assert_eq!((r2.secondaries.len(), r2.omitted), (2, 1));
    let r3 = report(3);
    assert_eq!((r3.secondaries.len(), r3.omitted), (3, 0));
    assert!(r3
        .secondaries
        .iter()
        .all(|s| matches!(s, crate::error::Secondary::CleanupError(e) if &**e.message() == "c")));
}

#[test]
fn error_aggregation_steps_are_charged_exactly() {
    // load, error(...) [1 + 1 argument], load, error(...) [2], then 65 appends of one secondary to a growing primary:
    // the i-th append (i = 0..64) costs 1 + i steps (the secondaries it copies; the 65th copies 64 and is counted as
    // omitted under the default limit of 64), then the return: 7 + 65 + (0 + 1 + … + 64) = 2152 steps.
    let mut code = vec![
        load(0, 0),
        native(ERROR, 0, 1, 1),
        load(2, 1),
        native(ERROR, 2, 1, 3),
    ];
    for _ in 0..65 {
        code.push(Instr::ErrAppend {
            dst: r(1),
            primary: r(1),
            secondary: r(3),
        });
    }
    code.push(ret(1));
    let m = module(
        vec![func("f", TypeExpr::Prim(PrimTy::Error), 4, code)],
        &["p", "s"],
    );
    let steps = |n: u64| Limits {
        steps: crate::StepPolicy::finite(n).expect("supported step budget"),
        ..Limits::default()
    };
    let shape = crate::exec::test_hooks::capture(
        || exec_with(&m, 0, &steps(2152)).0,
        |v, st| {
            let e = v.as_error(&st.heap).expect("an Error result");
            (e.secondaries().len(), e.omitted(), e.weight())
        },
    );
    assert_eq!(shape, Ok((64, 1, 65)));
    assert_eq!(
        exec_with(&m, 0, &steps(2151)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: 2151 }
    );
}

#[test]
fn the_vm_releases_the_slot_before_any_disposer_runs() {
    // A disposer that ignores its resource still leaves the handle stale: the VM released the slot before calling it,
    // so a later infallible use is the controlled panic `ResourceStale`, and the disposer received the state exactly
    // once (a second disposal receives none).
    let mut host = NativeHost::conformance();
    let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let log = std::rc::Rc::clone(&seen);
    let careless = host.push(
        "careless_unlock",
        pura_bytecode::NativeSig {
            arity: pura_bytecode::NativeArity::Fixed(1),
            ret: pura_bytecode::NativeRet::Val(pura_bytecode::ValTy::Unit),
            arg_caps: CapabilityBits::empty(),
        },
        move |_args, ctx| {
            log.borrow_mut().push(ctx.is_disposing());
            Ok(Value::Unit)
        },
    );
    host.declare_params(&[("careless_unlock", &[pura_bytecode::ValTy::Handle(1)])]);
    host.set_disposer(1, careless);
    const TOUCH: u32 = 14;
    let m = module(
        vec![func(
            "main",
            unit(),
            3,
            vec![
                load(0, 0),
                native(LOCK, 0, 1, 1),
                push_dispose(1, LOCK_TY),
                run(2),
                native(careless as u32, 1, 1, 2),
                native(TOUCH, 1, 1, 2),
                ret_unit(),
            ],
        )],
        &["l"],
    );
    let reg = host.registry();
    let __imp5 = crate::test_imported(&m, &reg);
    let v = verify(&__imp5, &reg).unwrap();
    let mut out = Vec::new();
    let e = crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut out, &Limits::default())
        .unwrap_err();
    assert_eq!(e, VmError::ResourceStale { func: 0, pc: 5 });
    assert_eq!(*seen.borrow(), vec![true, false]);
    assert_eq!(String::from_utf8(out).unwrap(), "lock l\n");
}

#[test]
fn a_disposer_of_another_handle_type_releases_and_transfers_nothing() {
    // The VM defense independently of the verifier (which rejects such modules): `dispose_handle` is called directly,
    // on a verified module's witness, with a file handle and a native that disposes locks. Nothing is released, no
    // state is transferred and the native is not called — with the shipped lock disposer and with a disposer that
    // trusts the VM and does not check its argument. With the matching disposer, the file is released as before.
    use crate::exec::dispose_handle;
    use crate::frame::ExecState;
    let mut host = NativeHost::conformance();
    let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let log = std::rc::Rc::clone(&seen);
    let careless = host.push(
        "careless_unlock",
        pura_bytecode::NativeSig {
            arity: pura_bytecode::NativeArity::Fixed(1),
            ret: pura_bytecode::NativeRet::Val(pura_bytecode::ValTy::Unit),
            arg_caps: CapabilityBits::empty(),
        },
        move |_args, ctx| {
            log.borrow_mut().push(
                ctx.disposing_state()
                    .and_then(|s| s.downcast_ref::<&str>().copied()),
            );
            Ok(Value::Unit)
        },
    );
    host.declare_params(&[("careless_unlock", &[pura_bytecode::ValTy::Handle(LOCK_TY)])]);
    host.set_disposer(LOCK_TY, careless);
    let m = module(vec![func("main", unit(), 1, vec![ret_unit()])], &[]);
    let reg = host.registry();
    let __imp6 = crate::test_imported(&m, &reg);
    let v = verify(&__imp6, &reg).expect("verifies");
    let instances = v.frozen_instances();
    let limits = Limits::default();
    let mut state = ExecState::with_handle_slots(4);
    let take = |ty: u16, tag: &'static str, state: &mut ExecState| {
        let r = state.handles.reserve().expect("a free slot");
        state.handles.occupy(r, ty, Box::new(tag))
    };
    let file = take(FILE, "file state", &mut state);
    let lock = take(LOCK_TY, "lock state", &mut state);
    let mut out: Vec<u8> = Vec::new();
    for wrong in [careless as u32, 12 /* the shipped `test_unlock` */] {
        let r = dispose_handle(
            &host,
            &v,
            v.module(),
            instances,
            &mut state,
            &mut out,
            &limits,
            file,
            wrong,
            0,
            7,
        );
        assert_eq!(r, Err(VmError::NativeArgumentContract { func: 0, pc: 7 }));
        assert!(state.handles.get_mut(file).is_ok(), "the file stays live");
    }
    assert!(
        seen.borrow().is_empty(),
        "the lock disposer was never called"
    );
    assert!(out.is_empty());
    assert_eq!(state.handles.live(), 2);
    // The matching association: the lock's own disposer receives the lock's state, once; a second disposal is stale.
    for expected in [Some("lock state"), None] {
        let r = dispose_handle(
            &host,
            &v,
            v.module(),
            instances,
            &mut state,
            &mut out,
            &limits,
            lock,
            careless as u32,
            0,
            8,
        );
        assert_eq!(r, Ok(Value::Unit));
        assert_eq!(seen.borrow().last().copied(), Some(expected));
    }
    // Only the lock was released; the file is still live and holds its own state.
    assert_eq!(state.handles.live(), 1);
    assert_eq!(
        state
            .handles
            .get_mut(file)
            .ok()
            .and_then(|s| s.downcast_ref::<&str>().copied()),
        Some("file state")
    );
}

#[test]
fn no_verified_execution_route_reaches_a_mismatched_disposal() {
    // The central disposal check (`dispose_handle`) is defense in depth; this test shows that the public verified
    // execution route cannot reach it with a mismatched disposer:
    // (1) with the verifying host, the dispatch route of a disposer call and both registered-disposal routes (a
    //     `CleanupRun` of a disposal entry, and disposal while unwinding) run the handle type's own disposer, once;
    // (2) a host whose catalog differs from the registry the module was verified against — e.g. one that reassigns the
    //     file's disposer — is refused before anything runs (`NativeRegistryMismatch`, no output);
    // (3) the verifier rejects every module that would pass a handle to another type's disposer (its join and
    //     native-argument tests). The direct defense is covered by
    //     `a_disposer_of_another_handle_type_releases_and_transfers_nothing`.
    let direct = module(
        vec![func(
            "main",
            unit(),
            3,
            vec![
                load(0, 0),
                native(OPEN_RAW, 0, 1, 1),
                native(CLOSE, 1, 1, 2),
                ret_unit(),
            ],
        )],
        &["a"],
    );
    let entry = module(
        vec![func(
            "main",
            unit(),
            3,
            vec![
                load(0, 0),
                native(OPEN_RAW, 0, 1, 1),
                push_dispose(1, FILE),
                run(2),
                ret_unit(),
            ],
        )],
        &["a"],
    );
    let mut unwind_code = vec![load(0, 0), native(OPEN_RAW, 0, 1, 1), push_dispose(1, FILE)];
    unwind_code.extend(div(3, 1, 2));
    unwind_code.extend([run(2), ret_unit()]);
    let unwinding = module_with_ints(vec![func("main", unit(), 5, unwind_code)], &["a"], &[1, 0]);
    let host = NativeHost::conformance();
    let registry = host.registry();
    let mut other = NativeHost::conformance();
    let recorder = other.push(
        "recording_close",
        pura_bytecode::NativeSig {
            arity: pura_bytecode::NativeArity::Fixed(1),
            ret: pura_bytecode::NativeRet::Val(pura_bytecode::ValTy::Unit),
            arg_caps: CapabilityBits::empty(),
        },
        |_args, _ctx| Ok(Value::Unit),
    );
    other.set_disposer(FILE, recorder);
    other.set_disposer(LOCK_TY, CLOSE as usize);
    for (what, m, expect_ok) in [
        ("direct disposer call", &direct, true),
        ("CleanupRun of a disposal entry", &entry, true),
        ("disposal while unwinding", &unwinding, false),
    ] {
        let __imp7 = crate::test_imported(m, &registry);
        let v = verify(&__imp7, &registry).expect("verifies against the conformance catalog");
        let mut out = Vec::new();
        let r =
            crate::exec::execute_value(&v, &host, FuncIdx(0), &[], &mut out, &Limits::default());
        assert_eq!(r.is_ok(), expect_ok, "{what}: {r:?}");
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "open a\nclose a\n",
            "{what}"
        );
        let mut out = Vec::new();
        let r =
            crate::exec::execute_value(&v, &other, FuncIdx(0), &[], &mut out, &Limits::default());
        assert_eq!(r, Err(VmError::NativeRegistryMismatch), "{what}");
        assert!(out.is_empty(), "{what}: nothing ran");
    }
}

#[test]
fn printing_charges_the_weight_of_nested_errors() {
    // a = s ⊕ s (weight 2); b = p ⊕ a; o = error_secondary(b, 0) = Some(a); print(o). Steps: load 1, error 2, load 1,
    // error 2, append 1, append 1, load 1, error_secondary 3, print 2 + the nested error's weight 2, return 1 = 17.
    let mut code = vec![
        load(0, 0),
        native(ERROR, 0, 1, 1),
        load(2, 1),
        native(ERROR, 2, 1, 3),
        Instr::ErrAppend {
            dst: r(4),
            primary: r(3),
            secondary: r(3),
        },
        Instr::ErrAppend {
            dst: r(5),
            primary: r(1),
            secondary: r(4),
        },
        load(6, 2),
        native(4, 5, 2, 7),
        native(PRINT, 7, 1, 8),
        ret_unit(),
    ];
    code.shrink_to_fit();
    let m = module_with_ints(vec![func("main", unit(), 9, code)], &["p", "s"], &[0]);
    let steps = |n: u64| Limits {
        steps: crate::StepPolicy::finite(n).expect("supported step budget"),
        ..Limits::default()
    };
    let (res, out) = exec_with(&m, 0, &steps(17));
    assert!(matches!(res, Ok(Value::Unit)), "{res:?}");
    assert_eq!(out, "Option::Some(Error(s (also: s)))\n");
    // 16: the print fits exactly (16 steps used), the return does not.
    let (res, out) = exec_with(&m, 0, &steps(16));
    assert_eq!(res.unwrap_err(), VmError::StepBudgetExceeded { max: 16 });
    assert_eq!(out, "Option::Some(Error(s (also: s)))\n");
    // 15: the nested error's weight does not fit, and it is charged before the write (without it, 14 steps would do).
    let (res, out) = exec_with(&m, 0, &steps(15));
    assert_eq!(res.unwrap_err(), VmError::StepBudgetExceeded { max: 15 });
    assert_eq!(out, "", "the charge precedes the write");
}

// ---- heap-backed value regressions ------------------------------------------------------------------------------------

/// A cleanup closure entry (owning a heap closure that captures a string) pending during unwinding must
/// never be dropped unreleased when the step budget runs out at any point. Swept over every budget up to completion:
/// each run ends with a controlled result (a debug build would panic on a lost reference), and after every run the
/// heap's teardown left no live object.
#[test]
fn unwinding_under_every_step_budget_releases_every_pending_cleanup_reference() {
    let mut printer = closure(
        2,
        vec![
            Instr::GetCapture { dst: r(0), idx: 0 },
            native(PRINT, 0, 1, 1),
            ret_unit(),
        ],
    );
    printer.captures = vec![pura_bytecode::CaptureSlot {
        kind: pura_bytecode::CaptureKind::Value,
        ty: string(),
    }];
    let m = module(
        vec![
            func(
                "main",
                unit(),
                4,
                vec![
                    load(0, 0),
                    push_closure(1, vec![r(0)]),
                    push_closure(1, vec![r(0)]),
                    load(1, 1),
                    native(OPEN_RAW, 1, 1, 2), // fails: a controlled panic → unwinding runs both cleanups
                    run(1),
                    run(1),
                    ret_unit(),
                ],
            ),
            printer,
        ],
        &["captured", "fail-open"],
    );
    let full = {
        let lim = Limits {
            steps: crate::StepPolicy::finite(1_000_000).unwrap(),
            ..Limits::default()
        };
        format!("{:?}", exec_with(&m, 0, &lim).0)
    };
    let mut completed = false;
    for budget in 0..64u64 {
        let lim = Limits {
            steps: crate::StepPolicy::finite(budget).expect("supported step budget"),
            ..Limits::default()
        };
        let (res, _) = exec_with(&m, 0, &lim);
        assert!(
            res.is_err(),
            "budget {budget}: the acquisition failure ends the run"
        );
        assert_eq!(
            crate::exec::test_hooks::last_live(),
            0,
            "budget {budget}: a reference was lost"
        );
        if format!("{res:?}") == full {
            completed = true;
            // The smallest completing budget is 20, the same as with the earlier value representation, so the
            // unwinding charges are unchanged.
            assert_eq!(budget, 20, "unwinding charges changed");
            break;
        }
    }
    assert!(completed, "a large enough budget completes the unwinding");
}

/// A fault latched during the run stops it at the next check point — no output afterwards, no loop runs on
/// (even under the ordinary step policy), and the run ends with the integrity error.
#[test]
fn a_latched_fault_stops_the_run_at_the_next_check_point() {
    // print("a"); latch (test seam) ; print("b")  → only "a", then HeapIntegrity.
    let m = module(
        vec![func(
            "main",
            unit(),
            2,
            vec![
                load(0, 0),
                native(PRINT, 0, 1, 1),
                load(0, 1),
                native(PRINT, 0, 1, 1),
                ret_unit(),
            ],
        )],
        &["a", "b"],
    );
    crate::exec::test_hooks::latch_after_first_native();
    let (res, out) = exec(&m);
    assert_eq!(res.unwrap_err(), VmError::HeapIntegrity);
    assert_eq!(out, "a\n", "no output after the fault");
    // An infinite loop after the fault under the ordinary policy ends at its back edge.
    let looping = module(
        vec![func(
            "main",
            unit(),
            2,
            vec![
                load(0, 0),
                native(PRINT, 0, 1, 1),
                Instr::Jump {
                    target: pura_bytecode::CodeOffset(2),
                },
            ],
        )],
        &["a"],
    );
    // Watchdog: without the back-edge check point the loop never ends; the test fails (not hangs) after 10 s.
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        crate::exec::test_hooks::latch_after_first_native();
        let (res, out) = exec(&looping);
        let _ = tx.send((format!("{:?}", res.err()), out));
    });
    let (res, out) = rx
        .recv_timeout(std::time::Duration::from_secs(10))
        .expect("a latched fault must stop a loop at its back edge");
    assert_eq!(res, format!("{:?}", Some(VmError::HeapIntegrity)));
    assert_eq!(out, "a\n");
}

/// Dispatch-exit check point: after a fault latched by an instruction, no further instruction runs —
/// the steps consumed stop right after the faulting one (here: the first `print`), even though the following
/// instructions (a call into a frame and arithmetic) have no observable effect of their own.
#[test]
fn a_latched_fault_stops_execution_at_the_next_instruction_boundary() {
    let callee = func("f", unit(), 1, vec![ret_unit()]);
    let m = module(
        vec![
            func(
                "main",
                unit(),
                3,
                vec![
                    load(0, 0),
                    native(PRINT, 0, 1, 1),
                    Instr::Call {
                        func: pura_bytecode::FuncIdx(1),
                        base: r(2),
                        argc: 0,
                        dst: r(2),
                        targs: vec![],
                    },
                    load(0, 1),
                    native(PRINT, 0, 1, 1),
                    ret_unit(),
                ],
            ),
            callee,
        ],
        &["a", "b"],
    );
    let big = Limits {
        steps: crate::StepPolicy::finite(1_000_000).unwrap(),
        ..Limits::default()
    };
    crate::exec::test_hooks::latch_after_first_native();
    let (res, out) = exec_with(&m, 0, &big);
    assert_eq!(res.unwrap_err(), VmError::HeapIntegrity);
    assert_eq!(out, "a\n");
    // load 1 + print (1 + argc 1) = 3 steps; nothing after the faulting instruction is charged.
    assert_eq!(
        crate::exec::test_hooks::last_steps(),
        3,
        "an instruction ran after the latched fault"
    );
}

/// A fault latched during teardown — after the program finished successfully — still ends the run as an
/// integrity error; the result is never published as `Ok`.
#[test]
fn a_fault_latched_in_teardown_is_never_published_as_ok() {
    let m = module(
        vec![func(
            "main",
            unit(),
            2,
            vec![load(0, 0), native(PRINT, 0, 1, 1), ret_unit()],
        )],
        &["a"],
    );
    let (res, out) = exec(&m);
    assert!(res.is_ok(), "control: {res:?}");
    assert_eq!(out, "a\n");
    crate::exec::test_hooks::latch_in_next_teardown();
    let (res, _) = exec(&m);
    assert_eq!(res.unwrap_err(), VmError::HeapIntegrity);
}

/// Unwinding check point: a fault latched while unwinding (here inside the first cleanup's `print`) runs no further
/// cleanup: nothing else is printed and the run reports `HeapIntegrity` (the unwinding step charged before the check is
/// not observable here).
#[test]
fn a_fault_latched_during_unwinding_runs_no_further_cleanup() {
    let mut printer = closure(
        2,
        vec![
            Instr::GetCapture { dst: r(0), idx: 0 },
            native(PRINT, 0, 1, 1),
            ret_unit(),
        ],
    );
    printer.captures = vec![pura_bytecode::CaptureSlot {
        kind: pura_bytecode::CaptureKind::Value,
        ty: string(),
    }];
    let m = module(
        vec![
            func(
                "main",
                unit(),
                4,
                vec![
                    load(0, 0),
                    push_closure(1, vec![r(0)]),
                    push_closure(1, vec![r(0)]),
                    load(1, 1),
                    native(OPEN_RAW, 1, 1, 2),
                    run(1),
                    run(1),
                    ret_unit(),
                ],
            ),
            printer,
        ],
        &["captured", "fail-open"],
    );
    let big = Limits {
        steps: crate::StepPolicy::finite(1_000_000).unwrap(),
        ..Limits::default()
    };
    // Control: both cleanups run (20 steps, see the unwinding charge test).
    let (_, out) = exec_with(&m, 0, &big);
    assert_eq!(out, "captured\ncaptured\n");
    let full = crate::exec::test_hooks::last_steps();
    // Latch between the two unwinding steps (when the first cleanup returns).
    crate::exec::test_hooks::latch_after_next_cleanup_return();
    let (res, out) = exec_with(&m, 0, &big);
    assert_eq!(res.unwrap_err(), VmError::HeapIntegrity);
    assert_eq!(out, "captured\n", "a second cleanup ran after the fault");
    // `last_steps` is the step counter at teardown (measured): 20 for the full run, 16 here. It documents where the run
    // stops; it does not distinguish the unwinding check point from the later dispatch-exit/native ones (equivalent for
    // every observable effect). The completing budget of this module (22) is the same as with the earlier value
    // representation.
    assert_eq!(full, 20);
    assert_eq!(
        crate::exec::test_hooks::last_steps(),
        full - 4,
        "unwinding continued after the fault"
    );
}

/// A teardown fault that arises **inside** teardown's release loop: the constant string loses an
/// unaccounted reference, so releasing the run's values meets a stale handle; the run ends as an integrity error.
#[test]
fn a_fault_arising_inside_teardown_is_never_published_as_ok() {
    let m = module(
        vec![func("main", unit(), 1, vec![load(0, 0), ret_unit()])],
        &["s"],
    );
    let (res, _) = exec(&m);
    assert!(res.is_ok(), "control: {res:?}");
    crate::exec::test_hooks::stale_register_in_next_teardown();
    let (res, _) = exec(&m);
    assert_eq!(res.unwrap_err(), VmError::HeapIntegrity);
}
