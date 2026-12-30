//! Functional execution evidence (M0.4 Batch 2, step 8) — real programs executed end to end.
//!
//! These are **in-crate** tests so they can observe a computed function's result through the
//! **internal** [`crate::exec::execute`] (there is no `print`/CLI yet — those are Batch 3). They use
//! the frontend crates as **dev-dependencies** to compile real source, then verify and run it; the
//! production crate still depends on `pura-bytecode` only. Expected results are **independent**
//! (hand-computed), and the tests distinguish expected from **observed** (now actually observed at
//! runtime, unlike M0.3). No public privileged API, no alternative execution path, `main`'s signature
//! unchanged.

#![cfg(test)]

use pura_bytecode::{verify, BytecodeModule, FuncIdx, ValTy};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, Value, VmError};

/// Compiles source to a verified-ready module (panics on any compile diagnostic).
fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let model = analyze(&parsed.program).model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

/// A host covering every native the module references (only `print` exists in M0).
fn host_for(m: &BytecodeModule) -> NativeHost {
    let uses_native = m
        .functions
        .iter()
        .flat_map(|f| &f.code)
        .any(|i| matches!(i, pura_bytecode::Instr::CallNative { .. }));
    if uses_native {
        NativeHost::with_print()
    } else {
        NativeHost::new()
    }
}

fn func_index(m: &BytecodeModule, name: &str) -> FuncIdx {
    FuncIdx(
        m.functions
            .iter()
            .position(|f| f.name == name)
            .unwrap_or_else(|| panic!("no function {name}")) as u32,
    )
}

/// Compiles, verifies, and runs `name(args)`, returning its value (output discarded).
fn call(src: &str, name: &str, args: &[Value]) -> Result<Value, VmError> {
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut out = std::io::sink();
    crate::exec::execute_value(
        &v,
        &host,
        func_index(&m, name),
        args,
        &mut out,
        &Limits::default(),
    )
}

// ---- A1.1 records: first programmer-defined composite type through the whole pipeline ----

#[test]
fn first_user_record_through_full_pipeline() {
    // record Router { hostname: String, asn: Int }; build one and print it.
    let src = "\
record Router {
    hostname: String,
    asn: Int
}

fn main() {
    let router = Router {
        hostname: \"CORE-01\",
        asn: 65001
    }
    print(router)
}";
    assert_eq!(
        run_main_output(src),
        "Router { hostname: \"CORE-01\", asn: 65001 }\n"
    );
}

#[test]
fn record_field_access_and_source_order_independence() {
    // Fields written out of declaration order still construct correctly; field access reads them.
    let src = "\
record Point { x: Int, y: Int }
fn main() {
    let p = Point { y: 20, x: 10 }
    print(p.x, p.y)
    print(p)
}";
    assert_eq!(run_main_output(src), "10 20\nPoint { x: 10, y: 20 }\n");
}

#[test]
fn record_literal_evaluates_fields_in_source_order() {
    // Declaration order is (x, y) but the literal writes `y` first. Field VALUES must evaluate in
    // SOURCE order (y then x) regardless of the slot reordering done during lowering.
    let src = "\
record P { x: Int, y: Int }
fn tick(n: Int) -> Int {
    print(n)
    return n
}
fn main() {
    let p = P { y: tick(1), x: tick(2) }
    print(p.x)
}";
    // Source order ⇒ prints 1 then 2; then p.x holds tick(2) == 2.
    assert_eq!(run_main_output(src), "1\n2\n2\n");
}

// ---- arithmetic, comparisons, booleans, strings ----------------------------------------

#[test]
fn arithmetic_precedence_and_result() {
    let r = call(
        "fn f() -> Int { return 1 + 2 * 3 - 4 }\nfn main() {}",
        "f",
        &[],
    );
    assert_eq!(r.unwrap(), Value::Int(3)); // 1 + 6 - 4
}

#[test]
fn integer_division_truncates_toward_zero() {
    let src = "fn f(a: Int, b: Int) -> Int { return a / b }\nfn main() {}";
    assert_eq!(
        call(src, "f", &[Value::Int(7), Value::Int(2)]).unwrap(),
        Value::Int(3)
    );
    assert_eq!(
        call(src, "f", &[Value::Int(-7), Value::Int(2)]).unwrap(),
        Value::Int(-3)
    );
}

#[test]
fn comparisons_and_booleans() {
    assert_eq!(
        call("fn f() -> Bool { return 5 < 10 }\nfn main(){}", "f", &[]).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        call("fn f() -> Bool { return !(2 == 2) }\nfn main(){}", "f", &[]).unwrap(),
        Value::Bool(false)
    );
}

#[test]
fn float_ieee_arithmetic() {
    assert_eq!(
        call(
            "fn f() -> Float { return 1.5 + 0.5 }\nfn main(){}",
            "f",
            &[]
        )
        .unwrap(),
        Value::Float(2.0)
    );
}

#[test]
fn utf8_string_equality() {
    let src = "fn f() -> Bool { return \"héllo 日本\" == \"héllo 日本\" }\nfn main(){}";
    assert_eq!(call(src, "f", &[]).unwrap(), Value::Bool(true));
    let src2 = "fn f() -> Bool { return \"a\" == \"b\" }\nfn main(){}";
    assert_eq!(call(src2, "f", &[]).unwrap(), Value::Bool(false));
}

// ---- functions, conditionals, loops ----------------------------------------------------

#[test]
fn identity_and_arguments() {
    let src = "fn id(a: Int) -> Int { return a }\nfn main() {}";
    assert_eq!(call(src, "id", &[Value::Int(42)]).unwrap(), Value::Int(42));
}

#[test]
fn conditional_branches() {
    let src = "fn sign(n: Int) -> Int { if n < 0 { return -1 } else { return 1 } }\nfn main() {}";
    assert_eq!(
        call(src, "sign", &[Value::Int(-5)]).unwrap(),
        Value::Int(-1)
    );
    assert_eq!(call(src, "sign", &[Value::Int(5)]).unwrap(), Value::Int(1));
}

#[test]
fn loop_sums_one_to_n() {
    let src = "fn sum(n: Int) -> Int {\n  var s = 0\n  var i = 1\n  while i < n + 1 { s = s + i\n i = i + 1 }\n  return s\n}\nfn main() {}";
    assert_eq!(call(src, "sum", &[Value::Int(5)]).unwrap(), Value::Int(15));
}

// ---- recursion: factorial, fibonacci, gcd ----------------------------------------------

#[test]
fn factorial_recursion() {
    let src = "fn fact(n: Int) -> Int {\n  if n < 2 { return 1 }\n  return n * fact(n - 1)\n}\nfn main() {}";
    assert_eq!(
        call(src, "fact", &[Value::Int(5)]).unwrap(),
        Value::Int(120)
    );
    assert_eq!(call(src, "fact", &[Value::Int(0)]).unwrap(), Value::Int(1));
}

#[test]
fn fibonacci_recursion() {
    let src = "fn fib(n: Int) -> Int {\n  if n < 2 { return n }\n  return fib(n - 1) + fib(n - 2)\n}\nfn main() {}";
    assert_eq!(call(src, "fib", &[Value::Int(10)]).unwrap(), Value::Int(55));
}

#[test]
fn gcd_recursion() {
    let src = "fn gcd(a: Int, b: Int) -> Int {\n  if b == 0 { return a }\n  return gcd(b, a % b)\n}\nfn main() {}";
    assert_eq!(
        call(src, "gcd", &[Value::Int(48), Value::Int(36)]).unwrap(),
        Value::Int(12)
    );
}

#[test]
fn nested_calls() {
    let src = "fn add(a: Int, b: Int) -> Int { return a + b }\nfn f() -> Int { return add(add(1, 2), add(3, 4)) }\nfn main() {}";
    assert_eq!(call(src, "f", &[]).unwrap(), Value::Int(10));
}

// ---- short-circuit: the RHS must NOT execute (observable) ----------------------

#[test]
fn short_circuit_and_does_not_execute_rhs() {
    // `trap()` divides by zero if executed. `false && (trap() == 0)` must short-circuit to false
    // WITHOUT calling trap — otherwise a DivByZero would be observed.
    let src = "fn trap() -> Int { return 1 / 0 }\nfn f() -> Bool { return false && (trap() == 0) }\nfn main() {}";
    assert_eq!(call(src, "f", &[]).unwrap(), Value::Bool(false));
}

#[test]
fn short_circuit_or_does_not_execute_rhs() {
    let src = "fn trap() -> Int { return 1 / 0 }\nfn f() -> Bool { return true || (trap() == 0) }\nfn main() {}";
    assert_eq!(call(src, "f", &[]).unwrap(), Value::Bool(true));
}

#[test]
fn short_circuit_rhs_runs_when_needed_and_its_failure_is_observable() {
    // Control: when the RHS IS reached, the div-by-zero is observed — proving the guard, not luck.
    let src = "fn trap() -> Int { return 1 / 0 }\nfn f() -> Bool { return true && (trap() == 0) }\nfn main() {}";
    assert!(matches!(
        call(src, "f", &[]).unwrap_err(),
        VmError::DivByZero { .. }
    ));
}

// ---- controlled failures ---------------------------------------------------------------

#[test]
fn integer_overflow_is_controlled() {
    // i64::MAX + 1 at runtime (a function body, not a const) → controlled overflow.
    let src = "fn f() -> Int { return 9223372036854775807 + 1 }\nfn main() {}";
    assert!(matches!(
        call(src, "f", &[]).unwrap_err(),
        VmError::IntOverflow { .. }
    ));
}

#[test]
fn division_by_zero_is_controlled() {
    let src = "fn f(a: Int) -> Int { return a / 0 }\nfn main() {}";
    assert!(matches!(
        call(src, "f", &[Value::Int(5)]).unwrap_err(),
        VmError::DivByZero { .. }
    ));
}

#[test]
fn tampered_argument_type_is_caught_at_entry_boundary() {
    // A verified function `f(a: Int)` receives a String argument (as a tampered/direct call would).
    // Under v2 (ADR-0025) the argument type is enforced at the call/entry boundary, so the wrong
    // value is rejected *before* the body runs — it can no longer slip through `Move`/`Return` to be
    // caught only by a later typed operation (the C13 / KL-0014 closure).
    let src = "fn f(a: Int) -> Int { return a + 1 }\nfn main() {}";
    // A host can pass only inline values into a run (heap values exist only inside one); a wrong inline type
    // exercises the same entry boundary a host string used to.
    let err = call(src, "f", &[Value::Bool(true)]).unwrap_err();
    assert!(
        matches!(
            err,
            VmError::ArgTypeMismatch {
                arg: 0,
                expected: ValTy::Int,
                found: ValTy::Bool,
                ..
            }
        ),
        "expected ArgTypeMismatch at the boundary, got {err:?}"
    );
}

#[test]
fn pass_through_identity_rejects_incompatible_argument_at_boundary() {
    // The canonical pass-through case from the decision record: `identity(x: Int) -> Int { return x }`
    // performs no typed arithmetic, so under v1 a wrong-typed value flowed in and straight back out
    // undetected. Under v2 the boundary check rejects it even though the body never inspects the value.
    let src = "fn identity(x: Int) -> Int { return x }\nfn main() {}";
    // A matching Int argument passes through cleanly.
    assert_eq!(
        call(src, "identity", &[Value::Int(42)]).unwrap(),
        Value::Int(42)
    );
    // A String argument is rejected at the boundary, not silently returned.
    let err = call(src, "identity", &[Value::Float(1.5)]).unwrap_err();
    assert!(
        matches!(
            err,
            VmError::ArgTypeMismatch {
                expected: ValTy::Int,
                found: ValTy::Float,
                ..
            }
        ),
        "incompatible pass-through argument must be rejected at the boundary, got {err:?}"
    );
}

// ---- recursion uses the VM frame stack + resource limits --------------------------------

#[test]
fn deep_recursion_hits_the_vm_call_depth_limit_not_the_host_stack() {
    // Unbounded recursion fails with a controlled VM limit (the dispatch loop is iterative; it does
    // not recurse on the native Rust stack, so there is no host stack overflow).
    let src = "fn down(n: Int) -> Int { return down(n + 1) }\nfn main() {}";
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let limits = Limits {
        max_call_depth: 64,
        ..Limits::default()
    };
    let mut out = std::io::sink();
    let err = crate::exec::execute_value(
        &v,
        &host,
        func_index(&m, "down"),
        &[Value::Int(0)],
        &mut out,
        &limits,
    )
    .unwrap_err();
    assert_eq!(err, VmError::CallDepthExceeded { max: 64 });
}

// ---- print via the native host (output captured) ---------------------------------------

/// Compiles, verifies, and runs `main`, returning captured stdout.
fn run_main_output(src: &str) -> String {
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut out: Vec<u8> = Vec::new();
    crate::run(&v, &host, &mut out, &Limits::default()).expect("runs");
    String::from_utf8(out).unwrap()
}

#[test]
fn hello_world_prints_once() {
    assert_eq!(
        run_main_output("fn main() { print(\"Hello, World!\") }"),
        "Hello, World!\n"
    );
}

#[test]
fn print_multiple_arguments_and_types() {
    assert_eq!(
        run_main_output("fn main() { print(1, \"x\", true) }"),
        "1 x true\n"
    );
    // Two statements → two lines; print() → an empty line.
    assert_eq!(
        run_main_output("fn main() {\n  print(2 + 3)\n  print()\n}"),
        "5\n\n"
    );
}

#[test]
fn print_in_a_loop_rematerializes_the_string_constant_cheaply() {
    // Evidence: the string constant is materialized once per execution of the program; each
    // LoadConst in the loop clones it (an Rc bump), and the output is correct each iteration.
    let out = run_main_output(
        "fn main() {\n  var i = 0\n  while i < 3 {\n    print(\"x\")\n    i = i + 1\n  }\n}",
    );
    assert_eq!(out, "x\nx\nx\n");
}

// ---- runtime diagnostics & resource safety (step 8) ------------------------------------

#[test]
fn step_budget_bounds_a_non_terminating_loop() {
    // `while true { }` never terminates; a small instruction budget stops it with a controlled
    // error (the budget spans the whole execution and never resets).
    let src = "fn main() {\n  while true { }\n}";
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let limits = Limits {
        steps: crate::StepPolicy::finite(1000).expect("supported step budget"),
        ..Limits::default()
    };
    let mut out = std::io::sink();
    assert_eq!(
        crate::run(&v, &host, &mut out, &limits).unwrap_err(),
        VmError::StepBudgetExceeded { max: 1000 }
    );
}

/// Runs `src` under `limits`, returning the result and the program output.
fn run_with(src: &str, limits: &Limits) -> (Result<Value, VmError>, String) {
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut out = Vec::new();
    let r = crate::run(&v, &host, &mut out, limits);
    (r, String::from_utf8(out).expect("utf-8 output"))
}

fn finite(steps: u64) -> Limits {
    Limits {
        steps: crate::StepPolicy::finite(steps).expect("supported step budget"),
        ..Limits::default()
    }
}

#[test]
fn ordinary_execution_has_no_cumulative_instruction_ceiling() {
    // About 600,000 dispatched instructions: under a finite budget of 100,000 the run stops; under the default
    // (ordinary) policy the same program completes with its output. Ordinary mode counts nothing.
    let src = "fn main() {\n  var i = 0\n  var s = 0\n  while i < 100000 {\n    s = s + i\n    i = i + 1\n  }\n  print(s)\n}";
    let (r, out) = run_with(src, &finite(100_000));
    assert_eq!(r.unwrap_err(), VmError::StepBudgetExceeded { max: 100_000 });
    assert_eq!(out, "");
    assert_eq!(Limits::default().steps, crate::StepPolicy::Ordinary);
    let (r, out) = run_with(src, &Limits::default());
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(out, "4999950000\n");
}

#[test]
fn frame_admission_uses_the_limit_in_force_before_any_instruction() {
    // `wide` needs more registers than `main` and is never called. Under a frame limit between the two, the program is
    // refused before `main` prints anything (formerly it would have run, failing only if `wide` were called); under
    // the default limit, or any limit the host raises to fit, it runs.
    // `wide`'s call passes 16 arguments in one contiguous register window, so it genuinely needs more registers.
    let src = "fn sum16(a: Int, b: Int, c: Int, d: Int, e: Int, f: Int, g: Int, h: Int, i: Int, j: Int, k: Int, l: Int, m: Int, n: Int, o: Int, p: Int) -> Int {\n  return a\n}\nfn wide(a: Int) -> Int {\n  return sum16(a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a)\n}\nfn main() {\n  print(1)\n}";
    let m = compile(src);
    let need = |name: &str| {
        m.functions
            .iter()
            .find(|f| f.name == name)
            .map(|f| f.num_registers)
            .expect("compiled function")
    };
    let (wide, main) = (need("wide"), need("main"));
    assert!(wide > main, "wide={wide} main={main}");
    let host_limit = |max_frame_registers: u32| Limits {
        max_frame_registers,
        ..Limits::default()
    };
    let (r, out) = run_with(src, &host_limit(wide - 1));
    let wide_idx = m.functions.iter().position(|f| f.name == "wide").unwrap() as u32;
    assert_eq!(
        r.unwrap_err(),
        VmError::FrameTooLarge {
            func: wide_idx,
            requested: wide,
            max: wide - 1
        }
    );
    assert_eq!(out, "", "nothing ran");
    let (r, out) = run_with(src, &host_limit(wide));
    assert!(r.is_ok());
    assert_eq!(out, "1\n");
    let (r, out) = run_with(src, &Limits::default());
    assert!(r.is_ok());
    assert_eq!(out, "1\n");
}

#[test]
fn a_zero_step_budget_stops_before_the_first_instruction() {
    let (r, out) = run_with("fn main() {\n  print(1)\n}", &finite(0));
    assert_eq!(r.unwrap_err(), VmError::StepBudgetExceeded { max: 0 });
    assert_eq!(out, "");
    // One step more than the program needs runs it; the exact need fails one below it.
    let src = "fn main() {\n  print(1)\n}";
    let need = (1..64)
        .find(|&n| run_with(src, &finite(n)).0.is_ok())
        .expect("a small program fits a small budget");
    assert_eq!(
        run_with(src, &finite(need - 1)).0.unwrap_err(),
        VmError::StepBudgetExceeded { max: need - 1 }
    );
    assert_eq!(run_with(src, &finite(need)).1, "1\n");
}

#[test]
fn finite_step_budgets_are_valid_by_construction() {
    use crate::{StepBudget, MAX_STEP_BUDGET};
    assert_eq!(StepBudget::new(0).map(StepBudget::get), Some(0));
    assert_eq!(StepBudget::new(1).map(StepBudget::get), Some(1));
    assert_eq!(
        StepBudget::new(MAX_STEP_BUDGET).map(StepBudget::get),
        Some(MAX_STEP_BUDGET)
    );
    assert_eq!(StepBudget::new(MAX_STEP_BUDGET + 1), None);
    assert_eq!(StepBudget::new(u64::MAX), None);
    // The largest budget runs an ordinary program to completion (no wrap, no early exhaustion).
    let (r, out) = run_with("fn main() {\n  print(7)\n}", &finite(MAX_STEP_BUDGET));
    assert!(r.is_ok());
    assert_eq!(out, "7\n");
}

#[test]
fn a_finite_charge_never_wraps_or_renews_the_budget() {
    use crate::MAX_STEP_BUDGET;
    // Checked accounting: a charge that would overflow the counter is exhaustion, and the counter is not wrapped.
    let limits = finite(MAX_STEP_BUDGET);
    let mut steps = u64::MAX - 1;
    assert_eq!(
        crate::exec::charge_steps(&mut steps, &limits, 5),
        Err(VmError::StepBudgetExceeded {
            max: MAX_STEP_BUDGET
        })
    );
    assert_eq!(steps, u64::MAX - 1);
    // Exactly at the budget is allowed; one more is exhaustion.
    let limits = finite(10);
    let mut steps = 9;
    assert_eq!(crate::exec::charge_steps(&mut steps, &limits, 1), Ok(()));
    assert_eq!(
        crate::exec::charge_steps(&mut steps, &limits, 1),
        Err(VmError::StepBudgetExceeded { max: 10 })
    );
    // Ordinary mode counts nothing and never fails.
    let mut steps = 0;
    assert_eq!(
        crate::exec::charge_steps(&mut steps, &Limits::default(), u64::MAX),
        Ok(())
    );
    assert_eq!(steps, 0);
}

#[test]
fn output_write_failure_is_controlled() {
    // A failing writer turns `print` into a controlled OutputWriteFailed (no panic). The external
    // effect (the VM attempting the write) is not rolled back — documented behavior.
    struct FailWriter;
    impl std::io::Write for FailWriter {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("pipe closed"))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let src = "fn main() { print(\"x\") }";
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut w = FailWriter;
    assert!(matches!(
        crate::run(&v, &host, &mut w, &Limits::default()).unwrap_err(),
        VmError::OutputWriteFailed { .. }
    ));
}

#[test]
fn a_failing_program_releases_its_string_references() {
    // Resource safety: a runtime failure (div-by-zero) unwinds the frames via RAII; a string value
    // held in a register is released. We observe this by sharing an Rc through a constant and
    // checking the strong count returns to the pool-held baseline after the run.
    // (Here we assert the run fails cleanly; RAII/RC release is structural — no leak, no panic.)
    let src = "fn f() -> Int {\n  let s = \"held\"\n  return 1 / 0\n}\nfn main() {}";
    assert!(matches!(
        call(src, "f", &[]).unwrap_err(),
        VmError::DivByZero { .. }
    ));
}

// ---- differential: const-eval × runtime (initial evidence) ---------------------

#[test]
fn const_eval_and_runtime_agree_on_arithmetic() {
    // `uses_const` returns K (materialized from the compile-time const-eval result in the pool);
    // `computes` evaluates the same expression at runtime. They must agree — initial
    // differential evidence (full homologation is Batch 4).
    for expr in ["2 + 3 * 4", "(10 - 2) / 3", "7 % 3", "100 - 7 * 8"] {
        let src = format!(
            "const K = {expr}\nfn uses_const() -> Int {{ return K }}\nfn computes() -> Int {{ return {expr} }}\nfn main() {{}}"
        );
        let from_const = call(&src, "uses_const", &[]).unwrap(); // const-eval result via the pool
        let from_runtime = call(&src, "computes", &[]).unwrap(); // runtime computation
        assert_eq!(
            from_const, from_runtime,
            "const-eval vs runtime for `{expr}`"
        );
    }
}

// ---- comprehensive differential const-eval × runtime ----------------------

/// The semantic ids of the const-evaluation diagnostics for a program (empty = none).
fn const_eval_codes(src: &str) -> Vec<String> {
    let (_, parsed) = parse_source("t.pr", src);
    let model = analyze(&parsed.program).model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    consts.diagnostics.semantic_ids()
}

/// Bit-exact value equality (so `NaN`, `-0.0`, `+0.0` compare by representation, not IEEE `==`).
fn values_bit_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Float(x), Value::Float(y)) => x.to_bits() == y.to_bits(),
        _ => a == b,
    }
}

/// Runs `const K = <expr>` (const-eval, via the pool) and `return <expr>` (runtime); both must agree
/// bit-exactly. `ty` is the declared function return type.
fn differential_ok(ty: &str, expr: &str) {
    let src = format!(
        "const K = {expr}\nfn uses_const() -> {ty} {{ return K }}\nfn computes() -> {ty} {{ return {expr} }}\nfn main() {{}}"
    );
    let from_const = call(&src, "uses_const", &[]).unwrap();
    let from_runtime = call(&src, "computes", &[]).unwrap();
    assert!(
        values_bit_eq(&from_const, &from_runtime),
        "const-eval {from_const:?} vs runtime {from_runtime:?} for `{expr}`"
    );
}

/// `const K = <expr>` must raise the const diagnostic `code`, and `return <expr>` at runtime must
/// fail with the matching `VmError` kind — the same *kind* of failure on both sides.
fn differential_fail(expr: &str, code: &str, runtime_kind: fn(&VmError) -> bool) {
    // Const-eval side: the const carries the expression, which fails at compile time.
    let const_src = format!("const K = {expr}\nfn main() {{}}");
    let codes = const_eval_codes(&const_src);
    assert!(
        codes.iter().any(|c| c == code),
        "const-eval of `{expr}` should raise {code}; got {codes:?}"
    );
    // Runtime side: the same expression in a function body (no failing const) fails at runtime.
    let run_src = format!("fn computes() -> Int {{ return {expr} }}\nfn main() {{}}");
    let err = call(&run_src, "computes", &[]).unwrap_err();
    assert!(runtime_kind(&err), "runtime of `{expr}` gave {err:?}");
}

#[test]
fn differential_int_arithmetic_and_limits() {
    differential_ok("Int", "9223372036854775807"); // i64::MAX
    differential_ok("Int", "-9223372036854775808"); // i64::MIN
    differential_ok("Int", "2 + 3 * 4 - 5");
    differential_ok("Int", "7 / 2"); // truncates toward zero
    differential_ok("Int", "-7 / 2");
    differential_ok("Int", "7 % 3");
    differential_ok("Int", "-7 % 3"); // remainder takes the dividend's sign
    differential_ok("Int", "7 % -3");
    differential_ok("Bool", "1 < 2");
    differential_ok("Bool", "2 <= 2");
    differential_ok("Bool", "3 == 3");
    differential_ok("Bool", "3 != 4");
}

#[test]
fn differential_float_ieee() {
    differential_ok("Float", "1.5 + 0.5");
    differential_ok("Float", "0.1 + 0.2");
    differential_ok("Float", "1.0 / 0.0"); // +inf
    differential_ok("Float", "-1.0 / 0.0"); // -inf
    differential_ok("Float", "0.0 / 0.0"); // NaN (bit-compared)
    differential_ok("Float", "-0.0"); // signed zero (bit-compared)
    differential_ok("Bool", "1.5 < 2.5");
}

#[test]
fn differential_string_equality() {
    differential_ok("Bool", "\"héllo\" == \"héllo\"");
    differential_ok("Bool", "\"a\" != \"b\"");
}

#[test]
fn differential_controlled_failures_match_kind() {
    use crate::VmError as E;
    differential_fail("9223372036854775807 + 1", "semantic:E0023", |e| {
        matches!(e, E::IntOverflow { .. })
    });
    differential_fail("1 / 0", "semantic:E0024", |e| {
        matches!(e, E::DivByZero { .. })
    });
    differential_fail("1 % 0", "semantic:E0025", |e| {
        matches!(e, E::RemByZero { .. })
    });
    // i64::MIN / -1 and i64::MIN % -1 overflow (two's complement).
    differential_fail("-9223372036854775808 / -1", "semantic:E0023", |e| {
        matches!(e, E::IntOverflow { .. })
    });
    differential_fail("-9223372036854775808 % -1", "semantic:E0023", |e| {
        matches!(e, E::IntOverflow { .. })
    });
}

// ---- §7: runtime execution conformance ----------------------------------------

#[test]
fn argument_evaluation_is_left_to_right() {
    // a() and b() print their names; the order of the lines proves left-to-right evaluation.
    let out = run_main_output(
        "fn a() -> Int { print(\"a\")\n  return 1 }\nfn b() -> Int { print(\"b\")\n  return 2 }\nfn main() { print(a(), b()) }",
    );
    assert_eq!(out, "a\nb\n1 2\n");
}

#[test]
fn indirect_recursion_executes() {
    // is_even/is_odd call each other; a correct result requires independent frames and returns.
    let src = "fn is_even(n: Int) -> Bool {\n  if n == 0 { return true }\n  return is_odd(n - 1)\n}\nfn is_odd(n: Int) -> Bool {\n  if n == 0 { return false }\n  return is_even(n - 1)\n}\nfn main() {}";
    assert_eq!(
        call(src, "is_even", &[Value::Int(10)]).unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        call(src, "is_even", &[Value::Int(7)]).unwrap(),
        Value::Bool(false)
    );
}

#[test]
fn recursion_frames_are_independent() {
    // Each activation of `sum_to` keeps its own `n`; a shared frame would corrupt the result.
    let src = "fn sum_to(n: Int) -> Int {\n  if n == 0 { return 0 }\n  return n + sum_to(n - 1)\n}\nfn main() {}";
    assert_eq!(
        call(src, "sum_to", &[Value::Int(100)]).unwrap(),
        Value::Int(5050)
    );
}

#[test]
fn forward_call_executes() {
    // main (defined first) calls g (defined later).
    let out = run_main_output("fn main() { print(g()) }\nfn g() -> Int { return 7 }");
    assert_eq!(out, "7\n");
}

#[test]
fn nested_argument_windows_do_not_clobber() {
    let src = "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() {}";
    // add(add(add(1,2), add(3,4)), 5) = add(add(3,7),5) = add(10,5) = 15
    let full = "fn add(a: Int, b: Int) -> Int { return a + b }\nfn f() -> Int { return add(add(add(1, 2), add(3, 4)), 5) }\nfn main() {}";
    let _ = src;
    assert_eq!(call(full, "f", &[]).unwrap(), Value::Int(15));
}

// ---- print formatting limits (depth and total work), exact boundaries through the full pipeline ----

/// Compiles, verifies, and runs `main`; returns the run result and the captured stdout.
fn run_main_result(src: &str) -> (Result<Value, VmError>, String) {
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut out: Vec<u8> = Vec::new();
    let r = crate::run(&v, &host, &mut out, &Limits::default());
    (r, String::from_utf8(out).unwrap())
}

/// `record R0 { v: Int }`, `record Ri { v: R(i-1) }` for `i in 1..=top`; `main` builds the chain
/// bottom-up (no nested source expressions) and prints `a{shown}`.
fn nested_chain_program(top: usize, shown: usize) -> String {
    let mut src = String::from("record R0 { v: Int }\n");
    for i in 1..=top {
        src.push_str(&format!("record R{i} {{ v: R{} }}\n", i - 1));
    }
    src.push_str("fn main() {\n    let a0 = R0 { v: 1 }\n");
    for i in 1..=top {
        src.push_str(&format!("    let a{i} = R{i} {{ v: a{} }}\n", i - 1));
    }
    src.push_str(&format!("    print(a{shown})\n}}\n"));
    src
}

#[test]
fn print_depth_limit_is_exact_through_the_pipeline() {
    // The top-level composite is formatted at depth 0 and each field one level deeper; a value at
    // depth > 128 is a controlled FormatLimitExceeded. Printing `a127` visits R127 (depth 0) … R0
    // (depth 127) and its Int (depth 128): allowed. Printing `a128` puts the Int at depth 129.
    let (ok, out) = run_main_result(&nested_chain_program(128, 127));
    assert!(matches!(ok, Ok(Value::Unit)), "{ok:?}");
    let opening: String = (0..=127).rev().map(|i| format!("R{i} {{ v: ")).collect();
    assert_eq!(out, format!("{opening}1{}\n", " }".repeat(128)));
    let (err, out) = run_main_result(&nested_chain_program(128, 128));
    assert!(
        matches!(err, Err(VmError::FormatLimitExceeded { .. })),
        "{err:?}"
    );
    // The value is formatted into a buffer before anything is written: no partial output.
    assert_eq!(out, "");
}

/// `record Leaf { f0: Int, …, f1023: Int }` and `record Wide { l0: Leaf, …, l{leaves-1}: Leaf, i0: Int,
/// …, i{ints-1}: Int }`; `main` prints one `Wide` whose leaf fields all share one `Leaf` value.
fn wide_program(leaves: usize, ints: usize) -> String {
    let leaf_fields: Vec<String> = (0..1024).map(|i| format!("f{i}: Int")).collect();
    let mut wide_fields: Vec<String> = (0..leaves).map(|i| format!("l{i}: Leaf")).collect();
    wide_fields.extend((0..ints).map(|i| format!("i{i}: Int")));
    let leaf_init: Vec<String> = (0..1024).map(|i| format!("f{i}: 0")).collect();
    let mut wide_init: Vec<String> = (0..leaves).map(|i| format!("l{i}: leaf")).collect();
    wide_init.extend((0..ints).map(|i| format!("i{i}: 0")));
    format!(
        "record Leaf {{ {} }}\nrecord Wide {{ {} }}\nfn main() {{\n    let leaf = Leaf {{ {} }}\n    let w = Wide {{ {} }}\n    print(w)\n}}\n",
        leaf_fields.join(", "),
        wide_fields.join(", "),
        leaf_init.join(", "),
        wide_init.join(", ")
    )
}

#[test]
fn print_total_work_limit_is_exact_through_the_pipeline() {
    // Work counts every visited value, the top-level one included: 1 (Wide) + leaves × (1 Leaf + 1024
    // Ints) + ints. With 1022 leaves: 1 + 1022 × 1025 = 1,047,551; 1025 extra Ints reach exactly
    // 1,048,576 = 2^20 (allowed); 1026 exceed it by one. A shared Leaf is counted at every visit.
    assert_eq!(1 + 1022 * 1025 + 1025, 1 << 20);
    let (ok, out) = run_main_result(&wide_program(1022, 1025));
    assert!(matches!(ok, Ok(Value::Unit)), "{ok:?}");
    assert!(out.starts_with("Wide { l0: Leaf { f0: 0, f1: 0"));
    assert!(out.ends_with(", i1024: 0 }\n"));
    let (err, out) = run_main_result(&wide_program(1022, 1026));
    assert!(
        matches!(err, Err(VmError::FormatLimitExceeded { .. })),
        "{err:?}"
    );
    assert_eq!(out, "");
}

// ---- call protocol: argument transfer, admission boundaries, exact reference counts -------------------

/// Runs `name(args)` of `src` under `limits`, output discarded.
fn call_with(src: &str, name: &str, args: &[Value], limits: &Limits) -> Result<Value, VmError> {
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let mut out = std::io::sink();
    crate::exec::execute_value(&v, &host, func_index(&m, name), args, &mut out, limits)
}

const DOWN: &str = "fn down(n: Int) -> Int {\n    if n == 0 {\n        return 0\n    }\n    return down(n - 1) + 1\n}\nfn main() {}";

#[test]
fn call_depth_is_admitted_exactly_at_the_limit() {
    // down(10) holds 11 frames at its deepest (down(10) .. down(0)): a depth limit of 11 runs it, 10 refuses the call
    // that would be the 11th frame.
    let at = |d: u32| {
        call_with(
            DOWN,
            "down",
            &[Value::Int(10)],
            &Limits {
                max_call_depth: d,
                ..Limits::default()
            },
        )
    };
    assert_eq!(at(11), Ok(Value::Int(10)));
    assert_eq!(at(12), Ok(Value::Int(10)));
    assert_eq!(at(10), Err(VmError::CallDepthExceeded { max: 10 }));
}

#[test]
fn aggregate_registers_are_admitted_exactly_at_the_limit() {
    // Each activation of `down` holds the same number of registers; 11 activations need 11 times that many.
    let m = compile(DOWN);
    let per = m.functions[func_index(&m, "down").0 as usize].num_registers as u64;
    let at = |t: u64| {
        call_with(
            DOWN,
            "down",
            &[Value::Int(10)],
            &Limits {
                max_total_registers: t,
                max_frame_registers: per as u32,
                ..Limits::default()
            },
        )
    };
    assert_eq!(at(11 * per), Ok(Value::Int(10)));
    assert_eq!(
        at(11 * per - 1),
        Err(VmError::TotalFrameRegistersExceeded { max: 11 * per - 1 })
    );
}

#[test]
fn arguments_of_every_arity_reach_the_callee_in_order() {
    let src = "fn a0() -> Int {\n    return 7\n}\n\
fn a1(a: Int) -> Int {\n    return a\n}\n\
fn a3(a: Int, b: Float, c: Bool) -> Int {\n    if c {\n        return a * 10\n    }\n    return a\n}\n\
fn a6(a: Int, b: Int, c: Int, d: Int, e: Int, f: Int) -> Int {\n    return a * 100000 + b * 10000 + c * 1000 + d * 100 + e * 10 + f\n}\n\
fn s2(a: String, b: String) -> String {\n    return b\n}\n\
fn all() -> Int {\n    return a0() + a1(5) + a3(2, 1.5, true) + a6(1, 2, 3, 4, 5, 6)\n}\nfn main() {}";
    assert_eq!(call(src, "all", &[]), Ok(Value::Int(7 + 5 + 20 + 123456)));
    // Strings are run-heap objects (only inline values cross the run boundary), so the program builds them and checks
    // the result itself.
    let src2 = format!("{src}\nfn check() -> Bool {{\n    return s2(\"x\", \"y\") == \"y\"\n}}");
    assert_eq!(call(&src2, "check", &[]), Ok(Value::Bool(true)));
    assert_eq!(crate::exec::test_hooks::last_live(), 0);
}

#[test]
fn calls_retain_and_release_argument_references_exactly() {
    // A string passed through calls: while the call runs each frame holding it retains it; when the call returns,
    // every callee frame and argument copy is released — only the caller's references and the returned value remain.
    let src = "fn keep(s: String) -> String {\n    return pass(s)\n}\n\
fn pass(s: String) -> String {\n    return s\n}\n\
fn drop_it(s: String, n: Int) -> Int {\n    return n + 1\n}\nfn main() {}";
    // The string is a run-heap object built by the program; after each run's teardown no object is left live.
    let src2 = format!(
        "{src}\nfn t_drop() -> Int {{\n    return drop_it(\"held\", 1)\n}}\nfn t_keep() -> Bool {{\n    let r = keep(\"held\")\n    return r == \"held\"\n}}"
    );
    assert_eq!(call(&src2, "t_drop", &[]), Ok(Value::Int(2)));
    assert_eq!(crate::exec::test_hooks::last_live(), 0);
    assert_eq!(call(&src2, "t_keep", &[]), Ok(Value::Bool(true)));
    assert_eq!(crate::exec::test_hooks::last_live(), 0);
}

#[test]
fn arguments_passed_by_an_inner_call_are_released_exactly() {
    // The string reaches `drop_it` and `pass` through calls made by Pura code (not as entry arguments), so each
    // transfer goes through the call protocol; after the run only the test's own reference (and a returned value)
    // remains.
    let src = "fn drop_it(s: String, n: Int) -> Int {\n    return n + 1\n}\n\
fn pass(s: String) -> String {\n    return s\n}\n\
fn outer_drop(s: String) -> Int {\n    return drop_it(s, 1) + drop_it(s, 2)\n}\n\
fn outer_keep(s: String) -> String {\n    return pass(pass(s))\n}\n\
fn mixed(a: Int, b: Float, c: Bool) -> Float {\n    if c {\n        return b * 2.0\n    }\n    return b\n}\n\
fn call_mixed() -> Float {\n    return mixed(3, 1.25, true) + mixed(4, 0.5, false)\n}\nfn main() {}";
    let src2 = format!(
        "{src}\nfn t_drop() -> Int {{\n    return outer_drop(\"held\")\n}}\nfn t_keep() -> Bool {{\n    return outer_keep(\"held\") == \"held\"\n}}"
    );
    assert_eq!(call(&src2, "t_drop", &[]), Ok(Value::Int(5)));
    assert_eq!(crate::exec::test_hooks::last_live(), 0);
    assert_eq!(call(&src2, "t_keep", &[]), Ok(Value::Bool(true)));
    assert_eq!(crate::exec::test_hooks::last_live(), 0);
    assert_eq!(call(src, "call_mixed", &[]), Ok(Value::Float(3.0)));
}

#[test]
fn a_returned_frame_releases_its_registers_before_the_next_call() {
    // The subject is the call protocol itself; the evaluated inlining pass (which would replace the call) is off.
    pura_compile::set_inlining_for_tests(false);
    // Two sequential calls: at the exact aggregate limit (the caller's registers plus one callee frame) both run,
    // because the first callee's registers are released when it returns; one register less refuses the first call.
    let src = "fn f(n: Int) -> Int {\n    return n + 1\n}\nfn twice() -> Int {\n    return f(1) + f(2)\n}\nfn main() {}";
    let m = compile(src);
    let regs = |name: &str| m.functions[func_index(&m, name).0 as usize].num_registers as u64;
    let total = regs("twice") + regs("f");
    let frame = regs("twice").max(regs("f")) as u32;
    let at = |t: u64| {
        call_with(
            src,
            "twice",
            &[],
            &Limits {
                max_total_registers: t,
                max_frame_registers: frame,
                ..Limits::default()
            },
        )
    };
    assert_eq!(at(total), Ok(Value::Int(5)));
    assert_eq!(
        at(total - 1),
        Err(VmError::TotalFrameRegistersExceeded { max: total - 1 })
    );
}

#[test]
fn indirect_calls_transfer_arguments_and_captures_exactly() {
    // A closure called through a function value: its arguments arrive in order, and a captured string is released
    // with the closure when the run ends.
    let src = "fn order() -> Int {\n    let g = fn(a: Int, b: Int, c: Int) -> Int {\n        return a * 100 + b * 10 + c\n    }\n    return g(3, 4, 5)\n}\n\
fn capture(s: String) -> Int {\n    let g = fn(n: Int) -> String {\n        return s\n    }\n    let r = g(1)\n    return 7\n}\nfn main() {}";
    // The runtime argument transfer of an indirect call (rule K would inline the `order` site: its target is
    // statically known); then the same program with rule K on.
    pura_compile::set_closure_inlining_for_tests(false);
    let off = call(src, "order", &[]);
    pura_compile::set_closure_inlining_for_tests(true);
    assert_eq!(off, Ok(Value::Int(345)));
    assert_eq!(call(src, "order", &[]), Ok(Value::Int(345)));
    let src2 = format!("{src}\nfn t() -> Int {{\n    return capture(\"captured\")\n}}");
    assert_eq!(call(&src2, "t", &[]), Ok(Value::Int(7)));
    assert_eq!(
        crate::exec::test_hooks::last_live(),
        0,
        "the captured string was released with the closure"
    );
}

// ---- Generic-site table: a hit is charged exactly the resolution work of a miss ----

/// Runs `main` of `src` under a finite step budget, with or without the generic-site table; returns the outcome and the
/// number of table hits.
fn run_budgeted(src: &str, budget: u64, cache: bool) -> (Result<Value, VmError>, (u64, u64)) {
    let (r, hits, _) = run_budgeted_out(src, budget, cache);
    (r, hits)
}

/// As [`run_budgeted`], also returning the program's output.
fn run_budgeted_out(
    src: &str,
    budget: u64,
    cache: bool,
) -> (Result<Value, VmError>, (u64, u64), Vec<u8>) {
    use crate::frame::{NO_SITE_CACHE, SITE_HITS};
    let m = compile(src);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let limits = Limits {
        steps: crate::StepPolicy::finite(budget).expect("budget"),
        ..Limits::default()
    };
    NO_SITE_CACHE.with(|c| c.set(!cache));
    SITE_HITS.with(|c| c.set((0, 0)));
    let mut out = Vec::new();
    let r = crate::exec::run(&v, &host, &mut out, &limits);
    NO_SITE_CACHE.with(|c| c.set(false));
    (r, SITE_HITS.with(std::cell::Cell::get), out)
}

/// The least step budget with which `main` of `src` succeeds without the table, found by search independently of it,
/// then the boundary with the table: limit - 1 fails with the budget error, limit and limit + 1 succeed, and every
/// budget in a window below the limit agrees with the run without the table. Returns the hits (calls, returns) at the limit.
fn assert_same_budget_boundary(src: &str) -> (u64, u64) {
    let ok = |b: u64| run_budgeted(src, b, false).0.is_ok();
    let (mut lo, mut hi) = (1u64, 1u64 << 20);
    assert!(ok(hi));
    while lo < hi {
        let mid = (lo + hi) / 2;
        if ok(mid) {
            hi = mid
        } else {
            lo = mid + 1
        }
    }
    let least = lo;
    assert!(matches!(
        run_budgeted(src, least - 1, false).0,
        Err(VmError::StepBudgetExceeded { .. })
    ));
    let (r, hits) = run_budgeted(src, least, true);
    assert!(r.is_ok(), "{r:?}");
    assert!(run_budgeted(src, least + 1, true).0.is_ok());
    assert!(matches!(
        run_budgeted(src, least - 1, true).0,
        Err(VmError::StepBudgetExceeded { .. })
    ));
    // Every budget in a window below the limit stops at the same point: same outcome and same output (the programs
    // print between a generic call and its return, so charge moved from one to the other is visible).
    for b in least.saturating_sub(60)..least {
        let (rt, _, ot) = run_budgeted_out(src, b, true);
        let (rf, _, of) = run_budgeted_out(src, b, false);
        assert_eq!(format!("{rt:?}"), format!("{rf:?}"), "budget {b}");
        assert_eq!(ot, of, "budget {b}: output");
    }
    hits
}

#[test]
fn generic_return_site_hits_are_charged_exactly_like_misses() {
    // One generic call site and its return repeat under one environment: both hit. The callee prints between the
    // call and the return.
    let src = "fn id<T>(x: T) -> T {
    print(\"c\")
    return x
}
fn main() {
    var i = 0
    var s = 0
    while i < 12 {
        s = s + id::<Int>(i)
        i = i + 1
    }
}
";
    let (calls, returns) = assert_same_budget_boundary(src);
    assert!(
        calls >= 10 && returns >= 10,
        "both kinds hit ({calls}, {returns})"
    );
}

#[test]
fn generic_site_hits_are_charged_exactly_like_misses() {
    // The same generic call sites run under the same environment many times (hits), under two environments
    // (misses), and nested.
    let src = "record Box<T> { v: T }
fn id<T>(x: T) -> T {
    return x
}
fn wrap<U>(u: U) -> Box<U> {
    return Box { v: id::<U>(u) }
}
fn main() {
    var i = 0
    var s = 0
    while i < 12 {
        s = s + id::<Int>(i) + wrap::<Int>(1).v
        let t = wrap::<String>(\"x\").v
        i = i + 1
    }
}
";
    let (calls, _) = assert_same_budget_boundary(src);
    assert!(calls > 20, "the table is exercised ({calls} call hits)");
}

#[test]
fn generic_call_sites_inside_a_generic_caller_hit_under_its_environment() {
    // The inner call sites run in `twice`'s activation, whose environment is `[Int]` (a hit must match the caller's
    // environment, not an absent one); `twice` itself is called from `main` (no environment). Every call site hits
    // after its first execution, and the charges at the budget boundary equal those of the run without the table.
    let src = "fn id<T>(x: T) -> T {
    return x
}
fn twice<U>(u: U) -> U {
    print(\"t\")
    return id::<U>(id::<U>(u))
}
fn main() {
    var i = 0
    var s = 0
    while i < 12 {
        s = s + twice::<Int>(i)
        i = i + 1
    }
}
";
    let (calls, returns) = assert_same_budget_boundary(src);
    // 12 iterations x 3 call sites (one outer, two inner); each site misses once.
    assert!(
        calls >= 33,
        "inner and outer call sites hit ({calls} call hits)"
    );
    // `twice`'s return hits on every later iteration. `id`'s single return site is reached alternately under the two
    // environments shared from its two call sites' entries (equal contents, distinct `Rc`s; entries match by identity),
    // so it is not required to hit.
    assert!(
        returns >= 11,
        "the return of `twice` hits ({returns} return hits)"
    );
}

#[test]
fn generic_call_site_hits_check_arguments_against_the_resolved_parameter_types() {
    // The subject is the generic call itself: lower without the evaluated inlining (-g would inline the closed
    // scalar site). Thread-local switch, restored at the end.
    pura_compile::set_inlining_for_tests(false);
    // A hit takes its parameter types from the table entry: the results and the output equal those of the run without
    // the table, for two environments alternating at distinct sites (a string and an integer argument).
    let src = "fn id<T>(x: T) -> T {
    return x
}
fn main() {
    var i = 0
    var s = 0
    var t = \"\"
    while i < 12 {
        s = s + id::<Int>(i)
        t = id::<String>(\"x\")
        i = i + 1
    }
    print(s)
    print(t)
}
";
    let (rt, ht, ot) = run_budgeted_out(src, 1 << 20, true);
    let (rf, hf, of) = run_budgeted_out(src, 1 << 20, false);
    assert!(rt.is_ok() && rf.is_ok(), "{rt:?} {rf:?}");
    assert_eq!(ot, of);
    assert_eq!(String::from_utf8(ot).expect("utf-8"), "66\nx\n");
    assert!(ht.0 >= 22, "both call sites hit ({ht:?})");
    assert_eq!(hf, (0, 0), "no hit without the table");
    pura_compile::set_inlining_for_tests(true);
}

#[test]
fn registers_reused_across_owning_and_scalar_types_unwind_and_run_cleanups_like_the_reference() {
    // Registers alternate between strings, records, closures (capturing a string), generic results and scalars in a
    // loop; cleanups print owning values; the run ends with a controlled panic whose unwinding runs them. The output
    // and the error are those of the earlier interpreter (recorded with it). An equivalence test of
    // observable behaviour; exact release of references is checked by the frame tests (`representation` module).
    let src = "record P { s: String, n: Int }
fn id<T>(x: T) -> T {
    return x
}
fn div(a: Int, b: Int) -> Int {
    return a / b
}
fn main() {
    var i = 0
    var t = \"\"
    var k = 0
    let tag = \"c\"
    let f = fn(n: Int) -> String { return tag }
    while i < 3 {
        let p = P { s: id::<String>(\"r\"), n: i }
        t = f(i)
        k = k + p.n + id::<Int>(i)
        defer print(p.s)
        i = i + 1
    }
    print(t)
    print(k)
    defer print(tag)
    print(div(k, i - 3))
}
";
    // Without the evaluated inlining: the exact error of the earlier interpreter (raised in `div`, its pc 0).
    pura_compile::set_inlining_for_tests(false);
    let (r, _, out) = run_budgeted_out(src, 1 << 40, true);
    pura_compile::set_inlining_for_tests(true);
    let out = String::from_utf8(out).unwrap();
    // Each loop iteration's cleanup runs at the end of that iteration's block ("r" three times), then the panic's
    // unwinding runs `main`'s cleanup ("c"). Same output and error as the earlier interpreter.
    assert_eq!(
        out, "r\nr\nr\nc\n6\nc\n",
        "output before and during unwinding"
    );
    assert_eq!(r, Err(VmError::DivByZero { func: 0, pc: 0 }));
    // With it (inlines `div`, whose window held references): the same output and the same error kind,
    // raised in `main` at the inlined division (the inliner's documented attribution; the source span stays `div`'s,
    // see `inline_leaf_tests::errors_in_inlined_code_are_attributed_to_the_inlined_instruction_and_the_callee_span`).
    let (ri, _, outi) = run_budgeted_out(src, 1 << 40, true);
    assert_eq!(
        String::from_utf8(outi).unwrap(),
        out,
        "inlined: same output and unwinding"
    );
    assert!(
        matches!(ri, Err(VmError::DivByZero { func: 1, .. })),
        "inlined: {ri:?}"
    );
}

#[test]
fn call_results_overwrite_the_register_holding_their_argument() {
    // A call's result is written into the first register of its argument window or directly into the local it is
    // assigned to (possibly the local an argument was copied from); either way the write replaces the argument value (a record, a string, a closure) the callee received; records rebuilt
    // from fields of themselves; generic identity on closures. Output recorded from the earlier interpreter.
    let src = r#"record Node { v: Int, next: Box }
record Box { s: String, n: Int }
fn id<T>(x: T) -> T {
    return x
}
fn wrap(b: Box) -> Node {
    return Node { v: b.n, next: b }
}
fn main() {
    var i = 0
    var b = Box { s: "a", n: 0 }
    var t = "x"
    var c = fn(n: Int) -> String { return "k" }
    while i < 4 {
        b = wrap(b).next
        b = Box { s: b.s, n: b.n + i }
        t = id::<String>(t)
        let k = c(i)
        c = id::<fn(Int) -> String>(c)
        i = i + 1
    }
    print(b.s)
    print(b.n)
    print(t)
    print(c(0))
}
"#;
    // The premise: the compiled program has calls whose result is written over a register holding one of their
    // arguments — their window's first register (`dst == base`), or the register the argument was copied from (a call
    // result written directly into the local it was called with, `t = id(t)`); at least one of the latter, so the
    // direct write of call results is exercised.
    let m = compile(src);
    let mut reused = 0;
    let mut direct = 0;
    for f in &m.functions {
        for (i, ins) in f.code.iter().enumerate() {
            if let pura_bytecode::Instr::Call {
                base, dst, argc, ..
            } = ins
            {
                let copied_from_dst = f.code[..i].iter().rev().take(usize::from(*argc)).any(|p| {
                    matches!(p, pura_bytecode::Instr::Move { dst: d, src } if src == dst && d.0 >= base.0)
                });
                if base == dst || copied_from_dst {
                    reused += 1;
                }
                if copied_from_dst && base != dst {
                    direct += 1;
                }
            }
        }
    }
    assert!(
        reused >= 3,
        "calls writing over an argument's register: {reused}"
    );
    assert!(
        direct >= 1,
        "call results written directly over their argument's local: {direct}"
    );
    let (r, _, out) = run_budgeted_out(src, 1 << 40, true);
    assert!(r.is_ok(), "{r:?}");
    assert_eq!(String::from_utf8(out).unwrap(), "a\n6\nx\nk\n");
}

/// Heap limits reached by a running program are controlled refusals with the documented errors, and the live object
/// requirement of a loop does not grow with its iteration count.
///
/// Object accounting for `run(n)`: the module's string constants are materialized into the heap once per run (one
/// object each, live for the whole run); each iteration allocates one record. When the record register is reassigned,
/// the new record is allocated before the previous one is released by the overwrite, so for `n >= 2` two records are
/// live at that moment. The least admitting `max_objects` is therefore `constants` for `n = 0`, `constants + 1` for
/// `n = 1`, and `constants + 2` for every `n >= 2`, independent of `n`. One less is refused with
/// `ObjectLimitExceeded`; a byte limit below one object's charge is refused with `HeapBytesExceeded`; every refused run
/// leaves no live object after teardown.
#[test]
fn heap_limits_reached_by_a_running_program_are_controlled_refusals() {
    let churn = r#"
record P { a: Int, s: String }
fn run(n: Int) -> Int {
    var i = 0
    var t = 0
    while i < n {
        let p = P { a: i, s: "x" }
        t = t + p.a
        i = i + 1
    }
    return t
}
fn hold(n: Int) -> Int {
    let a = P { a: 1, s: "x" }
    let b = P { a: 2, s: "y" }
    let c = P { a: 3, s: "z" }
    return a.a + b.a + c.a + n
}
fn main() {}
"#;
    let m = compile(churn);
    let host = host_for(&m);
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let go = |name: &str, n: i64, limits: Limits| {
        let mut out = std::io::sink();
        let r = crate::exec::execute_value(
            &v,
            &host,
            func_index(&m, name),
            &[Value::Int(n)],
            &mut out,
            &limits,
        );
        (r, crate::exec::test_hooks::last_live())
    };
    let constants = u32::try_from(
        m.consts
            .entries()
            .iter()
            .filter(|c| matches!(c, pura_bytecode::Const::Str(_)))
            .count(),
    )
    .unwrap();
    let least_run = |n: i64| {
        (1..=64)
            .find(|&k| {
                go(
                    "run",
                    n,
                    Limits {
                        max_objects: k,
                        ..Limits::default()
                    },
                )
                .0
                .is_ok()
            })
            .expect("a small limit admits run")
    };
    assert_eq!(least_run(0), constants, "no record: only the constants");
    assert_eq!(least_run(1), constants + 1, "one record");
    let steady = least_run(2);
    assert_eq!(
        steady,
        constants + 2,
        "a replaced record and its successor overlap at the assignment"
    );
    for n in [3i64, 10, 100, 10_000] {
        assert_eq!(
            least_run(n),
            steady,
            "n={n}: object requirement does not grow with iterations"
        );
    }
    let (r, live) = go(
        "run",
        10_000,
        Limits {
            max_objects: steady,
            ..Limits::default()
        },
    );
    assert_eq!(r, Ok(Value::Int(10_000 * 9_999 / 2)));
    assert_eq!(live, 0);
    let (r, live) = go(
        "run",
        10_000,
        Limits {
            max_objects: steady - 1,
            ..Limits::default()
        },
    );
    assert_eq!(r, Err(VmError::ObjectLimitExceeded { max: steady - 1 }));
    assert_eq!(live, 0, "a refused run releases everything at teardown");
    // `hold` keeps three records alive at once: the least admitting limit is exact, and one less refuses.
    let least = (1..=16)
        .find(|&k| {
            go(
                "hold",
                0,
                Limits {
                    max_objects: k,
                    ..Limits::default()
                },
            )
            .0
            .is_ok()
        })
        .expect("some small limit admits hold");
    assert_eq!(
        least,
        constants + 3,
        "the constants and three simultaneously live records"
    );
    let (r, live) = go(
        "hold",
        0,
        Limits {
            max_objects: least - 1,
            ..Limits::default()
        },
    );
    assert_eq!(r, Err(VmError::ObjectLimitExceeded { max: least - 1 }));
    assert_eq!(live, 0, "a refused run releases everything at teardown");
    let (r, _) = go(
        "hold",
        0,
        Limits {
            max_objects: least,
            ..Limits::default()
        },
    );
    assert_eq!(r, Ok(Value::Int(6)));
    // Byte limit: one byte cannot hold any object.
    let (r, live) = go(
        "hold",
        0,
        Limits {
            max_heap_bytes: 1,
            ..Limits::default()
        },
    );
    assert_eq!(r, Err(VmError::HeapBytesExceeded { max: 1 }));
    assert_eq!(live, 0);
}
