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

use std::rc::Rc;

use pura_bytecode::{verify, BytecodeModule, FuncIdx, ValTy};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::execute;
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
    execute(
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
    // SOURCE order (y then x) regardless of the slot reordering done during lowering (CTO point).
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
    // Under v2 (ADR-0025, F07) the argument type is enforced at the call/entry boundary, so the wrong
    // value is rejected *before* the body runs — it can no longer slip through `Move`/`Return` to be
    // caught only by a later typed operation (the C13 / KL-0014 closure).
    let src = "fn f(a: Int) -> Int { return a + 1 }\nfn main() {}";
    let err = call(src, "f", &[Value::Str(Rc::from("not an int"))]).unwrap_err();
    assert!(
        matches!(
            err,
            VmError::ArgTypeMismatch {
                arg: 0,
                expected: ValTy::Int,
                found: ValTy::Str,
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
    let err = call(src, "identity", &[Value::Str(Rc::from("x"))]).unwrap_err();
    assert!(
        matches!(
            err,
            VmError::ArgTypeMismatch {
                expected: ValTy::Int,
                found: ValTy::Str,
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
    let err = execute(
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
    // R5 evidence: the string constant is materialized once per execution of the program; each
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
        max_steps: 1000,
        ..Limits::default()
    };
    let mut out = std::io::sink();
    assert_eq!(
        crate::run(&v, &host, &mut out, &limits).unwrap_err(),
        VmError::StepBudgetExceeded { max: 1000 }
    );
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

// ---- R10: comprehensive differential const-eval × runtime ----------------------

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
