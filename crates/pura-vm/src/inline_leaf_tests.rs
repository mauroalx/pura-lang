//! Evaluated inlining of small scalar leaf functions (`pura_compile` inlining pass). Each program is lowered
//! with the pass enabled and disabled (`set_inlining_for_tests`) and run in the same binary. Required: equal output and
//! equal result kind; the inlined module has no call left to the inlined function (the pass ran); the step totals obey
//! the specified rule exactly (an inlined execution no longer charges the call's step, its `argc` argument-window steps
//! and the return's step, and charges the result `Move`/`Jump` it executes); errors are attributed to the inlined
//! instruction, whose source span is the callee expression's. The negative cases prove the criteria exclude recursive,
//! generic, closure, non-leaf, looping, non-scalar and oversized functions.

use pura_bytecode::{verify, BytecodeModule, FuncIdx, Instr};
use pura_compile::{evaluate_consts, lower_module, set_inlining_for_tests, LowerResult};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::{Limits, NativeHost, StepBudget, StepPolicy};

/// Restores the pass switch when dropped.
struct Inl;
impl Drop for Inl {
    fn drop(&mut self) {
        set_inlining_for_tests(true);
    }
}

fn lower(src: &str, inline: bool) -> LowerResult {
    let _g = Inl;
    set_inlining_for_tests(inline);
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(
        !a.diagnostics.has_errors(),
        "analysis: {:?}\n{src}",
        a.diagnostics.semantic_ids()
    );
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    assert!(!consts.diagnostics.has_errors(), "const-eval: {src}");
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r
}

fn finite(n: u64) -> StepPolicy {
    StepPolicy::Finite(StepBudget::new(n).expect("within the supported budget"))
}

fn run(m: &BytecodeModule, limits: &Limits) -> (String, String) {
    let host = NativeHost::standard();
    let reg = host.registry();
    let v = verify(m, &reg).unwrap_or_else(|e| panic!("verifies: {e:?}"));
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let mut out: Vec<u8> = Vec::new();
    let res = crate::exec::execute_value(&v, &host, FuncIdx(main), &[], &mut out, limits);
    (format!("{res:?}"), String::from_utf8(out).expect("utf-8"))
}

/// The exact step total of a completing program: the smallest budget that completes with `reference`; one less fails.
fn steps(m: &BytecodeModule, reference: &(String, String)) -> u64 {
    let ok = |x: u64| {
        run(
            m,
            &Limits {
                steps: finite(x),
                ..Limits::default()
            },
        ) == *reference
    };
    let (mut lo, mut hi) = (0u64, 1u64 << 24);
    assert!(ok(hi));
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ok(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let below = run(
        m,
        &Limits {
            steps: finite(lo - 1),
            ..Limits::default()
        },
    );
    assert!(
        below.0.contains("StepBudgetExceeded"),
        "one step less fails on the budget: {below:?}"
    );
    lo
}

fn calls_to(m: &BytecodeModule, name: &str) -> usize {
    let g = m
        .functions
        .iter()
        .position(|f| f.name == name)
        .expect("function") as u32;
    m.functions
        .iter()
        .flat_map(|f| f.code.iter())
        .filter(|i| matches!(i, Instr::Call { func, .. } if func.0 == g))
        .count()
}

/// The emitted result instructions of inlined sites (a `Move` per `Return` whose source is not the call's `dst`, a
/// `Jump` per non-final `Return`), counted in `main` as the difference to the callee body.
#[test]
fn a_scalar_leaf_is_inlined_with_equal_output_and_the_specified_step_rule() {
    // `add` (2 parameters, body: IntArith + Return) is called once per iteration, 50 times.
    let src = "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() {\n var i = 0\n var s = 0\n while i < 50 { s = add(s, i)\n i = i + 1 }\n print(s)\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(
        calls_to(&off.module, "add"),
        1,
        "the unlowered program calls `add`"
    );
    assert_eq!(calls_to(&on.module, "add"), 0, "the pass inlined the call");
    let ron = run(&on.module, &Limits::default());
    let roff = run(&off.module, &Limits::default());
    assert_eq!(ron, roff, "same result and output");
    assert_eq!(ron.1, "1225\n");
    // The step rule, derived independently from the call protocol: per call, the call path charges Call (1) + argc (2)
    // + the body (IntArith 1) + Return (1) = 5; the inlined site charges IntArith (1) + the result Move (1, present
    // unless the call's dst is the callee's result register, never the case here since `dst` is `s`'s register).
    let main_on = &on.module.functions[on
        .module
        .functions
        .iter()
        .position(|f| f.name == "main")
        .unwrap()];
    let main_off = &off.module.functions[off
        .module
        .functions
        .iter()
        .position(|f| f.name == "main")
        .unwrap()];
    // The inlined site replaced 1 Call by IntArith + Move (the body has a single, final Return: no Jump).
    assert_eq!(
        main_on.code.len(),
        main_off.code.len() + 1,
        "one call → two instructions"
    );
    let s_on = steps(&on.module, &ron);
    let s_off = steps(&off.module, &roff);
    assert_eq!(
        s_off - s_on,
        50 * (5 - 2),
        "the specified step rule (on {s_on}, off {s_off})"
    );
}

#[test]
fn errors_in_inlined_code_are_attributed_to_the_inlined_instruction_and_the_callee_span() {
    let src = "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() { print(add(9223372036854775807, 1)) }\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(calls_to(&on.module, "add"), 0);
    let (ron, _) = run(&on.module, &Limits::default());
    let (roff, _) = run(&off.module, &Limits::default());
    assert!(
        ron.contains("IntOverflow") && roff.contains("IntOverflow"),
        "{ron} / {roff}"
    );
    // Without inlining: `add` (function 0), pc 0. With inlining: `main`, at the inlined IntArith's pc.
    let main = on
        .module
        .functions
        .iter()
        .position(|f| f.name == "main")
        .unwrap();
    let pc = on.module.functions[main]
        .code
        .iter()
        .position(|i| matches!(i, Instr::IntArith { .. }))
        .expect("the inlined add");
    assert!(ron.contains(&format!("func: {main}, pc: {pc}")), "{ron}");
    // Its span is the callee expression `a + b`.
    let span = on
        .source_map
        .function_spans(FuncIdx(main as u32))
        .and_then(|s| s.span(pc))
        .expect("span of the inlined instruction");
    assert_eq!(&src[span.lo as usize..span.hi as usize], "a + b");
}

/// Origin table: every instruction of a rewritten function maps to its pre-inlining coordinate. The inlined
/// `IntArith` maps to the callee's own instruction (the coordinate the same fault has without the pass); the caller's own
/// instructions map to their pre-inlining positions; a function the pass leaves unchanged maps to itself; and the
/// table is consistent (`SourceMap::validate`).
#[test]
fn the_origin_table_maps_inlined_and_shifted_instructions_to_their_pre_inlining_coordinates() {
    let src = "fn add(a: Int, b: Int) -> Int { return a + b }\nfn main() {\n var i = 0\n var s = 0\n while i < 50 { s = add(s, i)\n i = i + 1 }\n print(s)\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(calls_to(&on.module, "add"), 0, "the pass inlined the call");
    let main = on
        .module
        .functions
        .iter()
        .position(|f| f.name == "main")
        .unwrap();
    let add = on
        .module
        .functions
        .iter()
        .position(|f| f.name == "add")
        .unwrap();
    let code = &on.module.functions[main].code;
    let pc = code
        .iter()
        .position(|i| matches!(i, Instr::IntArith { .. }))
        .expect("the inlined add");
    let add_pc = off.module.functions[add]
        .code
        .iter()
        .position(|i| matches!(i, Instr::IntArith { .. }))
        .unwrap();
    assert_eq!(
        on.source_map.origin(FuncIdx(main as u32), pc),
        (add as u32, add_pc as u32),
        "the inlined instruction's origin is the callee's instruction"
    );
    // Every non-inlined instruction of `main` maps to a `main` instruction of the same kind in the un-inlined code.
    let off_main = &off.module.functions[main].code;
    for (k, i) in code.iter().enumerate() {
        let (of, op) = on.source_map.origin(FuncIdx(main as u32), k);
        if of == main as u32 {
            let orig = &off_main[op as usize];
            assert_eq!(
                std::mem::discriminant(i),
                std::mem::discriminant(orig),
                "main pc {k} maps to un-inlined pc {op}"
            );
        }
    }
    // The un-inlined `main` has one more instruction kind at the site (the `Call`) that no origin names.
    assert!(off_main.iter().any(|i| matches!(i, Instr::Call { .. })));
    assert_eq!(
        on.source_map.origin(FuncIdx(add as u32), 0),
        (add as u32, 0),
        "unchanged function"
    );
    let source_len = u32::try_from(src.len()).unwrap();
    assert_eq!(on.source_map.validate(&on.module, source_len), Ok(()));
}

#[test]
fn a_constant_result_and_many_arguments_are_inlined() {
    // The call16 shape: 16 arguments, constant result. The argument loads stay; the call, its 16 argument-window steps,
    // and the return are replaced by the constant load and the result move.
    let params: Vec<String> = (0..16).map(|i| format!("a{i}: Int")).collect();
    let args: Vec<String> = (1..=16).map(|i| i.to_string()).collect();
    let src = format!(
        "fn c16({}) -> Int {{ return 16 }}\nfn main() {{\n var i = 0\n var s = 0\n while i < 20 {{ s = s + c16({})\n i = i + 1 }}\n print(s)\n}}\n",
        params.join(", "),
        args.join(", ")
    );
    let on = lower(&src, true);
    let off = lower(&src, false);
    assert_eq!(calls_to(&on.module, "c16"), 0);
    let ron = run(&on.module, &Limits::default());
    assert_eq!(ron, run(&off.module, &Limits::default()));
    assert_eq!(ron.1, "320\n");
    // Per call: off = Call 1 + argc 16 + LoadConst 1 + Return 1 = 19; on = LoadConst 1 + Move 1 = 2.
    assert_eq!(steps(&off.module, &ron) - steps(&on.module, &ron), 20 * 17);
}

#[test]
fn a_multi_return_leaf_jumps_past_the_inlined_code() {
    let src = "fn mx(a: Int, b: Int) -> Int { if a > b { return a } return b }\nfn main() {\n var i = 0\n var s = 0\n while i < 10 { s = s + mx(i, 5)\n i = i + 1 }\n print(s)\n}\n";
    let on = lower(src, true);
    let off = lower(src, false);
    assert_eq!(calls_to(&on.module, "mx"), 0);
    let ron = run(&on.module, &Limits::default());
    assert_eq!(ron, run(&off.module, &Limits::default()));
    assert_eq!(
        ron.1,
        format!("{}\n", (0..10).map(|i: i64| i.max(5)).sum::<i64>())
    );
}

#[test]
fn the_criteria_exclude_recursive_generic_closure_nonleaf_loop_nonscalar_and_large_functions() {
    let cases: [(&str, &str); 7] = [
        ("fib", "fn fib(n: Int) -> Int { if n < 2 { return n } return fib(n - 1) + fib(n - 2) }\nfn main() { print(fib(10)) }\n"),
        // A generic leaf at a site whose type argument is not a scalar primitive (-g inlines only closed scalar sites).
        ("identity", "fn identity<T>(x: T) -> T { return x }\nfn main() { print(identity(\"a\")) }\n"),
        ("outer", "fn inner(x: Int) -> Int { return x + 1 }\nfn outer(x: Int) -> Int { return inner(x) * 2 }\nfn main() { print(outer(3)) }\n"),
        ("looped", "fn looped(n: Int) -> Int { var i = 0\n while i < n { i = i + 1 }\n return i }\nfn main() { print(looped(3)) }\n"),
        ("named", "fn named(s: String) -> Int { return 1 }\nfn main() { print(named(\"x\")) }\n"),
        ("printer", "fn printer(x: Int) -> Int { print(x)\n return x }\nfn main() { print(printer(3)) }\n"),
        ("big", "fn big(x: Int) -> Int { return x + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13 }\nfn main() { print(big(0)) }\n"),
    ];
    for (name, src) in cases {
        let on = lower(src, true);
        let off = lower(src, false);
        assert!(calls_to(&on.module, name) > 0, "{name} must not be inlined");
        assert_eq!(on.module.functions.len(), off.module.functions.len());
        assert_eq!(
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default()),
            "{name}"
        );
    }
    // `inner` (a leaf) is inlined into `outer`; `outer` (it calls) is not inlined into `main`.
    let on = lower(cases[2].1, true);
    assert_eq!(
        calls_to(&on.module, "inner"),
        0,
        "the leaf `inner` is inlined into `outer`"
    );
    // A closure is never a direct `Call` target, so the leaf rule never inlines it (rule K inlines such a
    // site through its statically known target; it is off here and tested in `inline_closure_site_tests`).
    let src = "fn main() {\n let f = fn(x: Int) -> Int { return x + 1 }\n print(f(1))\n}\n";
    pura_compile::set_closure_inlining_for_tests(false);
    let on = lower(src, true);
    pura_compile::set_closure_inlining_for_tests(true);
    assert!(on
        .module
        .functions
        .iter()
        .flat_map(|f| f.code.iter())
        .any(|i| matches!(i, Instr::CallIndirect { .. })));
    assert_eq!(run(&on.module, &Limits::default()).1, "2\n");
}

#[test]
fn inlining_at_the_frame_guard_never_grows_a_frame_past_the_guard_or_its_own_size() {
    // `main` holds N locals (frame near 256 registers) and calls `bump` in a loop: with inlining on, the frame never needs
    // more than max(256, the registers it needs without inlining) (criterion I5), and the program's output is unchanged.
    for n in [240u32, 248, 250, 251, 252, 256, 300] {
        let mut src = String::from("fn bump(x: Int) -> Int {\n    return x + 1\n}\nfn main() {\n");
        for k in 1..=n {
            src += &format!("    let a{k} = {k}\n");
        }
        src += &format!("    var i = 0\n    var s = 0\n    while i < 30 {{\n        s = bump(s)\n        i = i + 3\n    }}\n    print(s + i + a1 + a{n})\n}}\n");
        let (on, off) = (lower(&src, true), lower(&src, false));
        let regs = |r: &LowerResult| {
            r.module.functions[r
                .module
                .functions
                .iter()
                .position(|f| f.name == "main")
                .unwrap()]
            .num_registers
        };
        assert!(
            regs(&on) <= regs(&off).max(256),
            "N = {n}: {} > max(256, {})",
            regs(&on),
            regs(&off)
        );
        let (a, b) = (
            run(&on.module, &Limits::default()),
            run(&off.module, &Limits::default()),
        );
        assert_eq!(a, b, "N = {n}: same result and output");
        assert!(a.0.starts_with("Ok"), "N = {n}: {a:?}");
    }
}
