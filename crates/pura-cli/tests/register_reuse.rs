//! Programs whose registers are reused or written directly (chains of operators and field accesses, field-path
//! assignments, values written into their binding, constants loaded once before a loop): each one prints exactly what
//! its source means, including when a destination is also an operand, across joins, loop back edges, closures, calls,
//! copy-on-write values and cleanups.

use pura_cli::{compile_path_to_bytecode, run_source_with, RunArgs, RunOptions};

fn run(src: &str) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_source_with("m.pr", src, &mut out, &mut err, RunOptions::default());
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn ok(src: &str) -> String {
    let (code, out, err) = run(src);
    assert_eq!((code, err.as_str()), (0, ""), "{src}");
    out
}

#[test]
fn a_destination_that_is_also_an_operand_reads_the_old_value() {
    assert_eq!(
        ok("fn main() {\n    var x = 3\n    x = x * x + x\n    var y = 2\n    y = y - y * 5\n    print(x)\n    print(y)\n}\n"),
        "12\n-8\n"
    );
}

#[test]
fn chain_temporaries_never_overwrite_a_value_still_needed() {
    // Nested sub-expressions inside a chain keep their own temporaries until the link that uses them.
    assert_eq!(
        ok("fn f(a: Int) -> Int {\n    return a * 2\n}\nfn main() {\n    let a = 1\n    let b = 2\n    let s = a + (b + f(a + b) * (a + 10)) + (a - b) * f(b)\n    print(s)\n}\n"),
        format!("{}\n", 1 + (2 + (1 + 2) * 2 * (1 + 10)) + (1 - 2) * 4)
    );
}

#[test]
fn a_constant_loaded_before_a_loop_is_never_overwritten_by_the_loop() {
    // `x = 5` copies the loop's constant; `x = x + 1` then writes x only. If anything wrote the constant's register,
    // the next iteration would start from 6. (That `x = 5` never redirects a write into the constant's register is
    // guarded by the redirect rule's unit test: the constant's register is not a temporary.)
    assert_eq!(
        ok("fn main() {\n    var i = 0\n    var x = 0\n    var t = 0\n    while i < 3 {\n        x = 5\n        x = x + 1\n        t = t + x\n        i = i + 1\n    }\n    print(x)\n    print(t)\n}\n"),
        "6\n18\n"
    );
}

#[test]
fn loops_nested_and_closures_inside_a_loop_use_their_own_constants() {
    assert_eq!(
        ok("fn main() {\n    var i = 0\n    var s = 0\n    while i < 3 {\n        var j = 0\n        while j < 2 {\n            s = s + 10\n            j = j + 1\n        }\n        let add = fn(v: Int) -> Int { return v + 100 }\n        s = add(s) - 99\n        i = i + 1\n    }\n    print(s)\n}\n"),
        "63\n"
    );
}

#[test]
fn a_loop_with_more_constants_than_are_loaded_before_it_still_computes_them_all() {
    // Ten distinct constants: eight are loaded before the loop, the others at their use.
    assert_eq!(
        ok("fn main() {\n    var i = 0\n    var s = 0\n    while i < 2 {\n        s = s + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10\n        i = i + 1\n    }\n    print(s)\n}\n"),
        "110\n"
    );
}

#[test]
fn joins_and_short_circuits_keep_every_path_value() {
    assert_eq!(
        ok("fn t() -> Bool {\n    print(1)\n    return true\n}\nfn main() {\n    var b = false\n    b = b && t()\n    print(b)\n    b = b || t()\n    print(b)\n    var n = 0\n    if b {\n        n = 7\n    } else {\n        n = 8\n    }\n    print(n)\n}\n"),
        "false\n1\ntrue\n7\n"
    );
}

#[test]
fn field_path_writes_copy_shared_values_and_reach_the_variable() {
    // `q` shares the record with `p` before the write: copy-on-write keeps `q` unchanged at every level.
    assert_eq!(
        ok("record In { v: Int }\nrecord Mid { i: In }\nrecord Out { m: Mid }\nfn main() {\n    var p = Out { m: Mid { i: In { v: 1 } } }\n    let q = p\n    p.m.i.v = 2\n    p.m.i.v = p.m.i.v + q.m.i.v\n    print(p.m.i.v)\n    print(q.m.i.v)\n}\n"),
        "3\n1\n"
    );
}

#[test]
fn a_long_field_path_assignment_runs_in_a_small_frame() {
    // A 300-link path (formerly 45,152 registers, refused by the 4,096-register frame limit).
    let n = 300;
    let mut src = String::from("record R0 { x: Int }\n");
    for i in 1..n {
        src.push_str(&format!("record R{i} {{ a: R{} }}\n", i - 1));
    }
    src.push_str("fn main() {\n    let v0 = R0 { x: 1 }\n");
    for i in 1..n {
        src.push_str(&format!("    let v{i} = R{i} {{ a: v{} }}\n", i - 1));
    }
    let path = format!("r{}.x", ".a".repeat(n - 1));
    src.push_str(&format!(
        "    var r = v{}\n    {path} = 5\n    print({path})\n    print(v{}{}.x)\n}}\n",
        n - 1,
        n - 1,
        ".a".repeat(n - 1)
    ));
    assert_eq!(ok(&src), "5\n1\n");
}

#[test]
fn calls_with_argument_windows_and_results_into_bindings() {
    assert_eq!(
        ok("fn f(a: Int, b: Int, c: Int) -> Int {\n    return a * 100 + b * 10 + c\n}\nfn main() {\n    var x = 1\n    x = f(x, x + 1, f(x, 2, 3) - 120)\n    print(x)\n}\n"),
        "123\n"
    );
}

#[test]
fn cleanups_and_failures_keep_their_order_and_leave_bindings_unchanged() {
    let (code, out, err) = run(
        "fn main() {\n    var x = 1\n    defer {\n        print(x)\n    }\n    x = x + 1\n    x = x / 0\n    print(9)\n}\n",
    );
    assert_eq!((code, out.as_str()), (1, "2\n"), "{err}");
    assert!(
        err.contains("division by zero") || err.contains("divide"),
        "{err}"
    );
}

#[test]
fn a_nested_loops_constants_are_forgotten_when_it_ends() {
    // The inner loop's constants (`1`, `5`) are loaded before it into registers released when it ends; `a` and `b`
    // then take those registers. The `5` used afterwards must be the outer loop's own, not the released register.
    assert_eq!(
        ok("fn main() {\n    var i = 0\n    var t = 0\n    while i < 2 {\n        var j = 0\n        while j < 1 {\n            j = j + 5\n        }\n        let a = 100\n        let b = 200\n        t = t + a + b + 5\n        i = i + 1\n    }\n    print(t)\n}\n"),
        "610\n"
    );
}

/// The largest register window of `src`'s compiled functions.
fn largest_frame(tag: &str, src: &str) -> u32 {
    let dir = std::env::temp_dir().join(format!("pura-regs-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.pr");
    std::fs::write(&file, src).unwrap();
    let args = RunArgs {
        path: file,
        package_root: None,
        roots: Vec::new(),
    };
    let bytes = compile_path_to_bytecode(&args, RunOptions::default()).expect("compiles");
    let _ = std::fs::remove_dir_all(&dir);
    let m = pura_bytecode::decode(&bytes).expect("decodes");
    m.functions
        .iter()
        .map(|f| f.num_registers)
        .max()
        .unwrap_or(0)
}

const EIGHT_CONSTANTS: [i64; 8] = [3, 5, 7, 11, 13, 17, 19, 23];

/// `locals` bindings declared before a two-iteration loop that adds eight distinct constants to `x`.
fn locals_then_loop(locals: usize) -> String {
    let mut s = String::from("fn main() {\n    var x = 0\n    var i = 0\n");
    for k in 0..locals {
        s += &format!("    let v{k} = {k}\n");
    }
    s += "    while i < 2 {\n";
    for c in EIGHT_CONSTANTS {
        s += &format!("        x = x + {c}\n");
    }
    s += &format!(
        "        i = i + 1\n    }}\n    print(x + v{})\n}}\n",
        locals - 1
    );
    s
}

#[test]
fn loop_constants_never_push_a_function_over_the_frame_limit() {
    // 4,088 bindings plus the loop: without loading its constants before it the function needs 4,092 registers,
    // within the default frame limit of 4,096; with them it would need 4,099. The nest is lowered again without them,
    // so the program still runs.
    let src = locals_then_loop(4088);
    let sum: i64 = EIGHT_CONSTANTS.iter().sum();
    assert_eq!(ok(&src), format!("{}\n", 2 * sum + 4087));
    assert_eq!(largest_frame("near-limit", &src), 4092);
}

#[test]
fn loop_constants_add_registers_only_below_the_guard() {
    // A small function keeps its loop constants (the guard is 256 registers): a single loop with eight constants
    // needs its two variables, the eight constants and a temporary or two.
    let small = locals_then_loop(1);
    let frame = largest_frame("small", &small);
    assert!((10..=14).contains(&frame), "{frame}");
    // Sixty-four nested loops, each adding eight constants of its own: loading them before each loop would need
    // hundreds of registers; past the guard the nest is lowered without, back to one register per loop and a few.
    let depth = 64;
    let mut s = String::from("fn main() {\n    var x = 0\n");
    for l in 0..depth {
        s += &format!(
            "{}var i{l} = 0\n{}while i{l} < 1 {{\n",
            "    ".repeat(l + 1),
            "    ".repeat(l + 1)
        );
    }
    let mut expected = 0i64;
    for l in (0..depth).rev() {
        let ind = "    ".repeat(l + 2);
        for c in EIGHT_CONSTANTS {
            let v = 1000 * (l as i64 + 1) + c;
            expected += v;
            s += &format!("{ind}x = x + {v}\n");
        }
        s += &format!("{ind}i{l} = i{l} + 1\n{}}}\n", "    ".repeat(l + 1));
    }
    s += "    print(x)\n}\n";
    assert_eq!(ok(&s), format!("{expected}\n"));
    let frame = largest_frame("nested", &s);
    assert!(frame <= 256, "{frame}");
    assert!(frame <= depth as u32 + 4, "{frame}");
}

#[test]
fn a_nested_loop_reads_a_constant_its_enclosing_loop_already_holds() {
    // Both loops use 1 and 2; the inner loop reads the outer loop's registers for them and loads only its own 4.
    // Values stay exact across iterations of both loops.
    let src = "fn main() {\n    var i = 0\n    var s = 0\n    while i < 3 {\n        var j = 0\n        while j < 4 {\n            s = s + 2\n            j = j + 1\n        }\n        s = s * 2 + 1\n        i = i + 1\n    }\n    print(s)\n}\n";
    assert_eq!(
        ok(src),
        format!("{}\n", {
            let mut s = 0i64;
            for _ in 0..3 {
                s += 8;
                s = s * 2 + 1;
            }
            s
        })
    );
    // i, s, j; the outer loop's 3, 0, 2 and 1; the inner loop's 4; two temporaries. Loading 1 and 2 again for the
    // inner loop would need two more.
    assert_eq!(largest_frame("reuse", src), 9);
}

#[test]
fn a_loop_nest_lowered_again_keeps_its_closures_and_the_closures_around_it() {
    // 300 bindings put the function past the guard, so the loop (with eight constants) is lowered a second time,
    // without them. The closures created before, inside and after the loop must each be lowered once and called as
    // themselves: the first lowering's closure bodies are discarded with its code.
    let mut s = String::from("fn main() {\n    let before = fn(v: Int) -> Int { return v * 3 }\n    var x = 0\n    var i = 0\n");
    for k in 0..300 {
        s += &format!("    let v{k} = {k}\n");
    }
    s += "    while i < 2 {\n        let inside = fn(v: Int) -> Int { return v + 100 }\n";
    for c in EIGHT_CONSTANTS {
        s += &format!("        x = x + {c}\n");
    }
    s += "        x = inside(x)\n        i = i + 1\n    }\n";
    s += "    let after = fn(v: Int) -> Int { return v - 1 }\n    print(before(x) + after(v299))\n}\n";
    let sum: i64 = EIGHT_CONSTANTS.iter().sum();
    let mut x = 0i64;
    for _ in 0..2 {
        x = x + sum + 100;
    }
    assert_eq!(ok(&s), format!("{}\n", x * 3 + 298));
    let frame = largest_frame("closures", &s);
    assert!(frame > 256, "{frame}");
}
