//! Programs whose registers are reused or written directly (chains of operators and field accesses, field-path
//! assignments, values written into their binding, constants loaded once before a loop): each one prints exactly what
//! its source means, including when a destination is also an operand, across joins, loop back edges, closures, calls,
//! copy-on-write values and cleanups.

use pura_cli::{run_source_with, RunOptions};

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
