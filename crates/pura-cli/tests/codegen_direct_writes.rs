//! Code generation that writes values directly into their destination (call arguments into the call window, call
//! results into locals): programs whose observable behaviour must be
//! exactly the reference behaviour (expected output and exit status recorded with the earlier code generation, which
//! copied through temporary registers).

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

#[test]
fn overlap_behaves_like_the_reference() {
    // call results written over a register holding one of their arguments (`x = f(x, x + 1)`, nested calls as arguments, a string argument and result), in a loop.
    let src = r#"fn f(a: Int, b: Int) -> Int {
    return a * 10 + b
}
fn g(a: Int) -> Int {
    return a + 1
}
fn s(t: String, n: Int) -> String {
    if n > 0 {
        return t
    }
    return "z"
}
fn main() {
    var x = 1
    var t = "a"
    var i = 0
    while i < 3 {
        x = f(x, x + 1)
        x = f(g(x), x % 7)
        x = g(f(g(x), g(x))) % 1000
        t = s(t, i)
        i = i + 1
    }
    print(x)
    print(t)
}
"#;
    let (code, out, err) = run(src);
    assert_eq!(out, "995\nz\n");
    assert_eq!(code, 0, "{err}");
    assert_eq!(err, "");
}

#[test]
fn fail_cleanup_behaves_like_the_reference() {
    // a call that fails (division by zero) while its result was to be assigned to a variable a registered cleanup prints: the cleanup sees the old value. (A variable read by a cleanup is captured, so it lives in a cell and its assignment is not a direct call-result write: this is an equivalence check of failure and cleanup behaviour, not of the direct write itself).
    let src = r#"fn div(a: Int, b: Int) -> Int {
    return a / b
}
fn work(n: Int) -> Int {
    var x = 5
    defer print(x)
    x = div(x, 1)
    x = div(x + n, n - 3)
    return x
}
fn main() {
    var i = 0
    var acc = 0
    while i < 3 {
        acc = acc + work(i + 1)
        i = i + 1
    }
    print(acc)
}
"#;
    let (code, out, err) = run(src);
    assert_eq!(out, "-3\n-7\n5\n");
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with("error: function ") && err.contains(": division by zero"),
        "{err}"
    );
}

#[test]
fn joins_behaves_like_the_reference() {
    // loop and branch conditions with `&&`/`||` joins, `else if` chains, a variable as condition and nested loops.
    let src = r#"fn main() {
    var i = 0
    var s = 0
    var flag = true
    var f = 0.5
    while i < 40 && flag {
        if i % 3 == 0 || i % 5 == 0 {
            s = s + i
        } else if i % 7 == 0 {
            s = s - 1
        } else {
            f = f * 1.5
        }
        var j = 0
        while j < i % 4 || j == 0 {
            if s > 100 && j > 1 {
                s = s % 97
            }
            j = j + 1
        }
        flag = s < 10000
        if flag {
            i = i + 1
        } else {
            i = i + 2
        }
    }
    print(s)
    print(f > 1.0)
    print(i)
}
"#;
    let (code, out, err) = run(src);
    assert_eq!(out, "74\ntrue\n40\n");
    assert_eq!(code, 0, "{err}");
    assert_eq!(err, "");
}

#[test]
fn deep_behaves_like_the_reference() {
    // 40 nested `if` levels with `||` conditions inside a loop (deep control flow).
    let src = r#"fn main() {
    var i = 0
    var s = 0
    while i < 50 {
        if i % 2 != 0 || s > 0 {
            if i % 3 != 1 || s > 7 {
                if i % 4 != 2 || s > 14 {
                    if i % 5 != 0 || s > 21 {
                        if i % 6 != 1 || s > 28 {
                            if i % 2 != 2 || s > 35 {
                                if i % 3 != 0 || s > 42 {
                                    if i % 4 != 1 || s > 49 {
                                        if i % 5 != 2 || s > 56 {
                                            if i % 6 != 0 || s > 63 {
                                                if i % 2 != 1 || s > 70 {
                                                    if i % 3 != 2 || s > 77 {
                                                        if i % 4 != 0 || s > 84 {
                                                            if i % 5 != 1 || s > 91 {
                                                                if i % 6 != 2 || s > 98 {
                                                                    if i % 2 != 0 || s > 105 {
                                                                        if i % 3 != 1 || s > 112 {
                                                                            if i % 4 != 2 || s > 119 {
                                                                                if i % 5 != 0 || s > 126 {
                                                                                    if i % 6 != 1 || s > 133 {
                                                                                        if i % 2 != 2 || s > 140 {
                                                                                            if i % 3 != 0 || s > 147 {
                                                                                                if i % 4 != 1 || s > 154 {
                                                                                                    if i % 5 != 2 || s > 161 {
                                                                                                        if i % 6 != 0 || s > 168 {
                                                                                                            if i % 2 != 1 || s > 175 {
                                                                                                                if i % 3 != 2 || s > 182 {
                                                                                                                    if i % 4 != 0 || s > 189 {
                                                                                                                        if i % 5 != 1 || s > 196 {
                                                                                                                            if i % 6 != 2 || s > 203 {
                                                                                                                                if i % 2 != 0 || s > 210 {
                                                                                                                                    if i % 3 != 1 || s > 217 {
                                                                                                                                        if i % 4 != 2 || s > 224 {
                                                                                                                                            if i % 5 != 0 || s > 231 {
                                                                                                                                                if i % 6 != 1 || s > 238 {
                                                                                                                                                    if i % 2 != 2 || s > 245 {
                                                                                                                                                        if i % 3 != 0 || s > 252 {
                                                                                                                                                            if i % 4 != 1 || s > 259 {
                                                                                                                                                                if i % 5 != 2 || s > 266 {
                                                                                                                                                                    if i % 6 != 0 || s > 273 {
                                                                                                                                                                        s = s + 1
                                                                                                                                                                    }
                                                                                                                                                                }
                                                                                                                                                            }
                                                                                                                                                        }
                                                                                                                                                    }
                                                                                                                                                }
                                                                                                                                            }
                                                                                                                                        }
                                                                                                                                    }
                                                                                                                                }
                                                                                                                            }
                                                                                                                        }
                                                                                                                    }
                                                                                                                }
                                                                                                            }
                                                                                                        }
                                                                                                    }
                                                                                                }
                                                                                            }
                                                                                        }
                                                                                    }
                                                                                }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        s = s + i
        i = i + 1
    }
    print(s)
}
"#;
    let (code, out, err) = run(src);
    assert_eq!(out, "1252\n");
    assert_eq!(code, 0, "{err}");
    assert_eq!(err, "");
}

#[test]
fn closures_generics_behaves_like_the_reference() {
    // closures created inside a loop nest (capturing a per-iteration value, kept across iterations) and generic calls inside conditions.
    let src = r#"record Box<T> { v: T }
fn id<T>(x: T) -> T {
    return x
}
fn main() {
    var i = 0
    var s = 0
    var keep = fn(n: Int) -> Int { return n }
    while i < 6 {
        let base = i * 2
        let add = fn(n: Int) -> Int { return n + base }
        if id::<Int>(i) % 2 == 0 {
            keep = add
        }
        var j = 0
        while id::<Box<Int>>(Box { v: j }).v < 3 {
            s = s + add(j) + keep(1)
            j = j + 1
        }
        i = i + 1
    }
    print(s)
    print(keep(100))
}
"#;
    let (code, out, err) = run(src);
    assert_eq!(out, "198\n108\n");
    assert_eq!(code, 0, "{err}");
    assert_eq!(err, "");
}

#[test]
fn overflow_arg_behaves_like_the_reference() {
    // an overflowing argument expression computed directly into the call window: the error and its location are unchanged.
    let src = r#"fn f(a: Int) -> Int {
    return a
}
fn main() {
    var x = 9223372036854775805
    var i = 0
    while i < 10 {
        x = f(x + 1)
        i = i + 1
    }
    print(x)
}
"#;
    let (code, out, err) = run(src);
    assert_eq!(out, "");
    assert_eq!(code, 1, "{err}");
    assert!(
        err.starts_with("error: function ") && err.contains(": integer overflow"),
        "{err}"
    );
}

#[test]
fn variable_conditions_keep_the_variables_value() {
    // Conditions that are variables (`while flag`, `if big` right after `big` or `flag` was computed into it): the
    // variable itself is tested and keeps its value for later reads.
    let src = r#"fn main() {
    var i = 0
    var n = 0
    var flag = true
    while flag {
        var big = i > 5
        if big {
            n = n + 10
        }
        flag = i < 8
        if flag {
            n = n + 1
        }
        i = i + 1
        print(big)
    }
    print(flag)
    print(n)
}
"#;
    let (code, out, err) = run(src);
    assert_eq!(
        out,
        "false\nfalse\nfalse\nfalse\nfalse\nfalse\ntrue\ntrue\ntrue\nfalse\n38\n"
    );
    assert_eq!(code, 0, "{err}");
    assert_eq!(err, "");
}

/// `print(s + i + a1 + aN)` after `let a1 = 1` ... `let aN = N` and a loop calling `bump` with constants (300 / 3 = 100
/// iterations); `body` is the loop's first statement. Around the register count where loop constants stop being loaded
/// before the loop (`HOIST_FRAME_GUARD`), one register more would move the loop's constants inside the loop and add
/// 100–300 steps: the least budgets below show the boundary does not move.
fn lets_program(n: u32, body: &str) -> String {
    let mut s = String::from("fn bump(x: Int) -> Int {\n    return x + 1\n}\nfn main() {\n");
    for k in 1..=n {
        s += &format!("    let a{k} = {k}\n");
    }
    s += &format!("    var i = 0\n    var s = 0\n    while i < 300 {{\n        {body}\n        i = i + 3\n    }}\n");
    s += &format!("    print(s + i + a1 + a{n})\n}}\n");
    s
}

fn steps_needed(src: &str) -> u64 {
    let ok = |b: u64| {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let opts = RunOptions {
            steps: pura_cli::StepPolicy::finite(b).unwrap(),
            ..RunOptions::default()
        };
        run_source_with("m.pr", src, &mut out, &mut err, opts) == 0
    };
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
    lo
}

#[test]
fn direct_writes_never_move_loop_constants_at_the_frame_guard() {
    // The subject is the call-result direct write; the evaluated inlining pass (which would remove the call) is off.
    pura_compile::set_inlining_for_tests(false);
    // (N, least budget with the earlier code generation). The frame reaches exactly 256
    // registers at N = 250; from 251 (first variant) or 252 (second) the constants are loaded inside the loop.
    // First variant: only the argument of `print` is written directly (reference - 1).
    for (n, reference) in [
        (248, 1_362),
        (249, 1_363),
        (250, 1_364),
        (251, 1_663),
        (252, 1_664),
        (256, 1_668),
    ] {
        assert_eq!(
            steps_needed(&lets_program(n, "s = bump(s) + 7")),
            reference - 1,
            "N = {n}"
        );
    }
    // Second variant: also the call result is written directly into `s`, once per iteration (reference - 101).
    for (n, reference) in [
        (248, 1_361),
        (249, 1_362),
        (250, 1_363),
        (251, 1_364),
        (252, 1_564),
        (256, 1_568),
    ] {
        assert_eq!(
            steps_needed(&lets_program(n, "s = bump(s)")),
            reference - 101,
            "N = {n}"
        );
    }
}
