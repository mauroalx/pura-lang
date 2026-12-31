//! Controlled panics unwind: frames are removed from the top, each frame's registered cleanups run last first (after
//! the frame was popped), and the run ends with exit status 1 and a report on stderr. Cleanup failures while
//! unwinding are recorded (bounded) and every remaining cleanup still runs; a panic in a cleanup run on an exit path
//! reports the error that was in flight; a resource-limit failure stops the unwinding at once.

use pura_cli::{exit, run_source_with, RunOptions};

fn run(src: &str) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_source_with(
        "u.pr",
        src,
        &mut out,
        &mut err,
        RunOptions {
            conformance_catalog: true,
            // These tests were written for finite execution (the earlier default budget of 10^8 steps); one of them
            // relies on it to stop an infinite loop inside a cleanup. Ordinary execution would run that loop forever.
            steps: pura_cli::StepPolicy::finite(100_000_000).expect("supported step budget"),
            ..RunOptions::default()
        },
    );
    (
        code,
        String::from_utf8(out).expect("utf-8 stdout"),
        String::from_utf8(err).expect("utf-8 stderr"),
    )
}

#[test]
fn a_panic_runs_the_cleanups_of_every_frame_last_first() {
    let (code, out, err) = run(r#"
fn inner(d: Int) -> Int {
    using b = test_lock("inner") {
        defer print("inner cleanup")
        return 10 / d
    }
}

fn main() {
    defer print("main cleanup")
    using a = test_lock("outer") {
        print(inner(0))
    }
}
"#);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(
        out,
        "lock outer\nlock inner\ninner cleanup\nunlock inner\nunlock outer\nmain cleanup\n"
    );
    assert!(err.starts_with("error: function"), "{err}");
    assert!(err.contains("division by zero"), "{err}");
    assert!(err.contains("u.pr:5:"), "the primary is located: {err}");
    assert!(!err.contains("note:"), "nothing else to report: {err}");
}

#[test]
fn cleanup_failures_while_unwinding_are_recorded_and_the_rest_still_runs() {
    let (code, out, err) = run(r#"
fn work(name: String) -> Result<Int, Error> {
    using f = test_open(name)? {
        defer {
            print("panicking cleanup")
            print(1 / 0)
        }
        defer print("plain cleanup")
        return Ok(1 % 0)
    }
}

fn main() {
    let _ = work("fail-close")
}
"#);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(
        out,
        "open fail-close\nplain cleanup\npanicking cleanup\nclose fail-close\n"
    );
    let primary = err.find("remainder by zero").expect("primary");
    let panic = err
        .find("note: a cleanup run while unwinding panicked: ")
        .expect("the cleanup panic is recorded");
    let failed = err
        .find("note: a cleanup run while unwinding failed: close failed: fail-close")
        .expect("the disposal failure is recorded");
    assert!(primary < panic && panic < failed, "in order: {err}");
    assert!(err.contains("division by zero"), "{err}");
}

#[test]
fn a_cleanup_panic_on_an_exit_path_reports_the_error_in_flight() {
    let (code, out, err) = run(r#"
fn f() -> Result<Int, Error> {
    defer print("outer cleanup")
    defer {
        print("cleanup sees the error")
        print(1 / 0)
    }
    return Err(error("the primary error"))
}

fn main() {
    let _ = f()
}
"#);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(out, "cleanup sees the error\nouter cleanup\n");
    assert!(err.contains("division by zero"), "{err}");
    assert!(
        err.contains("note: the error being handled when the cleanup panicked: the primary error"),
        "{err}"
    );
}

#[test]
fn a_panic_inside_an_unwinding_cleanup_unwinds_that_cleanup_first() {
    let (code, out, err) = run(r#"
fn main() {
    defer print("last")
    defer {
        defer print("inner of the panicking cleanup")
        print(1 / 0)
    }
    defer print("first")
    print(1 % 0)
}
"#);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(out, "first\ninner of the panicking cleanup\nlast\n");
    assert!(err.contains("remainder by zero"), "{err}");
    assert!(
        err.contains("note: a cleanup run while unwinding panicked: "),
        "{err}"
    );
}

#[test]
fn a_resource_limit_while_unwinding_stops_it_at_once() {
    let (code, out, err) = run(r#"
fn main() {
    defer print("never runs")
    defer {
        var i = 0
        while true {
            i = i + 1
        }
    }
    print(1 / 0)
}
"#);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(out, "");
    assert!(err.contains("division by zero"), "{err}");
    assert!(err.contains("error: unwinding stopped: "), "{err}");
    assert!(err.contains("instruction budget"), "{err}");
}

#[test]
fn the_report_keeps_at_most_the_configured_number_of_secondaries() {
    // 70 fallible cleanups fail while unwinding: the default limit stores 64 and counts 6.
    let mut src =
        String::from("fn fail() -> Result<Unit, Error> {\n    return Err(error(\"c\"))\n}\n");
    src.push_str("fn f() -> Result<Int, Error> {\n");
    for _ in 0..70 {
        src.push_str("    defer fail()\n");
    }
    src.push_str("    return Ok(1 / 0)\n}\nfn main() {\n    let _ = f()\n}\n");
    let (code, _, err) = run(&src);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(
        err.matches("note: a cleanup run while unwinding failed: c")
            .count(),
        64
    );
    assert!(
        err.contains("note: 6 further cleanup failure(s) not shown"),
        "{err}"
    );
}

#[test]
fn a_resource_limit_termination_runs_no_cleanup() {
    // Recursion registering one cleanup per frame exhausts the call depth (1024) — a resource-limit termination: the
    // run ends at once and none of the registered cleanups runs. (The live-entry limit itself is covered by the VM
    // tests `live_entries_are_bounded_before_registration` and `a_running_cleanup_closure_is_still_live`.)
    let (code, out, err) = run(r#"
fn deep(n: Int) -> Int {
    defer print("cleanup", n)
    return deep(n + 1)
}

fn main() {
    print(deep(0))
}
"#);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(out, "");
    assert!(!err.contains("note:"), "{err}");
}

#[test]
fn panics_nested_three_levels_deep_unwind_innermost_first() {
    // main panics; its cleanup D1 panics while unwinding (level 1); D1's own cleanup D2 panics too (level 2). Each level
    // first runs the entries of the cleanup that panicked, so the order is L2, L1, L0, and both cleanup panics are
    // recorded after the primary.
    let (code, out, err) = run(r#"
fn main() {
    defer print("L0-last")
    defer {
        defer print("L1-after")
        defer {
            defer print("L2-after")
            print(2 / 0)
        }
        print(1 % 0)
    }
    print(1 / 0)
}
"#);
    assert_eq!(code, exit::RUNTIME_ERROR);
    assert_eq!(out, "L2-after\nL1-after\nL0-last\n");
    assert_eq!(
        err.matches("note: a cleanup run while unwinding panicked: ")
            .count(),
        2,
        "{err}"
    );
    let primary = err
        .find("u.pr:12:")
        .expect("the primary is located at main's division");
    let first = err.find("u.pr:10:").expect("D1's remainder");
    let second = err.find("u.pr:8:").expect("D2's division");
    assert!(primary < first && first < second, "{err}");
}
