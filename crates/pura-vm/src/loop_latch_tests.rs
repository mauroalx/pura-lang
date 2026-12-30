//! The loop latch `IntAddJ` (`IntArith Add` then `Jump`): same results, errors and pcs, output, and step
//! boundaries as the two instructions, at every step budget; the fused path is proven to run.

use crate::fusion_harness::{compile, differential, run};
use crate::Limits;

#[test]
fn the_loop_latch_is_equal_to_its_parts_at_every_step_budget() {
    let (o, hits) = differential(
        "latch",
        "fn main() {\n var i = 0\n var s = 0\n while i < 40 { s = s + i\n i = i + 1 }\n print(s)\n}\n",
        0,
    );
    assert_eq!(o.output, "780\n");
    assert_eq!(hits, 40, "one fused latch per iteration");
}

#[test]
fn an_overflow_in_the_latch_add_reports_the_add_and_is_equal_to_its_parts() {
    // The latch `i = i + 3` overflows on the third iteration: the error is the add's, at the add's pc, in both runs.
    let src =
        "fn main() {\n var i = 9223372036854775800\n while i > 0 { i = i + 3 }\n print(i)\n}\n";
    let (o, _) = differential("latch overflow", src, 0);
    assert!(o.result.contains("IntOverflow"), "{}", o.result);
    let m = compile(src);
    let main = m.functions.iter().position(|f| f.name == "main").unwrap();
    let pc = m.functions[main]
        .code
        .iter()
        .position(|i| {
            matches!(
                i,
                pura_bytecode::Instr::IntArith {
                    op: pura_bytecode::NumBinOp::Add,
                    ..
                }
            )
        })
        .unwrap();
    assert!(
        matches!(
            m.functions[main].code[pc + 1],
            pura_bytecode::Instr::Jump { .. }
        ),
        "the program has the latch shape"
    );
    assert!(
        o.result.contains(&format!("pc: {pc}")),
        "the add's pc ({pc}): {}",
        o.result
    );
}

#[test]
fn a_non_latch_add_is_not_fused() {
    // An add followed by something other than a `Jump` (here a `Return` of `main` via `print`) is not a latch.
    let m = compile("fn f(a: Int, b: Int) -> Int { return a + b }\nfn main() { print(f(1, 2)) }\n");
    let (o, hits) = run(&m, &Limits::default(), true);
    assert_eq!(o.output, "3\n");
    assert_eq!(hits[0], 0, "no latch shape, no fused latch");
}

// The loop latch inside the switch window (declared here so that the crate root is unchanged).
#[path = "switch_window_latch_tests.rs"]
mod switch_window_latch_tests;
