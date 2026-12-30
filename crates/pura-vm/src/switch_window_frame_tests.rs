//! Tests of the switch window round (frames above `WIN` registers; block precharge in the metered window).
use pura_bytecode::{verify, BytecodeModule, FuncIdx};
use pura_compile::{evaluate_consts, lower_module};
use pura_parser::parse_source;
use pura_sema::analyze;

use crate::exec::{
    BIG_FRAME_SKIPS, NO_SHADOW, PRECHARGED_BLOCKS, PRECHARGED_BLOCK_ERRORS, SWITCH_WINDOW_ENTRIES,
};
use crate::{Limits, NativeHost, StepBudget, StepPolicy};

pub(crate) fn compile(src: &str) -> BytecodeModule {
    let (_, parsed) = parse_source("t.pr", src);
    assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
    let a = analyze(&parsed.program);
    assert!(!a.diagnostics.has_errors(), "analysis: {src}");
    let model = a.model.expect("valid model");
    let consts = evaluate_consts(&parsed.program, &model);
    let r = lower_module(&parsed.program, &model, &consts, "t.pr");
    assert!(!r.diagnostics.has_errors(), "lower: {src}");
    r.module
}

/// Runs `main` of `src` with an optional step budget and the shadow mode chosen; returns (result, output, steps).
pub(crate) fn run(src: &str, budget: Option<u64>, shadow_off: bool) -> (String, String, u64) {
    let m = compile(src);
    let host = NativeHost::standard().with_collections();
    let reg = host.registry();
    let v = verify(&m, &reg).expect("verifies");
    let main = m
        .functions
        .iter()
        .position(|f| f.name == "main")
        .expect("main") as u32;
    let limits = match budget {
        Some(n) => Limits {
            steps: StepPolicy::Finite(StepBudget::new(n).expect("budget")),
            ..Limits::default()
        },
        None => Limits::default(),
    };
    let mut out: Vec<u8> = Vec::new();
    NO_SHADOW.with(|c| c.set(shadow_off));
    let res = crate::exec::execute(&v, &host, FuncIdx(main), &[], &mut out, &limits);
    NO_SHADOW.with(|c| c.set(false));
    let steps = crate::exec::test_hooks::last_steps();
    (
        format!("{res:?}"),
        String::from_utf8_lossy(&out).into_owned(),
        steps,
    )
}

const BIG_SELF: &str = "fn g(n: Int) -> Int {\n    let a0 = n + 0\n    let a1 = n + 1\n    let a2 = n + 2\n    let a3 = n + 3\n    let a4 = n + 4\n    let a5 = n + 5\n    let a6 = n + 6\n    let a7 = n + 7\n    let a8 = n + 8\n    let a9 = n + 9\n    let a10 = n + 10\n    let a11 = n + 11\n    let a12 = n + 12\n    let a13 = n + 13\n    let a14 = n + 14\n    let a15 = n + 15\n    let a16 = n + 16\n    let a17 = n + 17\n    let a18 = n + 18\n    let a19 = n + 19\n    let a20 = n + 20\n    let a21 = n + 21\n    let a22 = n + 22\n    let a23 = n + 23\n    let a24 = n + 24\n    let a25 = n + 25\n    let a26 = n + 26\n    let a27 = n + 27\n    let a28 = n + 28\n    let a29 = n + 29\n    let a30 = n + 30\n    let a31 = n + 31\n    let a32 = n + 32\n    let a33 = n + 33\n    let a34 = n + 34\n    let a35 = n + 35\n    let a36 = n + 36\n    let a37 = n + 37\n    let a38 = n + 38\n    let a39 = n + 39\n    let a40 = n + 40\n    let a41 = n + 41\n    let a42 = n + 42\n    let a43 = n + 43\n    let a44 = n + 44\n    let a45 = n + 45\n    let a46 = n + 46\n    let a47 = n + 47\n    let a48 = n + 48\n    let a49 = n + 49\n    let a50 = n + 50\n    let a51 = n + 51\n    let a52 = n + 52\n    let a53 = n + 53\n    let a54 = n + 54\n    let a55 = n + 55\n    let a56 = n + 56\n    let a57 = n + 57\n    let a58 = n + 58\n    let a59 = n + 59\n    let a60 = n + 60\n    let a61 = n + 61\n    let a62 = n + 62\n    let a63 = n + 63\n    let a64 = n + 64\n    let a65 = n + 65\n    let a66 = n + 66\n    let a67 = n + 67\n    let a68 = n + 68\n    let a69 = n + 69\n    let a70 = n + 70\n    let a71 = n + 71\n    let a72 = n + 72\n    let a73 = n + 73\n    let a74 = n + 74\n    let a75 = n + 75\n    let a76 = n + 76\n    let a77 = n + 77\n    let a78 = n + 78\n    let a79 = n + 79\n    let a80 = n + 80\n    let a81 = n + 81\n    let a82 = n + 82\n    let a83 = n + 83\n    let a84 = n + 84\n    let a85 = n + 85\n    let a86 = n + 86\n    let a87 = n + 87\n    let a88 = n + 88\n    let a89 = n + 89\n    let a90 = n + 90\n    let a91 = n + 91\n    let a92 = n + 92\n    let a93 = n + 93\n    let a94 = n + 94\n    let a95 = n + 95\n    let a96 = n + 96\n    let a97 = n + 97\n    let a98 = n + 98\n    let a99 = n + 99\n    let a100 = n + 100\n    let a101 = n + 101\n    let a102 = n + 102\n    let a103 = n + 103\n    let a104 = n + 104\n    let a105 = n + 105\n    let a106 = n + 106\n    let a107 = n + 107\n    let a108 = n + 108\n    let a109 = n + 109\n    let a110 = n + 110\n    let a111 = n + 111\n    let a112 = n + 112\n    let a113 = n + 113\n    let a114 = n + 114\n    let a115 = n + 115\n    let a116 = n + 116\n    let a117 = n + 117\n    let a118 = n + 118\n    let a119 = n + 119\n    let a120 = n + 120\n    let a121 = n + 121\n    let a122 = n + 122\n    let a123 = n + 123\n    let a124 = n + 124\n    let a125 = n + 125\n    let a126 = n + 126\n    let a127 = n + 127\n    let a128 = n + 128\n    let a129 = n + 129\n    let a130 = n + 130\n    let a131 = n + 131\n    let a132 = n + 132\n    let a133 = n + 133\n    let a134 = n + 134\n    let a135 = n + 135\n    let a136 = n + 136\n    let a137 = n + 137\n    let a138 = n + 138\n    let a139 = n + 139\n    let a140 = n + 140\n    let a141 = n + 141\n    let a142 = n + 142\n    let a143 = n + 143\n    let a144 = n + 144\n    let a145 = n + 145\n    let a146 = n + 146\n    let a147 = n + 147\n    let a148 = n + 148\n    let a149 = n + 149\n    let a150 = n + 150\n    let a151 = n + 151\n    let a152 = n + 152\n    let a153 = n + 153\n    let a154 = n + 154\n    let a155 = n + 155\n    let a156 = n + 156\n    let a157 = n + 157\n    let a158 = n + 158\n    let a159 = n + 159\n    let a160 = n + 160\n    let a161 = n + 161\n    let a162 = n + 162\n    let a163 = n + 163\n    let a164 = n + 164\n    let a165 = n + 165\n    let a166 = n + 166\n    let a167 = n + 167\n    let a168 = n + 168\n    let a169 = n + 169\n    let a170 = n + 170\n    let a171 = n + 171\n    let a172 = n + 172\n    let a173 = n + 173\n    let a174 = n + 174\n    let a175 = n + 175\n    let a176 = n + 176\n    let a177 = n + 177\n    let a178 = n + 178\n    let a179 = n + 179\n    let a180 = n + 180\n    let a181 = n + 181\n    let a182 = n + 182\n    let a183 = n + 183\n    let a184 = n + 184\n    let a185 = n + 185\n    let a186 = n + 186\n    let a187 = n + 187\n    let a188 = n + 188\n    let a189 = n + 189\n    let a190 = n + 190\n    let a191 = n + 191\n    let a192 = n + 192\n    let a193 = n + 193\n    let a194 = n + 194\n    let a195 = n + 195\n    let a196 = n + 196\n    let a197 = n + 197\n    let a198 = n + 198\n    let a199 = n + 199\n    let a200 = n + 200\n    let a201 = n + 201\n    let a202 = n + 202\n    let a203 = n + 203\n    let a204 = n + 204\n    let a205 = n + 205\n    let a206 = n + 206\n    let a207 = n + 207\n    let a208 = n + 208\n    let a209 = n + 209\n    let a210 = n + 210\n    let a211 = n + 211\n    let a212 = n + 212\n    let a213 = n + 213\n    let a214 = n + 214\n    let a215 = n + 215\n    let a216 = n + 216\n    let a217 = n + 217\n    let a218 = n + 218\n    let a219 = n + 219\n    let a220 = n + 220\n    let a221 = n + 221\n    let a222 = n + 222\n    let a223 = n + 223\n    let a224 = n + 224\n    let a225 = n + 225\n    let a226 = n + 226\n    let a227 = n + 227\n    let a228 = n + 228\n    let a229 = n + 229\n    let a230 = n + 230\n    let a231 = n + 231\n    let a232 = n + 232\n    let a233 = n + 233\n    let a234 = n + 234\n    let a235 = n + 235\n    let a236 = n + 236\n    let a237 = n + 237\n    let a238 = n + 238\n    let a239 = n + 239\n    let a240 = n + 240\n    let a241 = n + 241\n    let a242 = n + 242\n    let a243 = n + 243\n    let a244 = n + 244\n    let a245 = n + 245\n    let a246 = n + 246\n    let a247 = n + 247\n    let a248 = n + 248\n    let a249 = n + 249\n    let a250 = n + 250\n    let a251 = n + 251\n    let a252 = n + 252\n    let a253 = n + 253\n    let a254 = n + 254\n    let a255 = n + 255\n    let a256 = n + 256\n    let a257 = n + 257\n    let a258 = n + 258\n    let a259 = n + 259\n    let a260 = n + 260\n    let a261 = n + 261\n    let a262 = n + 262\n    let a263 = n + 263\n    let a264 = n + 264\n    let a265 = n + 265\n    let a266 = n + 266\n    let a267 = n + 267\n    let a268 = n + 268\n    let a269 = n + 269\n    let a270 = n + 270\n    let a271 = n + 271\n    let a272 = n + 272\n    let a273 = n + 273\n    let a274 = n + 274\n    let a275 = n + 275\n    let a276 = n + 276\n    let a277 = n + 277\n    let a278 = n + 278\n    let a279 = n + 279\n    let a280 = n + 280\n    let a281 = n + 281\n    let a282 = n + 282\n    let a283 = n + 283\n    let a284 = n + 284\n    let a285 = n + 285\n    let a286 = n + 286\n    let a287 = n + 287\n    let a288 = n + 288\n    let a289 = n + 289\n    let a290 = n + 290\n    let a291 = n + 291\n    let a292 = n + 292\n    let a293 = n + 293\n    let a294 = n + 294\n    let a295 = n + 295\n    let a296 = n + 296\n    let a297 = n + 297\n    let a298 = n + 298\n    let a299 = n + 299\n    if n < 1 { return a299 - a0 }\n    return g(n - 1) + 1\n}\nfn main() { print(g(5)) }\n";

/// Regression: a self-recursive function of 300 registers (above `WIN`) runs to its result in both modes, with
/// a budget and without, shadow off and on; its self calls reach the switch window, which runs nothing for it
/// (`BIG_FRAME_SKIPS` > 0, no switch-window run). Before the fix the run failed with `HeapIntegrity`.
#[test]
fn a_self_recursive_function_above_win_registers_runs_through_the_checked_window() {
    for budget in [None, Some(1_000_000)] {
        for shadow_off in [true, false] {
            BIG_FRAME_SKIPS.with(|c| c.set(0));
            SWITCH_WINDOW_ENTRIES.with(|c| c.set(0));
            let (res, out, _) = run(BIG_SELF, budget, shadow_off);
            assert!(res.starts_with("Ok"), "{res}");
            assert_eq!(out, "304\n");
            assert!(
                BIG_FRAME_SKIPS.with(std::cell::Cell::get) > 0,
                "the skip path ran"
            );
            assert_eq!(
                SWITCH_WINDOW_ENTRIES.with(std::cell::Cell::get),
                0,
                "the switch window ran nothing"
            );
        }
    }
}

pub(crate) const FIB: &str =
    "fn fib(n: Int) -> Int { if n < 2 { return n } return fib(n - 1) + fib(n - 2) }\nfn main() { print(fib(12)) }\n";
/// A runtime error (`Int` overflow) in the middle of a straight block of a self-recursive function, after its first self
/// call (so in the switch window): `a` is computed, `b` overflows, `c` and the return would follow.
pub(crate) const ERRMID: &str = "fn er(n: Int, k: Int) -> Int {\n    if n < 1 {\n        let a = k + 1\n        let b = a * 4611686018427387904\n        let c = b + 3\n        return c\n    }\n    return er(n - 1, k + 1) + 1\n}\nfn main() { print(er(5, 1)) }\n";

/// The least budget whose run does not end in `StepBudgetExceeded` (binary search; the runs near it take the exact
/// path, since a block starts in the switch window only when the budget covers the function's bound).
fn least_budget(src: &str, shadow_off: bool) -> u64 {
    let (mut lo, mut hi) = (0u64, 1_000_000u64);
    assert!(!run(src, Some(hi), shadow_off)
        .0
        .contains("StepBudgetExceeded"));
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if run(src, Some(mid), shadow_off)
            .0
            .contains("StepBudgetExceeded")
        {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    hi
}

/// With a large budget, fib runs its blocks covered in the metered switch window (`PRECHARGED_BLOCKS` > 0) and ends
/// with exactly the step total the per-instruction path gives (the least succeeding budget).
#[test]
fn covered_blocks_run_in_the_metered_switch_window_and_count_exactly() {
    for shadow_off in [true, false] {
        let total = least_budget(FIB, shadow_off);
        PRECHARGED_BLOCKS.with(|c| c.set(0));
        let (res, out, steps) = run(FIB, Some(1_000_000_000), shadow_off);
        assert!(res.starts_with("Ok"), "{res}");
        assert_eq!(out, "144\n");
        assert!(
            PRECHARGED_BLOCKS.with(std::cell::Cell::get) > 100,
            "the covered path ran"
        );
        assert_eq!(steps, total, "final counter = exact total");
    }
}

/// An error inside a covered block leaves the counter at exactly the per-instruction count (through the failing
/// instruction's step: the least budget with which the run reaches the error instead of the step limit), with the same
/// error kind; the error was raised inside a covered block (`PRECHARGED_BLOCK_ERRORS` > 0). Known mutant: dropping the block's
/// pending steps on an error (`pend!(1)` in `ok!`) leaves the counter below that budget, and this test fails on it.
#[test]
fn an_error_inside_a_covered_block_charges_through_the_failing_instruction() {
    for shadow_off in [true, false] {
        let total = least_budget(ERRMID, shadow_off);
        let (at_total, _, _) = run(ERRMID, Some(total), shadow_off);
        assert!(
            at_total.contains("Overflow") || at_total.contains("overflow"),
            "{at_total}"
        );
        PRECHARGED_BLOCK_ERRORS.with(|c| c.set(0));
        PRECHARGED_BLOCKS.with(|c| c.set(0));
        let (res, out, steps) = run(ERRMID, Some(1_000_000_000), shadow_off);
        assert_eq!(res, at_total, "same error kind and position");
        assert_eq!(out, "");
        assert!(
            PRECHARGED_BLOCKS.with(std::cell::Cell::get) > 0,
            "the covered path ran"
        );
        assert!(
            PRECHARGED_BLOCK_ERRORS.with(std::cell::Cell::get) > 0,
            "the error was raised inside a covered block"
        );
        assert_eq!(
            steps, total,
            "final counter = per-instruction count through the failing instruction"
        );
    }
}

// Returns with registered ancestor cleanups in the switch window (declared here so that the crate root is unchanged).
#[path = "switch_window_cleanup_tests.rs"]
mod switch_window_cleanup_tests;
