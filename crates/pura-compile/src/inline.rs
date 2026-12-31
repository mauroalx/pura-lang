//! Evaluated inlining of small scalar leaf functions (a compiler pass over the lowered module).
//!
//! A direct call `Call { func: g, targs: [] }` is replaced by `g`'s code when **every** criterion below holds. The
//! criteria are explicit and checked on the lowered code (not on source syntax), so what is inlined is exactly what
//! the verifier will see:
//!
//! - **I1 callee shape.** `g` is a plain (non-closure-body) function with no captures, and `g` is not the caller. A
//!   generic `g` qualifies only at a site whose type arguments satisfy I3; its body is restricted by I2 to
//!   register moves, scalar constants and scalar operations, none of which reads the type environment.
//! - **I2 leaf.** `g`'s code contains only scalar register instructions (`LoadConst` of an `Int`/`Float`/`Bool`
//!   constant, `Move`, `IntArith`, `FloatArith`, `NegInt`, `NegFloat`, `Not`, `IntCmp`, `FloatCmp`, `BoolEq`),
//!   forward `Jump`/`JumpIfFalse` and `Return` of a register. So `g` makes no call of any kind (it is not recursive
//!   and in no call cycle), touches no heap, pushes no cleanup and has no loop: one inlined execution runs at most
//!   `g.code.len()` instructions.
//! - **I3 scalar signature.** Every parameter and the result are `Int`, `Float` or `Bool` — for a generic `g`, after
//!   substituting the site's type arguments (a site whose arguments leave a parameter open or composite is not inlined).
//! - **I4 size.** `g.code.len() <= INLINE_MAX_BODY`.
//! - **I5 frame.** The callee's registers are placed exactly where its frame would have been (the call's argument
//!   base: register `r` of `g` becomes `base + r`), so the arguments are already in place. The caller's register count
//!   becomes `max(n, base + g.num_registers)` and must stay within `max(INLINE_FRAME_GUARD, n_before)`.
//! - **I6 no stale references.** The call's entry would have released any reference the caller left in the callee's
//!   non-argument registers inside the caller's window. Inlining keeps that release timing only when none of those
//!   registers may hold a reference in the caller (a conservative, flow-insensitive set; see [`ref_regs`]), or (rule
//!   E, [`I6_RULE_E`]) when the expansion first overwrites each such register with the first argument, which
//!   performs the entry's release at the entry's point.
//! - **I7 growth.** At most `INLINE_MAX_GROWTH_PER_FUNCTION` instructions (upper bound, 2 per callee instruction) are
//!   added to one caller. Module fallback: if the exact instructions added exceed the lowering instruction budget left,
//!   the whole module is emitted as without the pass (all or nothing), so inlining never refuses a program that fits
//!   and per-function decisions never depend on the configured limit.
//!
//! Recursive functions are never inlined (I2). Call-site frequency is not known at compile time (no profile), so every
//! qualifying site is inlined; I4 and I7 bound the code growth.
//!
//! **Semantics.** An inlined call executes `g`'s instructions in the caller's frame; `Return src` becomes
//! `Move dst <- base + src` (omitted when `dst == base + src`) followed, unless it is `g`'s last instruction, by a
//! `Jump` past the inlined code. Errors raised by the inlined instructions report the caller's function and the pc of
//! the inlined instruction; their source span is the span of `g`'s instruction (spans are global source offsets), so
//! the error is still located at the expression in `g`. **Step accounting rule:** steps count the executed
//! instructions of the compiled code, as for every other instruction; an inlined call therefore no longer charges the
//! call's own step, its `argc` argument-window steps and the return's step, and charges one step per emitted result
//! `Move` and `Jump` it executes. No frame is pushed: an inlined call does not count toward the call depth.

use pura_bytecode::{
    CodeOffset, Const, ConstPool, FunctionChunk, FunctionKind, Instr, PrimTy, Reg, TypeExpr,
};
use pura_span::Span;

/// I4: the largest callee body (instructions) that is inlined.
pub(crate) const INLINE_MAX_BODY: usize = 12;
/// I5: inlining never makes a function need more than `max(INLINE_FRAME_GUARD, the registers it needs without it)`
/// (the same guarantee as the loop-constant hoisting guard: a frame limit of at least this many registers never refuses
/// a function because of inlining).
pub(crate) const INLINE_FRAME_GUARD: u32 = 256;
/// I7: the most instructions inlining adds to one function.
pub(crate) const INLINE_MAX_GROWTH_PER_FUNCTION: usize = 256;
/// The most fixpoint rounds of [`ref_regs`] over `Move`s; past it every `Move` destination counts as a reference
/// register (conservative), so the analysis is linear in the code size times this constant.
const REF_FIXPOINT_ROUNDS: usize = 8;
/// The most instructions [`transient_window_moves`] scans after a `Move` (bounds the pass to linear work; a longer
/// argument sequence leaves the `Move` classified as before, conservatively).
const TRANSIENT_SCAN: usize = 16;

#[cfg(test)]
thread_local! {
    /// Test-only: inlined call sites in the modules lowered on this thread (proves the pass runs).
    pub(crate) static INLINED_SITES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Test-only: modules emitted without the pass because the inlined module did not fit the instruction budget.
    pub(crate) static INLINE_FALLBACKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

thread_local! {
    /// Test seam: whether the pass runs (default on). Tests that must exercise the call protocol of a
    /// small leaf function disable it for their lowering.
    pub(crate) static INLINE_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Test seam: enables or disables the inlining pass for the modules lowered on this thread. Not part of
/// any language or API contract.
#[doc(hidden)]
pub fn set_inlining_for_tests(on: bool) {
    INLINE_ENABLED.with(|c| c.set(on));
}

#[cfg(any(test, feature = "test-seams"))]
thread_local! {
    /// Test seam (compiled only into test builds: this crate's unit tests, or the `test-seams` feature that only
    /// `pura-vm`'s dev-dependency enables): when set, rule I6 treats every `IndexGet`/`CallNativeT` destination as
    /// scalar, a deliberately unsound mutant. Tests use it to prove that a refusal comes from the typed temporary and
    /// that the counterproof detects a reference misclassified as scalar. Absent from distribution builds.
    pub(crate) static I6_FORCE_SCALAR: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Test seam (see [`I6_FORCE_SCALAR`]): not part of any language or API contract; test builds only.
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub fn set_i6_force_scalar_for_tests(on: bool) {
    I6_FORCE_SCALAR.with(|c| c.set(on));
}

/// Rule-I6 refinements, as bits of the test-only selection mask (all enabled outside test builds): `A` typed
/// destination evidence, `B` transient receiver copies, `C` confined definitions.
pub(crate) const I6_RULE_A: u8 = 1;
/// See [`I6_RULE_A`].
pub(crate) const I6_RULE_B: u8 = 2;
/// See [`I6_RULE_A`].
pub(crate) const I6_RULE_C: u8 = 4;
/// Rule I6, residue release: a site whose callee region inside the caller's window may hold references
/// (registers `base + argc ..`) is still inlined when `argc >= 1` and at most [`I6E_MAX_CLEARS`] such registers exist:
/// the expansion starts with one `Move r <- base` per such register `r`, which overwrites (and so releases) whatever `r`
/// holds with the first argument (a scalar by I3), exactly at the point where the call's entry would have released it.
/// The release point of every reference is therefore unchanged; the cost is one step per cleared register instead of
/// the call's entry and return.
pub(crate) const I6_RULE_E: u8 = 8;
/// The largest number of residue registers rule E clears at one site (above it the site keeps its call).
pub(crate) const I6E_MAX_CLEARS: usize = 4;
/// Every rule-I6 refinement.
pub(crate) const I6_RULES_ALL: u8 = I6_RULE_A | I6_RULE_B | I6_RULE_C | I6_RULE_E;

#[cfg(any(test, feature = "test-seams"))]
thread_local! {
    /// Test seam: which rule-I6 refinements are enabled (bits [`I6_RULE_A`], [`I6_RULE_B`], [`I6_RULE_C`]); used to
    /// measure each refinement's contribution separately. Absent from distribution builds (all enabled there).
    pub(crate) static I6_RULES: std::cell::Cell<u8> = const { std::cell::Cell::new(I6_RULES_ALL) };
}

/// Test seam (see [`I6_RULES`]): selects the rule-I6 refinements by mask (`1` = A, `2` = B, `4` = C). Test builds
/// only; not part of any language or API contract.
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub fn set_i6_rules_for_tests(mask: u8) {
    I6_RULES.with(|c| c.set(mask));
}

/// The enabled rule-I6 refinements (all of them outside test builds).
fn i6_rules() -> u8 {
    #[cfg(any(test, feature = "test-seams"))]
    {
        I6_RULES.with(std::cell::Cell::get)
    }
    #[cfg(not(any(test, feature = "test-seams")))]
    {
        I6_RULES_ALL
    }
}

/// Whether the deliberately unsound test mutant of rule I6 is active (always `false` outside test builds).
fn i6_force_scalar() -> bool {
    #[cfg(any(test, feature = "test-seams"))]
    {
        I6_FORCE_SCALAR.with(std::cell::Cell::get)
    }
    #[cfg(not(any(test, feature = "test-seams")))]
    {
        false
    }
}

fn scalar(t: &TypeExpr) -> bool {
    matches!(
        t,
        TypeExpr::Prim(PrimTy::Int | PrimTy::Float | PrimTy::Bool)
    )
}

fn scalar_const(consts: &ConstPool, k: pura_bytecode::ConstIdx) -> bool {
    matches!(
        consts.get(k),
        Some(Const::Int(_) | Const::Float(_) | Const::Bool(_))
    )
}

/// I1–I4: whether `g` may be inlined at all.
fn eligible(g: &FunctionChunk, consts: &ConstPool) -> bool {
    if g.kind != FunctionKind::Plain
        || !g.captures.is_empty()
        || g.code.is_empty()
        || g.code.len() > INLINE_MAX_BODY
        || g.params_ty.len() != usize::from(g.arity)
        || (!g.is_generic() && (!scalar(&g.ret_ty) || !g.params_ty.iter().all(scalar)))
    {
        return false;
    }
    let n = g.code.len() as u32;
    g.code.iter().enumerate().all(|(pc, i)| match i {
        Instr::LoadConst { k, .. } => scalar_const(consts, *k),
        Instr::Move { .. }
        | Instr::IntArith { .. }
        | Instr::FloatArith { .. }
        | Instr::NegInt { .. }
        | Instr::NegFloat { .. }
        | Instr::Not { .. }
        | Instr::IntCmp { .. }
        | Instr::FloatCmp { .. }
        | Instr::BoolEq { .. } => true,
        Instr::Jump { target } | Instr::JumpIfFalse { target, .. } => {
            target.0 as usize > pc && target.0 < n
        }
        Instr::Return { src } => src.is_some(),
        _ => false,
    }) && matches!(
        g.code.last(),
        Some(Instr::Return { .. } | Instr::Jump { .. })
    )
}

/// I3 at a site: `t` with the site's closed type arguments substituted for the callee's type parameters is `Int`,
/// `Float` or `Bool`. A parameter without a closed primitive argument (an open one, a composite, a missing one) does
/// not qualify; a non-parameter type qualifies only if it is itself scalar.
fn scalar_at(t: &TypeExpr, targs: &[TypeExpr]) -> bool {
    match t {
        TypeExpr::Param(k) => targs.get(usize::from(*k)).is_some_and(scalar),
        other => scalar(other),
    }
}

// ---- Rule K: inlining a call through a function value whose target is statically known ----------------
//
// A `CallIndirect { base, argc, callee: c }` is inlined like a direct leaf call when the value in `c` is provably, at
// every execution of the site, an instance created by one known `MakeClosure` (or a plain function value created by one
// known `MakeFunc`) and every capture the body reads is resolved to a register of the caller:
//
// - **K1′ static target.** The callee register `c` has a unique reaching definition `d` at the site: `d` may write `c`
//   (counting every call's window `[base, ..)`, the iteration state windows and a cleanup run as writers of every
//   register they may touch), `d` dominates the site (every path from the entry passes through it), and no other
//   writer of `c` lies on any path from `d` to the site that does not pass through `d` again (including paths around a
//   loop back to the site). `d` is `MakeClosure { dst: c }`/`MakeFunc { dst: c }`, or `Move { dst: c, src: t }` whose
//   unique reaching definition of `t` is one of them. `c` is not open-capable (no closure can write it) and lies below
//   the site's window. Hence at every execution of the site `c` holds the instance created by the latest execution of
//   that creation (a closure created in a loop is a fresh instance per iteration; its captures are resolved by K3,
//   which does not depend on the instance). Such a site's result is a scalar (K2), so the reference analysis of I6
//   does not count its result write as a possible reference, inlined or not. (K1′ replaces an earlier, stricter K1 that
//   required every writer of `c` in the entry block.)
// - **K2 body.** The target is a non-generic closure body (or, through `MakeFunc`, a plain function satisfying I1-I4)
//   with no type arguments at its creation, `argc == arity`, scalar parameters, result and capture types, at most
//   `INLINE_MAX_BODY` instructions of the I2 set plus `GetUpval`/`SetUpval` of a cell slot and `GetCapture` of a value
//   slot. No call, heap access, loop or reference: the inlined code holds no reference and runs a bounded number of
//   instructions.
// - **K3 captures.** For each capture slot `k`, `caps[k]` at the creation `m` is resolved through its unique reaching
//   definition at `m` (as in K1′):
//   a cell slot whose reaching definition of `caps[k]` is `UpvalOpen { src: v }` with no `UpvalClose { reg: v }` anywhere
//   in the function: the upvalue of `v` is opened at most once per activation and stays open until the frame exits
//   (`UpvalOpen` returns the existing open upvalue of a register), so the closure's cell is the open upvalue of `v` and
//   its content **is** register `v` at the site (no call window, iteration state or cleanup run covers `v`, so nothing
//   but the frame's exit can close or release it): `GetUpval` becomes `Move dst <- v`, `SetUpval` becomes `Move v <- src`
//   (the same register write every holder of the upvalue observes). A value slot `caps[k] = w` qualifies when no
//   writer of `w` lies on a path from `m` to the site and `w` is not an upvalue register: `w` still holds the copied value, so
//   `GetCapture` becomes `Move dst <- w`.
// - I5, I6 and I7 apply unchanged (frame placement at the window, no reference in the callee's non-argument window
//   registers, growth bound and module fallback). The closure instance is still created and kept in `c`: object counts,
//   heap accounting and identity are unchanged; only the call protocol of the site disappears.
//
// Semantics, steps, depth and error locations follow the leaf rule's contract (module documentation): an inlined site
// no longer charges the call, argument-window and return steps and does not count toward the call depth.

/// Where an inlined closure body reads one capture slot from (rule K3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CapSrc {
    /// A cell slot whose upvalue is the caller's register (open for the whole activation).
    Open(Reg),
    /// A value slot whose copied value is still in the caller's register.
    Value(Reg),
}

thread_local! {
    /// Test seam: whether rule K runs (default on). Independent of [`INLINE_ENABLED`], which gates the whole
    /// pass.
    pub(crate) static CLOSURE_INLINE_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Test seam: enables or disables rule K (closure-site inlining) for the modules lowered on this thread.
/// Not part of any language or API contract.
#[doc(hidden)]
pub fn set_closure_inlining_for_tests(on: bool) {
    CLOSURE_INLINE_ENABLED.with(|c| c.set(on));
}

#[cfg(any(test, feature = "test-seams"))]
thread_local! {
    /// Test seam: call sites inlined by rule K in the modules lowered on this thread (proves the rule runs).
    pub(crate) static K_SITES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Test seam (see [`K_SITES`]): reads and resets the number of sites inlined by rule K on this thread.
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub fn take_closure_sites_for_tests() -> u64 {
    K_SITES.with(|c| c.replace(0))
}

/// Whether `i` may write register `x` of the frame that runs it (conservative): its destination(s), every register at
/// or above a call's window base (the callee's frame occupies and releases them), the hidden iteration state window,
/// and any register for a cleanup run. Exhaustive on purpose (no wildcard).
fn may_write(i: &Instr, x: u32) -> bool {
    use Instr as I;
    match i {
        I::LoadConst { dst, .. }
        | I::Move { dst, .. }
        | I::IntArith { dst, .. }
        | I::IntBits { dst, .. }
        | I::FloatArith { dst, .. }
        | I::NegInt { dst, .. }
        | I::NegFloat { dst, .. }
        | I::Not { dst, .. }
        | I::IntCmp { dst, .. }
        | I::FloatCmp { dst, .. }
        | I::BoolEq { dst, .. }
        | I::StrEq { dst, .. }
        | I::NewRecord { dst, .. }
        | I::GetField { dst, .. }
        | I::NewEnum { dst, .. }
        | I::GetTag { dst, .. }
        | I::GetPayload { dst, .. }
        | I::CompositeEq { dst, .. }
        | I::ValueEq { dst, .. }
        | I::ValueCmp { dst, .. }
        | I::MakeFunc { dst, .. }
        | I::MakeClosure { dst, .. }
        | I::GetCapture { dst, .. }
        | I::CellNew { dst, .. }
        | I::CellGet { dst, .. }
        | I::LoadSelf { dst }
        | I::ErrAppend { dst, .. }
        | I::CollNew { dst, .. }
        | I::IndexGet { dst, .. }
        | I::Len { dst, .. }
        | I::MakeWeak { dst, .. }
        | I::Upgrade { dst, .. }
        | I::UpvalOpen { dst, .. }
        | I::GetUpval { dst, .. }
        // Format 10: a key operation reads its operands in place and writes only `dst`.
        | I::CollKey { dst, .. } => dst.0 == x,
        // Format 11: a map match reads its operands in place and writes only `dst` (on one edge).
        I::MapMatch { dst, .. } => dst.is_some_and(|d| d.0 == x),
        I::Call { base, dst, .. }
        | I::CallNative { base, dst, .. }
        | I::CallNativeT { base, dst, .. } => x >= base.0 || dst.0 == x,
        I::CallIndirect { base, .. } => x >= base.0,
        I::CleanupRun { .. } => true,
        I::IterInit { state, .. } => (state.0..state.0.saturating_add(3)).contains(&x),
        I::IterNext {
            state, dst, dst2, ..
        } => {
            (state.0..state.0.saturating_add(3)).contains(&x)
                || dst.0 == x
                || dst2.is_some_and(|d| d.0 == x)
        }
        I::Jump { .. }
        | I::JumpIfFalse { .. }
        | I::Return { .. }
        | I::SetField { .. }
        | I::MatchDispatch { .. }
        | I::CellSet { .. }
        | I::CleanupPushClosure { .. }
        | I::CleanupPushDispose { .. }
        | I::CollExtend { .. }
        | I::IndexSet { .. }
        | I::MapSetInt { .. }
        | I::UpvalClose { .. }
        | I::SetUpval { .. } => false,
    }
}

/// The control-flow graph of one function at instruction granularity (rule K1′/K3′; same edges as the verifier's:
/// fallthrough, jumps, `JumpIfFalse`, `IterNext` exits and `MatchDispatch` arms; a failing instruction leaves the
/// function, which adds no intra-function edge).
struct Cfg {
    succ: Vec<Vec<usize>>,
    pred: Vec<Vec<usize>>,
}

#[cfg(any(test, feature = "test-seams"))]
thread_local! {
    /// Test seam: control-flow graphs built by rule K's flow analysis on this thread (one per function
    /// with an indirect site, none for the others).
    pub(crate) static CFG_BUILDS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

impl Cfg {
    fn new(f: &FunctionChunk) -> Cfg {
        #[cfg(any(test, feature = "test-seams"))]
        CFG_BUILDS.with(|c| c.set(c.get() + 1));
        let n = f.code.len();
        let mut succ = vec![Vec::new(); n];
        let mut pred = vec![Vec::new(); n];
        for (pc, i) in f.code.iter().enumerate() {
            let mut add = |t: usize| {
                if t < n {
                    succ[pc].push(t);
                    pred[t].push(pc);
                }
            };
            match i {
                Instr::Return { .. } => {}
                Instr::Jump { target } => add(target.0 as usize),
                Instr::JumpIfFalse { target, .. } => {
                    add(pc + 1);
                    add(target.0 as usize);
                }
                Instr::IterNext { exit, .. } => {
                    add(pc + 1);
                    add(exit.0 as usize);
                }
                Instr::MapMatch { none, .. } => {
                    add(pc + 1);
                    add(none.0 as usize);
                }
                Instr::MatchDispatch { arms, default, .. } => {
                    for (_, t) in arms {
                        add(t.0 as usize);
                    }
                    add(default.0 as usize);
                }
                _ => add(pc + 1),
            }
        }
        Cfg { succ, pred }
    }

    /// The instructions reachable from the `starts` along `edges` without entering `avoid` (the starts themselves are
    /// included unless equal to `avoid`). Linear in the size of the graph.
    fn reach(&self, starts: &[usize], avoid: usize, forward: bool) -> Vec<bool> {
        let edges = if forward { &self.succ } else { &self.pred };
        let mut seen = vec![false; edges.len()];
        let mut stack: Vec<usize> = starts.iter().copied().filter(|&s| s != avoid).collect();
        for &s in &stack {
            seen[s] = true;
        }
        while let Some(v) = stack.pop() {
            for &w in &edges[v] {
                if w != avoid && !seen[w] {
                    seen[w] = true;
                    stack.push(w);
                }
            }
        }
        seen
    }

    /// Whether `d` dominates `s`: every path from the entry to `s` passes through `d`.
    fn dominates(&self, d: usize, s: usize) -> bool {
        d == s || d == 0 || !self.reach(&[0], d, true)[s]
    }

    /// Whether some instruction on a path from `d` to `s` that does not pass through `d` again (including paths that
    /// pass through `s` and return to it) may write `x`.
    fn written_between(&self, f: &FunctionChunk, d: usize, s: usize, x: Reg) -> bool {
        let fwd = self.reach(&self.succ[d], d, true);
        let bwd = self.reach(&[s], d, false);
        f.code
            .iter()
            .enumerate()
            .any(|(pc, i)| fwd[pc] && bwd[pc] && pc != s && may_write(i, x.0))
            || (fwd[s] && may_write(&f.code[s], x.0))
    }

    /// The unique definition of `x` that reaches `at` on every path: a writer of `x` that dominates `at` with no other
    /// writer of `x` on any path between them. `None` when there is no such writer (several definitions may reach,
    /// or a path reaches `at` without one).
    fn unique_def(&self, f: &FunctionChunk, x: Reg, at: usize) -> Option<usize> {
        f.code
            .iter()
            .enumerate()
            .filter(|&(pc, i)| pc != at && may_write(i, x.0))
            .map(|(pc, _)| pc)
            .find(|&d| self.dominates(d, at) && !self.written_between(f, d, at, x))
    }
}

/// The most instruction visits rule K's flow analysis may spend on one function (each query is linear in the code
/// size; a site costs at most `2 + 2·captures` queries per writer examined). Charged before each site's analysis; a
/// function over the budget keeps its remaining sites (fail closed: refused, not assumed).
const K_FLOW_BUDGET: u64 = 1 << 22;

/// Whether register `x` is opened as an upvalue anywhere in `f` (a closure may then write it).
fn is_upval_reg(f: &FunctionChunk, x: Reg) -> bool {
    f.code
        .iter()
        .any(|i| matches!(i, Instr::UpvalOpen { src, .. } if *src == x))
}

/// Whether some instruction places a frame or hidden state over register `x` (a call's window at or below `x`, an
/// iteration state window containing it, or a cleanup run): such code may release or close what `x` holds.
fn window_covers(f: &FunctionChunk, x: Reg) -> bool {
    use Instr as I;
    f.code.iter().any(|i| match i {
        I::Call { base, .. }
        | I::CallNative { base, .. }
        | I::CallNativeT { base, .. }
        | I::CallIndirect { base, .. } => x.0 >= base.0,
        I::CleanupRun { .. } => true,
        I::IterInit { state, .. } | I::IterNext { state, .. } => {
            (state.0..state.0.saturating_add(3)).contains(&x.0)
        }
        _ => false,
    })
}

/// The index of the `Unit` constant in `consts`, if the module interned it.
fn unit_const(consts: &ConstPool) -> Option<pura_bytecode::ConstIdx> {
    consts
        .entries()
        .iter()
        .position(|c| matches!(c, Const::Unit))
        .and_then(|k| u32::try_from(k).ok())
        .map(pura_bytecode::ConstIdx)
}

/// K2: whether closure body `g` may be inlined at all (the capture slots are resolved per site by K3).
fn eligible_closure(g: &FunctionChunk, consts: &ConstPool) -> bool {
    use pura_bytecode::CaptureKind;
    // K2u: a `Unit` result is admitted when the module's constant pool holds the `Unit` constant (an inlined
    // `Return` without a value then writes it with a `LoadConst`, as the runtime return writes `Unit`).
    let unit_ret = matches!(g.ret_ty, TypeExpr::Prim(PrimTy::Unit));
    if g.kind != FunctionKind::ClosureBody
        || g.is_generic()
        || g.code.is_empty()
        || g.code.len() > INLINE_MAX_BODY
        || g.params_ty.len() != usize::from(g.arity)
        || !(scalar(&g.ret_ty) || unit_ret)
        || !g.params_ty.iter().all(scalar)
        || !g.captures.iter().all(|c| scalar(&c.ty))
    {
        return false;
    }
    let n = g.code.len() as u32;
    let slot = |idx: u16, kind: CaptureKind| {
        g.captures
            .get(usize::from(idx))
            .is_some_and(|c| c.kind == kind)
    };
    g.code.iter().enumerate().all(|(pc, i)| match i {
        Instr::LoadConst { k, .. } => scalar_const(consts, *k),
        Instr::Move { .. }
        | Instr::IntArith { .. }
        | Instr::FloatArith { .. }
        | Instr::NegInt { .. }
        | Instr::NegFloat { .. }
        | Instr::Not { .. }
        | Instr::IntCmp { .. }
        | Instr::FloatCmp { .. }
        | Instr::BoolEq { .. } => true,
        Instr::GetUpval { idx, .. } | Instr::SetUpval { idx, .. } => slot(*idx, CaptureKind::Cell),
        Instr::GetCapture { idx, .. } => slot(*idx, CaptureKind::Value),
        Instr::Jump { target } | Instr::JumpIfFalse { target, .. } => {
            target.0 as usize > pc && target.0 < n
        }
        Instr::Return { src } => src.is_some() || unit_ret,
        _ => false,
    }) && matches!(
        g.code.last(),
        Some(Instr::Return { .. } | Instr::Jump { .. })
    )
}

/// Why rule K left a `CallIndirect` site alone (census and tests; the first failing condition in check order).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum KRefusal {
    /// K1: the callee register is at or above the site's window base.
    CalleeInWindow,
    /// K1: the callee register is open-capable (a closure could write it).
    CalleeOpenCapable,
    /// K1′: no single definition of the callee register reaches the site on every path (two creations on different
    /// branches, a rebinding on a path back to the site, a parameter or capture on some path).
    NoUniqueDefinition,
    /// K1: no instruction writes the callee register (a parameter or a capture holds the function value).
    NoWriter,
    /// The function's flow-analysis budget ([`K_FLOW_BUDGET`]) is spent.
    Budget,
    /// K1: the reaching writer is not a `MakeClosure`/`MakeFunc` (or a `Move` from one).
    NotACreation,
    /// K2: the target is a plain function value that is generic, takes type arguments or fails the leaf rule.
    PlainTargetIneligible,
    /// K2: the closure body is not eligible (non-scalar types, generic, too long, a call, heap access, a loop...).
    BodyIneligible,
    /// K3: a cell capture is not the open upvalue of a caller register below the window.
    CellNotOpenRegister,
    /// K3: the open register is closed somewhere in the function.
    CellClosed,
    /// K3: a call window, iteration state or cleanup run covers the open register.
    CellCovered,
    /// K3: a value capture's register is open-capable or rewritten after the creation.
    ValueRewritten,
    /// The site is in the target's own body (recursion).
    Recursive,
    /// The argument count differs from the target's arity.
    Arity,
    /// I5/I7: frame guard or growth limit.
    Growth,
    /// I6: a register of the inlined window may hold a reference.
    I6Reference,
}

#[cfg(any(test, feature = "test-seams"))]
thread_local! {
    /// Test seam: the rule-K decision of every `CallIndirect` site considered on this thread (function, pc, refusal or
    /// `None` when the site was selected for inlining).
    pub(crate) static K_CENSUS: std::cell::RefCell<Vec<(usize, usize, Option<KRefusal>)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Records one rule-K site decision (test builds only; no effect otherwise).
#[allow(unused_variables)]
fn k_census(fi: usize, pc: usize, why: Option<KRefusal>) {
    #[cfg(any(test, feature = "test-seams"))]
    {
        K_CENSUS.with(|c| c.borrow_mut().push((fi, pc, why)));
    }
}

/// Test seam: takes the rule-K census of this thread as `(function, pc, "inlined" or the refusal name)`.
#[cfg(feature = "test-seams")]
#[doc(hidden)]
pub fn take_closure_census_for_tests() -> Vec<(usize, usize, String)> {
    K_CENSUS.with(|c| {
        c.borrow_mut()
            .drain(..)
            .map(|(f, pc, w)| {
                (
                    f,
                    pc,
                    w.map_or_else(|| "inlined".to_string(), |r| format!("{r:?}")),
                )
            })
            .collect()
    })
}

/// The outcome of [`resolve_indirect`]: the target function and its capture sources, or the refusal.
type KResolution = Result<(usize, Vec<CapSrc>), KRefusal>;

/// K1 + K3 at a `CallIndirect` site `s` of `f` (entry block length `e`): the target function and, for a closure, where
/// each of its capture slots is read from; otherwise the first failing condition.
#[allow(clippy::too_many_arguments)]
fn resolve_indirect(
    f: &FunctionChunk,
    cfg: &Cfg,
    s: usize,
    callee: Reg,
    base: Reg,
    chunks: &[FunctionChunk],
    ok_plain: &[bool],
    ok_closure: &[bool],
) -> KResolution {
    use pura_bytecode::CaptureKind;
    use KRefusal as R;
    if callee.0 >= base.0 {
        return Err(R::CalleeInWindow);
    }
    if is_upval_reg(f, callee) {
        return Err(R::CalleeOpenCapable);
    }
    // K1′: the callee register's unique reaching definition `d` (it dominates the site and no other writer lies on any
    // path from it to the site), a creation or a `Move` from one.
    if !f.code.iter().any(|i| may_write(i, callee.0)) {
        return Err(R::NoWriter);
    }
    let d = cfg.unique_def(f, callee, s).ok_or(R::NoUniqueDefinition)?;
    let m = match &f.code[d] {
        Instr::MakeClosure { dst, .. } | Instr::MakeFunc { dst, .. } if *dst == callee => d,
        Instr::Move { dst, src } if *dst == callee => {
            let m = cfg.unique_def(f, *src, d).ok_or(R::NotACreation)?;
            match &f.code[m] {
                Instr::MakeClosure { dst, .. } | Instr::MakeFunc { dst, .. } if dst == src => m,
                _ => return Err(R::NotACreation),
            }
        }
        _ => return Err(R::NotACreation),
    };
    match &f.code[m] {
        Instr::MakeFunc { func, targs, .. } => {
            let gi = func.0 as usize;
            // A generic function is never resolved here (its result type depends on type arguments).
            if targs.is_empty()
                && ok_plain.get(gi).copied().unwrap_or(false)
                && chunks.get(gi).is_some_and(|g| !g.is_generic())
            {
                Ok((gi, Vec::new()))
            } else {
                Err(R::PlainTargetIneligible)
            }
        }
        Instr::MakeClosure {
            func, targs, caps, ..
        } => {
            let gi = func.0 as usize;
            if !targs.is_empty() || !ok_closure.get(gi).copied().unwrap_or(false) {
                return Err(R::BodyIneligible);
            }
            let g = chunks.get(gi).ok_or(R::BodyIneligible)?;
            if g.captures.len() != caps.len() {
                return Err(R::BodyIneligible);
            }
            let mut map = Vec::with_capacity(caps.len());
            for (slot, &h) in g.captures.iter().zip(caps) {
                match slot.kind {
                    CaptureKind::Cell => {
                        let k = cfg.unique_def(f, h, m).ok_or(R::CellNotOpenRegister)?;
                        let Instr::UpvalOpen { dst, src: v, .. } = &f.code[k] else {
                            return Err(R::CellNotOpenRegister);
                        };
                        if *dst != h || v.0 >= base.0 {
                            return Err(R::CellNotOpenRegister);
                        }
                        if f.code
                            .iter()
                            .any(|i| matches!(i, Instr::UpvalClose { reg } if reg == v))
                        {
                            return Err(R::CellClosed);
                        }
                        if window_covers(f, *v) {
                            return Err(R::CellCovered);
                        }
                        map.push(CapSrc::Open(*v));
                    }
                    CaptureKind::Value => {
                        // The copied value is still in `h` at the site: no writer of `h` on a path from the creation
                        // to the site (the creation dominates the site: it dominates `d`, which dominates the site).
                        if h.0 >= base.0 || is_upval_reg(f, h) || cfg.written_between(f, m, s, h) {
                            return Err(R::ValueRewritten);
                        }
                        map.push(CapSrc::Value(h));
                    }
                }
            }
            Ok((gi, map))
        }
        _ => Err(R::NotACreation),
    }
}

/// The registers of `f` that may hold a reference at some point (flow-insensitive, conservative): parameters of a
/// non-scalar type, the destinations of every instruction that may produce a reference, and (to a fixpoint bounded by
/// [`REF_FIXPOINT_ROUNDS`], then all of them) the destinations of `Move`s from such registers.
///
/// `scalar_dst` (in lockstep with `f.code`, or empty when unavailable) is the lowering's evidence that an instruction's
/// destination has a scalar static type (`Int`, `Float`, `Bool`, `Unit`). It is consulted only for `IndexGet`,
/// `CallNativeT` and `CallIndirect` (result in its window base), whose result type the instruction itself does
/// not carry: such an instruction with evidence never writes a reference, so its destination is not marked. Without evidence (missing, `false`, or a length mismatch) the
/// destination stays a possible reference.
#[cfg(test)]
fn ref_regs(
    f: &FunctionChunk,
    all: &[FunctionChunk],
    consts: &ConstPool,
    scalar_dst: &[bool],
) -> Vec<bool> {
    ref_regs_k(f, all, consts, scalar_dst, &[])
}

/// [`ref_regs`] where `scalar_indirect[pc]` marks a `CallIndirect` whose target rule K1 proved and whose result type
/// rule K2 proved scalar: its result register receives a scalar (whether or not the site is then inlined), so that
/// write alone does not make the register a possible reference.
fn ref_regs_k(
    f: &FunctionChunk,
    all: &[FunctionChunk],
    consts: &ConstPool,
    scalar_dst: &[bool],
    scalar_indirect: &[bool],
) -> Vec<bool> {
    let rules = i6_rules();
    let evidence_ok = rules & I6_RULE_A != 0 && scalar_dst.len() == f.code.len();
    let force = i6_force_scalar();
    let scalar_at_pc =
        |pc: usize| force || (evidence_ok && scalar_dst.get(pc).copied().unwrap_or(false));

    let n = f.num_registers as usize;
    let mut r = vec![false; n];
    let mark = |r: &mut Vec<bool>, x: Reg| {
        if let Some(e) = r.get_mut(x.0 as usize) {
            *e = true;
        }
    };
    for (i, t) in f.params_ty.iter().enumerate() {
        if !scalar(t) {
            mark(&mut r, Reg(i as u32));
        }
    }
    // Registers an `UpvalOpen` names (a captured `var`'s dedicated register) are possible references: a closure may
    // write a reference of the element type through the open upvalue at any call, which no definition in this body
    // shows, so neither the typed evidence (A), the transient copies (B) nor the confined definitions (C) can clear
    // them. (Defense in depth: the verifier also keeps those registers below every call's argument window, so no
    // inlined callee region covers them.) Refinement (as in the VM's own reference set): in a non-generic
    // function, an `UpvalOpen` whose element type is a scalar primitive (`Int`, `Float`, `Bool`, `Unit`) does not mark
    // its register: the verifier types every write to an open register and every `SetUpval` by that element type, so a
    // closure writes only scalars there; the register's own definitions in this body are still classified as usual.
    for i in &f.code {
        if let Instr::UpvalOpen { src, ty, .. } = i {
            let scalar_cell = !f.is_generic()
                && match ty {
                    pura_bytecode::TypeRef::Open(k) => {
                        f.type_exprs.get(*k as usize).is_some_and(|t| {
                            matches!(
                                t,
                                TypeExpr::Prim(
                                    PrimTy::Int | PrimTy::Float | PrimTy::Bool | PrimTy::Unit
                                )
                            )
                        })
                    }
                    _ => false,
                };
            if !scalar_cell {
                mark(&mut r, *src);
            }
        }
    }
    use Instr as I;
    let confined = if rules & I6_RULE_C != 0 {
        confined_defs(f)
    } else {
        Vec::new()
    };
    for (pc, i) in f.code.iter().enumerate() {
        if let Some(d) = confined.get(pc).copied().flatten() {
            // A confined definition (see [`confined_defs`]): the reference lives in its own register only until the
            // next instruction copies it to `d` and the one after overwrites it, so `d`, not the definition's
            // register, is the reference holder.
            mark(&mut r, d);
            continue;
        }
        // Exhaustive on purpose (no wildcard): a new instruction does not compile until it is classified here.
        match i {
            I::LoadConst { dst, k } => {
                if !matches!(
                    consts.get(*k),
                    Some(Const::Int(_) | Const::Float(_) | Const::Bool(_) | Const::Unit)
                ) {
                    mark(&mut r, *dst);
                }
            }
            I::IntArith { .. }
            | I::IntBits { .. }
            | I::FloatArith { .. }
            | I::NegInt { .. }
            | I::NegFloat { .. }
            | I::Not { .. }
            | I::IntCmp { .. }
            | I::FloatCmp { .. }
            | I::BoolEq { .. }
            | I::StrEq { .. }
            | I::CompositeEq { .. }
            | I::ValueEq { .. }
            | I::ValueCmp { .. }
            | I::GetTag { .. }
            | I::Len { .. }
            // Format 10: a key operation's result is a `Bool` (`Unit` for `List.push`).
            | I::CollKey { .. }
            // Format 11: a map match writes only an inline scalar.
            | I::MapMatch { .. }
            | I::Jump { .. }
            | I::JumpIfFalse { .. }
            | I::Return { .. }
            | I::SetField { .. }
            | I::MatchDispatch { .. }
            | I::CellSet { .. }
            | I::CleanupPushClosure { .. }
            | I::CleanupPushDispose { .. }
            | I::CollExtend { .. }
            | I::IndexSet { .. }
            | I::MapSetInt { .. }
            | I::Move { .. } => {}
            I::Call { func, dst, .. } => {
                let scalar_ret = all.get(func.0 as usize).is_some_and(|c| {
                    matches!(
                        c.ret_ty,
                        TypeExpr::Prim(PrimTy::Int | PrimTy::Float | PrimTy::Bool | PrimTy::Unit)
                    )
                });
                if !scalar_ret {
                    mark(&mut r, *dst);
                }
            }
            // Typed evidence from lowering: a scalar result is never a reference (rule I6, typed form).
            I::CallNativeT { dst, .. } | I::IndexGet { dst, .. } if scalar_at_pc(pc) => {
                let _ = dst;
            }
            I::CallNative { dst, .. }
            | I::CallNativeT { dst, .. }
            | I::NewRecord { dst, .. }
            | I::GetField { dst, .. }
            | I::NewEnum { dst, .. }
            | I::GetPayload { dst, .. }
            | I::MakeFunc { dst, .. }
            | I::MakeClosure { dst, .. }
            | I::GetCapture { dst, .. }
            | I::CellNew { dst, .. }
            | I::CellGet { dst, .. }
            | I::LoadSelf { dst }
            | I::CleanupRun { dst, .. }
            | I::ErrAppend { dst, .. }
            | I::CollNew { dst, .. }
            | I::IndexGet { dst, .. }
            | I::MakeWeak { dst, .. }
            | I::Upgrade { dst, .. }
            // An open upvalue's register and a read upvalue may hold any value type: conservatively a reference.
            | I::UpvalOpen { dst, .. }
            | I::GetUpval { dst, .. } => mark(&mut r, *dst),
            I::UpvalClose { .. } | I::SetUpval { .. } => {}
            // Rule K2 (a proven scalar target) or rule A (the lowering's static result type): the result
            // written to the window base is a scalar.
            I::CallIndirect { .. }
                if scalar_indirect.get(pc).copied().unwrap_or(false) || scalar_at_pc(pc) => {}
            I::CallIndirect { base, .. } => mark(&mut r, *base),
            I::IterInit { state, .. } => mark(&mut r, *state),
            I::IterNext {
                state, dst, dst2, ..
            } => {
                mark(&mut r, *state);
                mark(&mut r, *dst);
                if let Some(d) = dst2 {
                    mark(&mut r, *d);
                }
            }
        }
    }
    let transient = if rules & I6_RULE_B != 0 {
        transient_window_moves(f, &scalar_at_pc)
    } else {
        Vec::new()
    };
    for round in 0..=REF_FIXPOINT_ROUNDS {
        let mut changed = false;
        for (pc, i) in f.code.iter().enumerate() {
            if transient.get(pc).copied().unwrap_or(false) {
                continue;
            }
            if let I::Move { dst, src } = i {
                let from =
                    round == REF_FIXPOINT_ROUNDS || r.get(src.0 as usize).copied().unwrap_or(true);
                if from && !r.get(dst.0 as usize).copied().unwrap_or(true) {
                    mark(&mut r, *dst);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    r
}

/// The `Move`s of `f` whose destination holds the copied value only transiently, never at any call site: a `Move b <- s`
/// followed, in straight-line code, by a `CallNativeT` with `base == dst == b` whose result has scalar evidence, where
/// every instruction strictly between them is a scalar register instruction (`LoadConst`, `Move`, `IntArith`,
/// `FloatArith`, `NegInt`, `NegFloat`, `Not`, `IntCmp`, `FloatCmp`, `BoolEq`) that names no operand `b`. No call,
/// branch or return lies between the copy and the native call that overwrites `b` with a scalar (an error in between
/// ends the frame), and `b` is not read in between, so the copy can reach no other register and no callee window: it
/// is not a reference source for rule I6. Every other `Move` is classified as before. At most [`TRANSIENT_SCAN`]
/// instructions are examined per `Move`.
fn transient_window_moves(f: &FunctionChunk, scalar_at_pc: &dyn Fn(usize) -> bool) -> Vec<bool> {
    use Instr as I;
    let mut out = vec![false; f.code.len()];
    for (pc, i) in f.code.iter().enumerate() {
        let I::Move { dst: b, .. } = i else {
            continue;
        };
        let names_b = |r: &Reg| r == b;
        for (k, j) in f.code.iter().enumerate().skip(pc + 1).take(TRANSIENT_SCAN) {
            let clean = match j {
                I::CallNativeT { base, dst, .. } => {
                    if base == b && dst == b && scalar_at_pc(k) {
                        if let Some(e) = out.get_mut(pc) {
                            *e = true;
                        }
                    }
                    false
                }
                I::LoadConst { dst, .. } => !names_b(dst),
                I::Move { dst, src } => !names_b(dst) && !names_b(src),
                I::IntArith { dst, a, b: c, .. }
                | I::FloatArith { dst, a, b: c, .. }
                | I::IntCmp { dst, a, b: c, .. }
                | I::FloatCmp { dst, a, b: c, .. }
                | I::BoolEq { dst, a, b: c, .. } => !names_b(dst) && !names_b(a) && !names_b(c),
                I::NegInt { dst, a } | I::NegFloat { dst, a } | I::Not { dst, a } => {
                    !names_b(dst) && !names_b(a)
                }
                _ => false,
            };
            if !clean {
                break;
            }
        }
    }
    out
}

/// Whether instruction `i` writes a possible reference to its destination register regardless of evidence, and that
/// register: the constructors, `CollNew`, `CallNative` and the other reference-producing instructions classified as
/// such by [`ref_regs`]. Only these are candidates for [`confined_defs`].
fn ref_def_dst(i: &Instr) -> Option<Reg> {
    use Instr as I;
    match i {
        I::CollNew { dst, .. }
        | I::NewRecord { dst, .. }
        | I::NewEnum { dst, .. }
        | I::MakeFunc { dst, .. }
        | I::MakeClosure { dst, .. }
        | I::CellNew { dst, .. }
        | I::MakeWeak { dst, .. } => Some(*dst),
        _ => None,
    }
}

/// The confined reference definitions of `f`: `confined[pc] = Some(d)` when instruction `pc` creates a new object in
/// register `t` ([`ref_def_dst`]), `pc + 1` is `Move d <- t` with `d != t`, `pc + 2` writes `t` without reading it
/// (`LoadConst`, or a scalar `IntArith`/`FloatArith`/`IntCmp`/`FloatCmp`/`BoolEq` whose operands are not `t`), and
/// neither `pc + 1` nor `pc + 2` is a jump target. Then on every path the new object is in `t` only from `pc` to
/// `pc + 2`, where no call executes and no inlined body can run (inlined code replaces `Call` instructions only), and
/// the overwrite at `pc + 2` is an original instruction whose release behaviour inlining does not change. Its holder
/// for rule I6 is `d`. Every other definition of `t` is classified by its own instruction.
fn confined_defs(f: &FunctionChunk) -> Vec<Option<Reg>> {
    use Instr as I;
    let n = f.code.len();
    let mut target = vec![false; n];
    let mut hit = |t: &CodeOffset| {
        if let Some(e) = target.get_mut(t.0 as usize) {
            *e = true;
        }
    };
    for i in &f.code {
        match i {
            I::Jump { target } | I::JumpIfFalse { target, .. } => hit(target),
            I::MatchDispatch { arms, default, .. } => {
                for (_, t) in arms {
                    hit(t);
                }
                hit(default);
            }
            I::IterNext { exit, .. } => hit(exit),
            I::MapMatch { none, .. } => hit(none),
            _ => {}
        }
    }
    let mut out = vec![None; n];
    for (pc, slot) in out.iter_mut().enumerate() {
        let Some(t) = f.code.get(pc).and_then(ref_def_dst) else {
            continue;
        };
        let (Some(I::Move { dst: d, src }), Some(next)) = (f.code.get(pc + 1), f.code.get(pc + 2))
        else {
            continue;
        };
        let is_target = |k: usize| target.get(k).copied().unwrap_or(true);
        if *src != t || *d == t || is_target(pc + 1) || is_target(pc + 2) {
            continue;
        }
        let overwrites = match next {
            I::LoadConst { dst, .. } => *dst == t,
            I::IntArith { dst, a, b, .. }
            | I::FloatArith { dst, a, b, .. }
            | I::IntCmp { dst, a, b, .. }
            | I::FloatCmp { dst, a, b, .. }
            | I::BoolEq { dst, a, b, .. } => *dst == t && *a != t && *b != t,
            _ => false,
        };
        if overwrites {
            *slot = Some(*d);
        }
    }
    out
}

/// Rewrites a register operand of the callee to the caller's frame (`base + r`); `None` on overflow.
fn shift(r: Reg, base: u32) -> Option<Reg> {
    base.checked_add(r.0).map(Reg)
}

/// The callee's instruction `i` with every register shifted by `base` and every jump target mapped by `at` (callee pc →
/// caller pc). Only the instructions admitted by [`eligible`] or [`eligible_closure`] reach it; `caps` resolves the capture
/// slots of a closure body (rule K3; empty for a plain function).
fn relocate(i: &Instr, base: u32, at: &[u32], caps: &[CapSrc]) -> Option<Instr> {
    let s = |r: Reg| shift(r, base);
    Some(match i {
        // Rule K3: capture reads and writes become moves from/to the caller register that holds the capture.
        Instr::GetUpval { dst, idx } => match caps.get(usize::from(*idx))? {
            CapSrc::Open(v) => Instr::Move {
                dst: s(*dst)?,
                src: *v,
            },
            CapSrc::Value(_) => return None,
        },
        Instr::SetUpval { idx, src } => match caps.get(usize::from(*idx))? {
            CapSrc::Open(v) => Instr::Move {
                dst: *v,
                src: s(*src)?,
            },
            CapSrc::Value(_) => return None,
        },
        Instr::GetCapture { dst, idx } => match caps.get(usize::from(*idx))? {
            CapSrc::Value(w) => Instr::Move {
                dst: s(*dst)?,
                src: *w,
            },
            CapSrc::Open(_) => return None,
        },
        Instr::LoadConst { dst, k } => Instr::LoadConst {
            dst: s(*dst)?,
            k: *k,
        },
        Instr::Move { dst, src } => Instr::Move {
            dst: s(*dst)?,
            src: s(*src)?,
        },
        Instr::IntArith { op, dst, a, b } => Instr::IntArith {
            op: *op,
            dst: s(*dst)?,
            a: s(*a)?,
            b: s(*b)?,
        },
        Instr::FloatArith { op, dst, a, b } => Instr::FloatArith {
            op: *op,
            dst: s(*dst)?,
            a: s(*a)?,
            b: s(*b)?,
        },
        Instr::NegInt { dst, a } => Instr::NegInt {
            dst: s(*dst)?,
            a: s(*a)?,
        },
        Instr::NegFloat { dst, a } => Instr::NegFloat {
            dst: s(*dst)?,
            a: s(*a)?,
        },
        Instr::Not { dst, a } => Instr::Not {
            dst: s(*dst)?,
            a: s(*a)?,
        },
        Instr::IntCmp { op, dst, a, b } => Instr::IntCmp {
            op: *op,
            dst: s(*dst)?,
            a: s(*a)?,
            b: s(*b)?,
        },
        Instr::FloatCmp { op, dst, a, b } => Instr::FloatCmp {
            op: *op,
            dst: s(*dst)?,
            a: s(*a)?,
            b: s(*b)?,
        },
        Instr::BoolEq { ne, dst, a, b } => Instr::BoolEq {
            ne: *ne,
            dst: s(*dst)?,
            a: s(*a)?,
            b: s(*b)?,
        },
        Instr::Jump { target } => Instr::Jump {
            target: CodeOffset(*at.get(target.0 as usize)?),
        },
        Instr::JumpIfFalse { cond, target } => Instr::JumpIfFalse {
            cond: s(*cond)?,
            target: CodeOffset(*at.get(target.0 as usize)?),
        },
        _ => return None,
    })
}

/// The instructions that one inlined site emits for `g` at caller pc `start` (`Return`s expanded), with their spans,
/// or `None` when a register or offset would not be representable.
fn expand(
    g: &FunctionChunk,
    g_spans: &[Span],
    start: u32,
    base: u32,
    dst: Reg,
    caps: &[CapSrc],
    unit: Option<pura_bytecode::ConstIdx>,
) -> Option<(Vec<Instr>, Vec<Span>, Vec<u32>)> {
    // Callee pc → offset (from `start`) of its first emitted instruction; one extra entry for the end.
    let mut at = Vec::with_capacity(g.code.len() + 1);
    let mut len = 0u32;
    let last = g.code.len() - 1;
    for (pc, i) in g.code.iter().enumerate() {
        at.push(start.checked_add(len)?);
        len += match i {
            Instr::Return { src: Some(src) } => {
                u32::from(shift(*src, base)? != dst) + u32::from(pc != last)
            }
            Instr::Return { src: None } => 1 + u32::from(pc != last),
            _ => 1,
        };
    }
    let end = start.checked_add(len)?;
    at.push(end);
    let mut code = Vec::with_capacity(len as usize);
    let mut spans = Vec::with_capacity(len as usize);
    // The callee instruction each emitted instruction comes from (the origin table, see `SourceMap::origin`).
    let mut from = Vec::with_capacity(len as usize);
    for (pc, i) in g.code.iter().enumerate() {
        let span = g_spans.get(pc).copied().unwrap_or(Span::new(0, 0));
        if let Instr::Return { src } = i {
            match src {
                Some(src) => {
                    let src = shift(*src, base)?;
                    if src != dst {
                        code.push(Instr::Move { dst, src });
                        spans.push(span);
                        from.push(pc as u32);
                    }
                }
                // K2u: the runtime return without a value writes `Unit` to the result register.
                None => {
                    code.push(Instr::LoadConst { dst, k: unit? });
                    spans.push(span);
                    from.push(pc as u32);
                }
            }
            if pc != last {
                code.push(Instr::Jump {
                    target: CodeOffset(end),
                });
                spans.push(span);
                from.push(pc as u32);
            }
        } else {
            code.push(relocate(i, base, &at, caps)?);
            spans.push(span);
            from.push(pc as u32);
        }
    }
    Some((code, spans, from))
}

/// Remaps a jump target of the caller through `map` (old pc → new pc; one extra entry for the end of the code).
fn remap(t: &mut CodeOffset, map: &[u32]) -> bool {
    match map.get(t.0 as usize) {
        Some(n) => {
            t.0 = *n;
            true
        }
        None => false,
    }
}

/// Inlines the qualifying call sites of every function in `funcs` (each with its spans, in lockstep). `budget` is the
/// number of instructions the module may still grow by (the lowering instruction budget left). Returns the number of
/// inlined sites. A function is rewritten only when its whole rewrite succeeds; otherwise it is left unchanged.
pub(crate) fn inline_leaves(
    funcs: &mut [(FunctionChunk, Vec<Span>, Vec<bool>)],
    pool_mut: &mut ConstPool,
    budget: u64,
    origins: &mut Vec<Vec<(u32, u32)>>,
) -> u64 {
    // The origin table (diagnostics only): for every rewritten function, the pre-inlining `(function, instruction)` of
    // each instruction; empty for a function the pass leaves unchanged.
    origins.clear();
    origins.resize(funcs.len(), Vec::new());
    // Read-only view of the pool for the whole analysis and rewrite; the only mutation is the K2u commit at the end.
    let consts: &ConstPool = pool_mut;
    if !INLINE_ENABLED.with(std::cell::Cell::get) {
        return 0;
    }
    let chunks: Vec<FunctionChunk> = funcs.iter().map(|(c, _, _)| c.clone()).collect();
    let spans_of: Vec<Vec<Span>> = funcs.iter().map(|(_, s, _)| s.clone()).collect();
    let ok: Vec<bool> = chunks.iter().map(|g| eligible(g, consts)).collect();
    let k_on = CLOSURE_INLINE_ENABLED.with(std::cell::Cell::get);
    // K2u: an inlined `Unit`-result body writes the `Unit` constant. If the pool lacks it, the expansion uses the index
    // the constant WILL get (`consts.len()`: nothing else is interned during the pass) and the constant is interned
    // only after the pass commits with at least one such site; a module without such a site, or one that falls back,
    // keeps its pool unchanged.
    let unit_existing = unit_const(consts);
    let unit_next = u32::try_from(consts.len())
        .ok()
        .map(pura_bytecode::ConstIdx);
    let unit = unit_existing.or(unit_next);
    let mut unit_used_new = false;
    let ok_closure: Vec<bool> = chunks
        .iter()
        .map(|g| k_on && eligible_closure(g, consts))
        .collect();
    if !ok.iter().any(|&b| b) && !ok_closure.iter().any(|&b| b) {
        return 0;
    }
    #[cfg(any(test, feature = "test-seams"))]
    let mut k_total = 0u64;
    let mut total = 0u64;
    // Exact net instructions the pass adds (each inlined site replaces its `Call` by the expansion).
    let mut added = 0i64;
    for (fi, (f, f_spans, f_scalar)) in funcs.iter_mut().enumerate() {
        if f.code.len() != f_spans.len() {
            continue;
        }
        // Rule K1′/K3 resolution of every indirect site (independent of the reference analysis). The flow analysis is
        // charged before each site: a site's worst case is `(2 + 2·captures) · writers` linear queries.
        // No flow analysis for a function without an indirect site (it would only cost compile time).
        let has_indirect = f
            .code
            .iter()
            .any(|i| matches!(i, Instr::CallIndirect { .. }));
        let cfg = if k_on && has_indirect {
            Some(Cfg::new(f))
        } else {
            None
        };
        let n = f.code.len() as u64;
        let mut spent = 0u64;
        let resolved: Vec<Option<KResolution>> = f
            .code
            .iter()
            .enumerate()
            .map(|(pc, i)| match (i, &cfg) {
                (Instr::CallIndirect { base, callee, .. }, Some(cfg)) => {
                    let writers = f.code.iter().filter(|j| may_write(j, callee.0)).count() as u64;
                    let max_caps = chunks
                        .iter()
                        .map(|g| g.captures.len() as u64)
                        .max()
                        .unwrap_or(0);
                    let cost = (4 + 4 * max_caps)
                        .saturating_mul(writers.max(1))
                        .saturating_mul(n.max(1));
                    spent = spent.saturating_add(cost);
                    if spent > K_FLOW_BUDGET {
                        return Some(Err(KRefusal::Budget));
                    }
                    Some(resolve_indirect(
                        f,
                        cfg,
                        pc,
                        *callee,
                        *base,
                        &chunks,
                        &ok,
                        &ok_closure,
                    ))
                }
                _ => None,
            })
            .collect();
        let scalar_indirect: Vec<bool> =
            resolved.iter().map(|r| matches!(r, Some(Ok(_)))).collect();
        let refs = ref_regs_k(f, &chunks, consts, f_scalar, &scalar_indirect);
        let n_before = f.num_registers;
        let cap = n_before.max(INLINE_FRAME_GUARD);
        let mut n_after = n_before;
        let mut growth = 0usize;
        // Sites decided first (so the growth limits apply before anything is rebuilt): (pc, callee, result register,
        // capture resolution, rule E clears).
        type Site = (usize, usize, Reg, Vec<CapSrc>, Vec<u32>);
        let mut sites: Vec<Site> = Vec::new();
        for (pc, i) in f.code.iter().enumerate() {
            let (gi, base, argc, targs, caps): (usize, &Reg, &u16, &[TypeExpr], Vec<CapSrc>) =
                match i {
                    Instr::Call {
                        func,
                        base,
                        argc,
                        targs,
                        ..
                    } => {
                        let gi = func.0 as usize;
                        if gi == fi || !ok.get(gi).copied().unwrap_or(false) {
                            continue;
                        }
                        (gi, base, argc, targs.as_slice(), Vec::new())
                    }
                    // Rule K: a call through a function value whose target is statically known.
                    Instr::CallIndirect { base, argc, .. } if k_on => {
                        let (gi, caps) = match resolved[pc].clone() {
                            Some(Ok(t)) => t,
                            Some(Err(why)) => {
                                k_census(fi, pc, Some(why));
                                continue;
                            }
                            None => continue,
                        };
                        if gi == fi {
                            k_census(fi, pc, Some(KRefusal::Recursive));
                            continue;
                        }
                        (gi, base, argc, &[][..], caps)
                    }
                    _ => continue,
                };
            let g = &chunks[gi];
            let indirect = matches!(i, Instr::CallIndirect { .. });
            let refuse = |why: KRefusal| {
                if indirect {
                    k_census(fi, pc, Some(why));
                }
            };
            if *argc != g.arity {
                refuse(KRefusal::Arity);
                continue;
            }
            // A generic callee only at a site whose type arguments make its whole signature scalar (I3 at the site);
            // a non-generic callee only at a site without type arguments (checked by `eligible` and here).
            if g.is_generic() {
                if targs.len() != g.generic_params.len()
                    || !scalar_at(&g.ret_ty, targs)
                    || !g.params_ty.iter().all(|t| scalar_at(t, targs))
                {
                    continue;
                }
            } else if !targs.is_empty() {
                continue;
            }
            let Some(end) = base.0.checked_add(g.num_registers) else {
                refuse(KRefusal::Growth);
                continue;
            };
            if end > cap {
                refuse(KRefusal::Growth);
                continue;
            }
            // I6: the non-argument callee registers inside the caller's window hold no reference, or (rule E) each
            // one that may is released by an explicit overwrite at the start of the expansion.
            let lo = base.0.saturating_add(u32::from(*argc)) as usize;
            let hi = (end.min(n_before)) as usize;
            let clears: Vec<u32> = (lo..hi)
                .filter(|&r| refs.get(r).copied().unwrap_or(true))
                .map(|r| r as u32)
                .collect();
            if !clears.is_empty()
                && (i6_rules() & I6_RULE_E == 0 || *argc == 0 || clears.len() > I6E_MAX_CLEARS)
            {
                refuse(KRefusal::I6Reference);
                continue;
            }
            let dst = match i {
                Instr::Call { dst, .. } => *dst,
                _ => *base,
            };
            // Rule E step guard: a site with clears is inlined only if no execution takes more steps than the call it
            // replaces (the call: `Call` + its arguments + `Return` = 2 + argc; the expansion adds the clears and, on
            // the path through each `Return`, its result `Move` and `Jump`). An inlining that added steps would make a
            // metered program exhaust its budget earlier (reduced admission).
            if !clears.is_empty() {
                let last = g.code.len().saturating_sub(1);
                let worst = g
                    .code
                    .iter()
                    .enumerate()
                    .filter_map(|(gpc, gi)| match gi {
                        Instr::Return { src: Some(s) } => {
                            Some(u64::from(shift(*s, base.0) != Some(dst)) + u64::from(gpc != last))
                        }
                        _ => None,
                    })
                    .max()
                    .unwrap_or(0);
                if clears.len() as u64 + worst > 2 + u64::from(*argc) {
                    // For a rule-K site, the residue cannot be released within the call's steps: an I6 refusal.
                    refuse(KRefusal::I6Reference);
                    continue;
                }
            }
            // Upper bound of what the site adds (a `Return` expands to at most two instructions, plus the clears); the
            // per-function cap is a fixed criterion (independent of any configured limit), so the decision is
            // deterministic.
            let add = g.code.len() * 2 + clears.len();
            if growth + add > INLINE_MAX_GROWTH_PER_FUNCTION {
                refuse(KRefusal::Growth);
                continue;
            }
            growth += add;
            n_after = n_after.max(end);
            if indirect {
                k_census(fi, pc, None);
            }
            sites.push((pc, gi, dst, caps, clears));
        }
        if sites.is_empty() {
            continue;
        }
        // Rebuild: old pc → new pc map first, then the code.
        let mut code = Vec::with_capacity(f.code.len() + growth);
        let mut spans = Vec::with_capacity(f.code.len() + growth);
        let mut map = Vec::with_capacity(f.code.len() + 1);
        let mut origin: Vec<(u32, u32)> = Vec::with_capacity(f.code.len() + growth);
        let mut next_site = 0usize;
        let mut failed = false;
        for (pc, i) in f.code.iter().enumerate() {
            let Ok(here) = u32::try_from(code.len()) else {
                failed = true;
                break;
            };
            map.push(here);
            if next_site < sites.len() && sites[next_site].0 == pc {
                let (_, gi, dst, ref caps, ref clears) = sites[next_site];
                next_site += 1;
                let base = match i {
                    Instr::Call { base, .. } | Instr::CallIndirect { base, .. } => *base,
                    _ => unreachable!("site is a call"),
                };
                // Rule E: the residue releases the call's entry would have made, at the same point.
                for &r in clears {
                    code.push(Instr::Move {
                        dst: Reg(r),
                        src: base,
                    });
                    spans.push(f_spans[pc]);
                    origin.push((fi as u32, pc as u32));
                }
                let Some(start) = here.checked_add(clears.len() as u32) else {
                    failed = true;
                    break;
                };
                if unit_existing.is_none()
                    && matches!(chunks[gi].ret_ty, TypeExpr::Prim(PrimTy::Unit))
                {
                    unit_used_new = true;
                }
                match expand(&chunks[gi], &spans_of[gi], start, base.0, dst, caps, unit) {
                    Some((c, s, from)) => {
                        code.extend(c);
                        spans.extend(s);
                        // A leaf callee or a K closure body is never itself rewritten (it has no call), so its pc is its
                        // own origin.
                        origin.extend(from.into_iter().map(|p| (gi as u32, p)));
                    }
                    None => {
                        failed = true;
                        break;
                    }
                }
            } else {
                code.push(i.clone());
                spans.push(f_spans[pc]);
                origin.push((fi as u32, pc as u32));
            }
        }
        let Ok(end) = u32::try_from(code.len()) else {
            continue;
        };
        if failed {
            continue;
        }
        map.push(end);
        // Caller jump targets (the inlined code's own targets are already final). Exhaustive over the instructions that
        // carry a code offset; inlined instructions are recognized by the site map and skipped.
        let mut inlined = vec![false; code.len()];
        for &(pc, ..) in &sites {
            let from = map[pc] as usize;
            let to = map[pc + 1] as usize;
            for e in &mut inlined[from..to] {
                *e = true;
            }
        }
        let mut good = true;
        for (k, i) in code.iter_mut().enumerate() {
            if inlined[k] {
                continue;
            }
            good &= match i {
                Instr::Jump { target } | Instr::JumpIfFalse { target, .. } => remap(target, &map),
                Instr::MatchDispatch { arms, default, .. } => {
                    arms.iter_mut().all(|(_, t)| remap(t, &map)) && remap(default, &map)
                }
                Instr::IterNext { exit, .. } => remap(exit, &map),
                Instr::MapMatch { none, .. } => remap(none, &map),
                _ => true,
            };
        }
        if !good {
            continue;
        }
        // Signed: an inlined site may also shrink the code (a one-instruction callee whose result is already in place).
        added += code.len() as i64 - f.code.len() as i64;
        f.code = code;
        *f_spans = spans;
        origins[fi] = origin;
        // The evidence described the code before rewriting: drop it, so no later reader can pair it with new pcs.
        f_scalar.clear();
        f.num_registers = n_after;
        total += sites.len() as u64;
        #[cfg(any(test, feature = "test-seams"))]
        {
            k_total += sites
                .iter()
                .filter(|(pc, ..)| {
                    matches!(chunks[fi].code.get(*pc), Some(Instr::CallIndirect { .. }))
                })
                .count() as u64;
        }
    }
    // I7 module fallback: when the inlined module would not fit the instruction budget left, the module is emitted
    // exactly as without the pass (all or nothing): inlining never makes a program that fits the budget refused, and
    // whether a site is inlined never depends on how close another function came to the limit.
    if u64::try_from(added).is_ok_and(|a| a > budget) {
        for ((f, f_spans, _), (c, s)) in funcs.iter_mut().zip(chunks.into_iter().zip(spans_of)) {
            *f = c;
            *f_spans = s;
        }
        origins.iter_mut().for_each(Vec::clear);
        #[cfg(test)]
        INLINE_FALLBACKS.with(|c| c.set(c.get() + 1));
        return 0;
    }
    if unit_used_new {
        // K2u commit: the expansions used `unit_next` for the `Unit` constant; intern it now. Nothing was interned in
        // between, so the index must match; otherwise the module falls back (fail closed, no rewritten code kept).
        let k = pool_mut.intern(Const::Unit);
        if Some(k) != unit_next {
            for ((f, f_spans, _), (c, s)) in funcs.iter_mut().zip(chunks.into_iter().zip(spans_of))
            {
                *f = c;
                *f_spans = s;
            }
            origins.iter_mut().for_each(Vec::clear);
            return 0;
        }
    }
    #[cfg(test)]
    INLINED_SITES.with(|c| c.set(c.get() + total));
    #[cfg(any(test, feature = "test-seams"))]
    K_SITES.with(|c| c.set(c.get() + k_total));
    total
}

#[cfg(test)]
mod confined_tests {
    use super::{confined_defs, FunctionChunk};
    use pura_bytecode::{CodeOffset, ConstIdx, Instr, NumBinOp, Reg, TypeRef};

    fn chunk(code: Vec<Instr>) -> FunctionChunk {
        let mut f = FunctionChunk::new("t", 0);
        f.num_registers = 8;
        f.code = code;
        f
    }
    fn new_coll(dst: u32) -> Instr {
        Instr::CollNew {
            dst: Reg(dst),
            ty: TypeRef::Instance(0),
            reserve: 0,
        }
    }

    #[test]
    fn create_copy_overwrite_is_confined_to_the_copy() {
        let f = chunk(vec![
            new_coll(2),
            Instr::Move {
                dst: Reg(1),
                src: Reg(2),
            },
            Instr::LoadConst {
                dst: Reg(2),
                k: ConstIdx(0),
            },
        ]);
        assert_eq!(confined_defs(&f), vec![Some(Reg(1)), None, None]);
    }

    #[test]
    fn a_read_of_the_temporary_before_its_overwrite_is_not_confined() {
        // `IntArith r2 <- r2 + r3`: reads the temporary, so the object could flow on; not confined.
        let f = chunk(vec![
            new_coll(2),
            Instr::Move {
                dst: Reg(1),
                src: Reg(2),
            },
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(2),
                a: Reg(2),
                b: Reg(3),
            },
        ]);
        assert_eq!(confined_defs(&f), vec![None, None, None]);
    }

    #[test]
    fn a_jump_into_the_window_is_not_confined() {
        // A jump to the overwrite (pc 2) lets a path reach it without the copy: not confined.
        let f = chunk(vec![
            new_coll(2),
            Instr::Move {
                dst: Reg(1),
                src: Reg(2),
            },
            Instr::LoadConst {
                dst: Reg(2),
                k: ConstIdx(0),
            },
            Instr::Jump {
                target: CodeOffset(2),
            },
        ]);
        assert_eq!(confined_defs(&f)[0], None);
    }

    #[test]
    fn no_overwrite_or_self_copy_is_not_confined() {
        let f = chunk(vec![
            new_coll(2),
            Instr::Move {
                dst: Reg(2),
                src: Reg(2),
            },
            Instr::LoadConst {
                dst: Reg(2),
                k: ConstIdx(0),
            },
        ]);
        assert_eq!(confined_defs(&f)[0], None, "self copy");
        let g = chunk(vec![
            new_coll(2),
            Instr::Move {
                dst: Reg(1),
                src: Reg(2),
            },
        ]);
        assert_eq!(confined_defs(&g)[0], None, "truncated window");
    }
}

#[cfg(test)]
mod transient_tests {
    use super::{ref_regs, transient_window_moves, FunctionChunk, TRANSIENT_SCAN};
    use pura_bytecode::{
        CodeOffset, ConstIdx, ConstPool, FuncIdx, Instr, NativeIdx, NumBinOp, Reg, TypeRef,
    };

    fn chunk(code: Vec<Instr>) -> FunctionChunk {
        let mut f = FunctionChunk::new("t", 0);
        f.num_registers = 8;
        f.code = code;
        f
    }
    fn mv(dst: u32, src: u32) -> Instr {
        Instr::Move {
            dst: Reg(dst),
            src: Reg(src),
        }
    }
    fn lc(dst: u32) -> Instr {
        Instr::LoadConst {
            dst: Reg(dst),
            k: ConstIdx(0),
        }
    }
    fn native(base: u32, dst: u32) -> Instr {
        Instr::CallNativeT {
            native: NativeIdx(0),
            base: Reg(base),
            argc: 2,
            dst: Reg(dst),
            ret: TypeRef::Instance(0),
        }
    }
    fn yes(_: usize) -> bool {
        true
    }
    fn no(_: usize) -> bool {
        false
    }

    /// `Move b <- s; LoadConst b+1; CallNativeT base b dst b` with scalar evidence: the copy is transient.
    #[test]
    fn receiver_copy_overwritten_by_a_scalar_native_is_transient() {
        let f = chunk(vec![mv(2, 0), lc(3), native(2, 2)]);
        assert_eq!(transient_window_moves(&f, &yes), vec![true, false, false]);
    }

    /// Without scalar evidence for the overwriting native the copy is not transient (the result may be a reference).
    #[test]
    fn no_scalar_evidence_is_not_transient() {
        let f = chunk(vec![mv(2, 0), lc(3), native(2, 2)]);
        assert_eq!(transient_window_moves(&f, &no), vec![false, false, false]);
        // Evidence only at another pc than the native's does not count either.
        let f = chunk(vec![mv(2, 0), lc(3), native(2, 2)]);
        assert_eq!(transient_window_moves(&f, &|pc| pc != 2), vec![false; 3]);
    }

    /// The native must both take its window at `b` and write its result to `b`.
    #[test]
    fn base_and_destination_must_both_be_the_copy() {
        let f = chunk(vec![mv(2, 0), lc(3), native(2, 4)]);
        assert!(!transient_window_moves(&f, &yes)[0], "dst != b");
        let f = chunk(vec![mv(2, 0), lc(3), native(4, 2)]);
        assert!(!transient_window_moves(&f, &yes)[0], "base != b");
    }

    /// A read of `b` in between could carry the reference on; a write of `b` in between is not the native's overwrite.
    #[test]
    fn naming_the_copy_in_between_is_not_transient() {
        let read = Instr::IntArith {
            op: NumBinOp::Add,
            dst: Reg(5),
            a: Reg(2),
            b: Reg(3),
        };
        let f = chunk(vec![mv(2, 0), read, native(2, 2)]);
        assert!(!transient_window_moves(&f, &yes)[0], "read as an operand");
        let f = chunk(vec![mv(2, 0), mv(6, 2), native(2, 2)]);
        assert!(!transient_window_moves(&f, &yes)[0], "copied on by a Move");
        let f = chunk(vec![mv(2, 0), lc(2), native(2, 2)]);
        assert!(
            !transient_window_moves(&f, &yes)[0],
            "overwritten in between"
        );
    }

    /// No call, branch or return may lie between the copy and the overwrite.
    #[test]
    fn control_flow_or_a_call_in_between_is_not_transient() {
        let call = Instr::Call {
            func: FuncIdx(0),
            base: Reg(4),
            argc: 0,
            dst: Reg(4),
            targs: Vec::new(),
        };
        let f = chunk(vec![mv(2, 0), call, native(2, 2)]);
        assert!(!transient_window_moves(&f, &yes)[0], "call");
        let jump = Instr::Jump {
            target: CodeOffset(2),
        };
        let f = chunk(vec![mv(2, 0), jump, native(2, 2)]);
        assert!(!transient_window_moves(&f, &yes)[0], "jump");
        let jif = Instr::JumpIfFalse {
            cond: Reg(5),
            target: CodeOffset(3),
        };
        let f = chunk(vec![mv(2, 0), jif, native(2, 2), lc(2)]);
        assert!(!transient_window_moves(&f, &yes)[0], "branch out");
        let ret = Instr::Return { src: Some(Reg(5)) };
        let f = chunk(vec![mv(2, 0), ret, native(2, 2)]);
        assert!(!transient_window_moves(&f, &yes)[0], "return");
        // Another native call in between (it may run with `b` in its window) ends the scan.
        let f = chunk(vec![mv(2, 0), native(5, 5), native(2, 2)]);
        assert!(!transient_window_moves(&f, &yes)[0], "other native");
    }

    /// The scan bound: the overwrite may be at most `TRANSIENT_SCAN` instructions after the copy (limit, limit + 1).
    #[test]
    fn scan_bound_is_exact() {
        let at = |gap: usize| {
            let mut code = vec![mv(2, 0)];
            code.extend((0..gap).map(|_| lc(3)));
            code.push(native(2, 2));
            transient_window_moves(&chunk(code), &yes)[0]
        };
        assert!(at(0), "adjacent");
        assert!(
            at(TRANSIENT_SCAN - 1),
            "overwrite exactly TRANSIENT_SCAN instructions after the copy"
        );
        assert!(!at(TRANSIENT_SCAN), "one more is not scanned");
    }

    /// Rule A's evidence is consulted only when it is in lockstep with the code: a length mismatch leaves the native's
    /// destination a possible reference; the matching length removes it. And evidence on an instruction that is not an
    /// `IndexGet`/`CallNativeT` (here a `Move` from a reference) is ignored.
    #[test]
    fn evidence_is_used_only_in_lockstep_and_only_for_typed_results() {
        let mut f = chunk(vec![lc(3), native(5, 6), mv(4, 7)]);
        f.params_ty = Vec::new();
        // r7 is a possible reference (a non-scalar CollNew destination) feeding the Move.
        f.code.push(Instr::CollNew {
            dst: Reg(7),
            ty: TypeRef::Instance(0),
            reserve: 0,
        });
        let consts = ConstPool::new();
        let all = [f.clone()];
        let ev = vec![false, true, true, false];
        let r = ref_regs(&f, &all, &consts, &ev);
        assert!(
            !r[6],
            "scalar-evidence native destination is not a reference"
        );
        assert!(r[4], "evidence on a Move is ignored");
        let r = ref_regs(&f, &all, &consts, &ev[..3]);
        assert!(r[6], "length mismatch: evidence unused");
        let r = ref_regs(&f, &all, &consts, &[false; 4]);
        assert!(r[6], "no evidence: possible reference");
    }

    /// A register named by an `UpvalOpen` is always a possible reference, also where rule B or rule C would exempt its
    /// definitions (each half discriminates: without the `UpvalOpen` the same register is not a possible reference).
    #[test]
    fn open_upvalue_registers_are_never_exempted() {
        let open = |src: u32| Instr::UpvalOpen {
            dst: Reg(1),
            src: Reg(src),
            ty: TypeRef::Instance(0),
        };
        let coll = |dst: u32| Instr::CollNew {
            dst: Reg(dst),
            ty: TypeRef::Instance(0),
            reserve: 0,
        };
        let mut consts = ConstPool::new();
        assert_eq!(
            consts.intern(pura_bytecode::Const::Int(0)).0,
            0,
            "lc() loads an Int"
        );
        // B: receiver copy into r2, overwritten by a scalar-evidence native; r2 is open-capable.
        let code = vec![coll(0), mv(2, 0), lc(3), native(2, 2)];
        let ev = [false, false, false, true];
        let f = chunk(code.clone());
        assert!(
            !ref_regs(&f, std::slice::from_ref(&f), &consts, &ev)[2],
            "B applies without the open register"
        );
        let mut with_open = code;
        with_open.push(open(2));
        let f = chunk(with_open);
        assert!(
            ref_regs(
                &f,
                std::slice::from_ref(&f),
                &consts,
                &[false, false, false, true, false]
            )[2],
            "B: open excluded"
        );
        // C: fresh object in r2 copied to r5, r2 overwritten next; r2 is open-capable.
        let code = vec![coll(2), mv(5, 2), lc(2)];
        let f = chunk(code.clone());
        assert!(
            !ref_regs(&f, std::slice::from_ref(&f), &consts, &[false; 3])[2],
            "C applies without the open register"
        );
        let mut with_open = code;
        with_open.push(open(2));
        let f = chunk(with_open);
        assert!(
            ref_regs(&f, std::slice::from_ref(&f), &consts, &[false; 4])[2],
            "C: open excluded"
        );
    }
}

#[cfg(test)]
mod closure_site_tests {
    //! Rule K1/K3 resolution on hand-built bytecode: each test pairs an accepted shape with the same shape violating one
    //! condition, so each half discriminates.
    use super::{eligible_closure, expand, resolve_indirect, CapSrc, Cfg, KRefusal};
    use pura_bytecode::{
        CaptureKind, CaptureSlot, CodeOffset, ConstIdx, ConstPool, FuncIdx, FunctionChunk,
        FunctionKind, Instr, NumBinOp, PrimTy, Reg, TypeExpr, TypeRef,
    };

    const INT: TypeExpr = TypeExpr::Prim(PrimTy::Int);

    /// Closure body 1: `fn(x: Int) -> Int { return x + <capture 0> }` with a capture slot of `kind`.
    fn body(kind: CaptureKind) -> FunctionChunk {
        let mut g = FunctionChunk::new("k", 1);
        g.kind = FunctionKind::ClosureBody;
        g.num_registers = 2;
        g.params_ty = vec![INT];
        g.ret_ty = INT;
        g.captures = vec![CaptureSlot { kind, ty: INT }];
        let read = match kind {
            CaptureKind::Cell => Instr::GetUpval {
                dst: Reg(1),
                idx: 0,
            },
            CaptureKind::Value => Instr::GetCapture {
                dst: Reg(1),
                idx: 0,
            },
        };
        g.code = vec![
            read,
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(1),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::Return { src: Some(Reg(1)) },
        ];
        g
    }

    fn main_of(code: Vec<Instr>) -> FunctionChunk {
        let mut f = FunctionChunk::new("main", 0);
        f.num_registers = 8;
        f.code = code;
        f
    }

    fn k0() -> Instr {
        Instr::LoadConst {
            dst: Reg(0),
            k: ConstIdx(0),
        }
    }

    /// The `CallIndirect` site of `f` resolved with the closure bodies `[main, body]`.
    fn resolve(f: &FunctionChunk, kind: CaptureKind) -> Result<(usize, Vec<CapSrc>), KRefusal> {
        let chunks = vec![f.clone(), body(kind)];
        assert!(
            eligible_closure(&chunks[1], &ConstPool::default()),
            "fixture body is eligible"
        );
        let cfg = Cfg::new(f);
        let (s, base, callee) = f
            .code
            .iter()
            .enumerate()
            .find_map(|(pc, i)| match i {
                Instr::CallIndirect { base, callee, .. } => Some((pc, *base, *callee)),
                _ => None,
            })
            .expect("a site");
        resolve_indirect(
            f,
            &cfg,
            s,
            callee,
            base,
            &chunks,
            &[false, false],
            &[false, true],
        )
    }

    /// The open-upvalue shape: `r0` declared, its upvalue in `r1`, closure in `r2`, call window at `r5`, then the
    /// instructions in `tail` (before the final return).
    fn open_shape(before_call: Vec<Instr>) -> FunctionChunk {
        let mut code = vec![
            k0(),
            Instr::UpvalOpen {
                dst: Reg(1),
                src: Reg(0),
                ty: TypeRef::Open(0),
            },
            Instr::MakeClosure {
                dst: Reg(2),
                func: FuncIdx(1),
                targs: vec![],
                caps: vec![Reg(1)],
            },
        ];
        code.extend(before_call);
        code.push(Instr::Move {
            dst: Reg(5),
            src: Reg(0),
        });
        code.push(Instr::CallIndirect {
            base: Reg(5),
            argc: 1,
            callee: Reg(2),
        });
        code.push(Instr::Return { src: None });
        main_of(code)
    }

    #[test]
    fn an_open_upvalue_capture_resolves_to_its_register_and_a_close_disqualifies() {
        assert_eq!(
            resolve(&open_shape(vec![]), CaptureKind::Cell),
            Ok((1, vec![CapSrc::Open(Reg(0))]))
        );
        // The same function with the upvalue closed (anywhere): the cell would no longer be the register.
        let closed = open_shape(vec![Instr::UpvalClose { reg: Reg(0) }]);
        assert_eq!(
            resolve(&closed, CaptureKind::Cell),
            Err(KRefusal::CellClosed),
            "a closed upvalue is not resolved"
        );
    }

    #[test]
    fn the_callee_register_needs_a_unique_dominating_definition() {
        // A loop after the call that rewrites the callee register: the site runs again with another value.
        let mut f = open_shape(vec![]);
        let n = f.code.len() as u32;
        f.code.pop();
        f.code.push(Instr::Move {
            dst: Reg(2),
            src: Reg(0),
        });
        f.code.push(Instr::Jump {
            target: CodeOffset(n - 2),
        });
        assert_eq!(
            resolve(&f, CaptureKind::Cell),
            Err(KRefusal::NoUniqueDefinition),
            "a writer on a path back to the site"
        );
        // A writer inside the entry block between the creation and the site.
        let w = open_shape(vec![Instr::LoadConst {
            dst: Reg(2),
            k: ConstIdx(0),
        }]);
        assert_eq!(
            resolve(&w, CaptureKind::Cell),
            Err(KRefusal::NotACreation),
            "the reaching definition is not the creation"
        );
    }

    #[test]
    fn a_callee_inside_the_window_or_opened_as_upvalue_is_not_resolved() {
        let mut f = open_shape(vec![]);
        let s = f.code.len() - 2;
        f.code[s] = Instr::CallIndirect {
            base: Reg(2),
            argc: 1,
            callee: Reg(2),
        };
        assert_eq!(
            resolve(&f, CaptureKind::Cell),
            Err(KRefusal::CalleeInWindow),
            "callee at the window base"
        );
        let g = open_shape(vec![Instr::UpvalOpen {
            dst: Reg(3),
            src: Reg(2),
            ty: TypeRef::Open(0),
        }]);
        assert_eq!(
            resolve(&g, CaptureKind::Cell),
            Err(KRefusal::CalleeOpenCapable),
            "callee register opened as an upvalue"
        );
    }

    #[test]
    fn an_open_register_covered_by_a_call_window_is_not_resolved() {
        // A call whose window starts at the open register (after the site, still in the entry block): its frame would
        // occupy and release the register, so the upvalue is not proven to stay the register.
        let mut f = open_shape(vec![]);
        let ret = f.code.pop().expect("return");
        f.code.push(Instr::Call {
            func: FuncIdx(0),
            base: Reg(0),
            argc: 0,
            dst: Reg(0),
            targs: vec![],
        });
        f.code.push(ret);
        assert_eq!(
            resolve(&f, CaptureKind::Cell),
            Err(KRefusal::CellCovered),
            "a call window covers the open register"
        );
        // The same call with its window above the open register (and above the callee register) is harmless.
        let mut g = open_shape(vec![]);
        let ret = g.code.pop().expect("return");
        g.code.push(Instr::Call {
            func: FuncIdx(0),
            base: Reg(6),
            argc: 0,
            dst: Reg(6),
            targs: vec![],
        });
        g.code.push(ret);
        assert_eq!(
            resolve(&g, CaptureKind::Cell),
            Ok((1, vec![CapSrc::Open(Reg(0))]))
        );
    }

    #[test]
    fn a_scalar_typed_open_register_is_not_a_reference_and_other_element_types_are() {
        use super::ref_regs;
        // r0 holds an Int, is opened with element type `type_exprs[k]`, and is copied to r3 (a later call window, say).
        let f_with = |elem: TypeExpr, generic: bool| {
            let mut f = main_of(vec![
                k0(),
                Instr::UpvalOpen {
                    dst: Reg(1),
                    src: Reg(0),
                    ty: TypeRef::Open(0),
                },
                Instr::Move {
                    dst: Reg(3),
                    src: Reg(0),
                },
                Instr::Return { src: None },
            ]);
            f.type_exprs = vec![elem];
            if generic {
                f.generic_params = vec![pura_bytecode::CapabilityBits(0)];
            }
            f
        };
        let mut consts = ConstPool::new();
        assert_eq!(
            consts.intern(pura_bytecode::Const::Int(0)).0,
            0,
            "k0() loads an Int"
        );
        let refs = |f: &FunctionChunk| ref_regs(f, std::slice::from_ref(f), &consts, &[]);
        let scalar = f_with(INT, false);
        assert!(
            !refs(&scalar)[0] && !refs(&scalar)[3],
            "an Int-typed open register is not a reference"
        );
        let string = f_with(TypeExpr::Prim(PrimTy::Str), false);
        assert!(
            refs(&string)[0] && refs(&string)[3],
            "a Str-typed open register is a possible reference"
        );
        let generic = f_with(INT, true);
        assert!(
            refs(&generic)[0],
            "in a generic function the open register stays marked"
        );
        // A closed-type (`Instance`) element type is not resolved here: marked.
        let mut inst = f_with(INT, false);
        inst.code[1] = Instr::UpvalOpen {
            dst: Reg(1),
            src: Reg(0),
            ty: TypeRef::Instance(0),
        };
        assert!(refs(&inst)[0], "an Instance element type stays marked");
    }

    #[test]
    fn a_value_capture_resolves_only_while_its_register_is_unwritten() {
        let shape = |after: Vec<Instr>| {
            let mut code = vec![
                k0(),
                Instr::MakeClosure {
                    dst: Reg(2),
                    func: FuncIdx(1),
                    targs: vec![],
                    caps: vec![Reg(0)],
                },
                Instr::Move {
                    dst: Reg(5),
                    src: Reg(0),
                },
                Instr::CallIndirect {
                    base: Reg(5),
                    argc: 1,
                    callee: Reg(2),
                },
            ];
            code.extend(after);
            code.push(Instr::Return { src: None });
            main_of(code)
        };
        assert_eq!(
            resolve(&shape(vec![]), CaptureKind::Value),
            Ok((1, vec![CapSrc::Value(Reg(0))]))
        );
        // Written after the site with no path back to it: the copy at the site is still the register's value.
        let after = shape(vec![Instr::LoadConst {
            dst: Reg(0),
            k: ConstIdx(0),
        }]);
        assert_eq!(
            resolve(&after, CaptureKind::Value),
            Ok((1, vec![CapSrc::Value(Reg(0))]))
        );
        // Written after the site on a loop back to the site (not through the creation): rewritten before the next
        // execution of the site.
        let mut w = shape(vec![Instr::LoadConst {
            dst: Reg(0),
            k: ConstIdx(0),
        }]);
        w.code.pop();
        w.code.push(Instr::Jump {
            target: CodeOffset(2),
        });
        w.code.push(Instr::Return { src: None });
        assert_eq!(
            resolve(&w, CaptureKind::Value),
            Err(KRefusal::ValueRewritten),
            "the captured register is rewritten"
        );
    }

    /// The creation-plus-loop shape: `r0` declared and opened (`r1`), a branch whose arms both reach the creations
    /// (`arms`), then a loop `Move r5 <- r0; CallIndirect r2; Jump back`.
    fn branchy(arms: Vec<Instr>) -> FunctionChunk {
        let mut code = vec![
            k0(),
            Instr::UpvalOpen {
                dst: Reg(1),
                src: Reg(0),
                ty: TypeRef::Open(0),
            },
        ];
        code.extend(arms);
        let lp = code.len() as u32;
        code.push(Instr::Move {
            dst: Reg(5),
            src: Reg(0),
        });
        code.push(Instr::CallIndirect {
            base: Reg(5),
            argc: 1,
            callee: Reg(2),
        });
        code.push(Instr::Jump {
            target: CodeOffset(lp),
        });
        code.push(Instr::Return { src: None });
        main_of(code)
    }

    fn clo() -> Instr {
        Instr::MakeClosure {
            dst: Reg(2),
            func: FuncIdx(1),
            targs: vec![],
            caps: vec![Reg(1)],
        }
    }

    #[test]
    fn a_creation_that_dominates_the_site_resolves_outside_the_entry_block() {
        // pc 2 branches (both edges to pc 3), so the creation at pc 3 is after a join, not in the entry block; it
        // dominates the loop's site and nothing rewrites the callee register on the loop.
        let f = branchy(vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(3),
            },
            clo(),
        ]);
        assert_eq!(
            resolve(&f, CaptureKind::Cell),
            Ok((1, vec![CapSrc::Open(Reg(0))]))
        );
    }

    #[test]
    fn two_creations_on_different_branches_are_not_a_unique_definition() {
        // pc 2: if false goto 5; pc 3: creation; pc 4: goto 6; pc 5: creation; pc 6: loop.
        let f = branchy(vec![
            Instr::JumpIfFalse {
                cond: Reg(0),
                target: CodeOffset(5),
            },
            clo(),
            Instr::Jump {
                target: CodeOffset(6),
            },
            clo(),
        ]);
        assert_eq!(
            resolve(&f, CaptureKind::Cell),
            Err(KRefusal::NoUniqueDefinition),
            "two creations reach the site"
        );
    }

    #[test]
    fn a_unit_body_is_eligible_and_its_expansion_writes_the_unit_constant() {
        // `fn(x: Int) { <cell 0> = x + <cell 0> }`: GetUpval, IntArith, SetUpval, Return without a value.
        let mut g = body(CaptureKind::Cell);
        g.ret_ty = TypeExpr::Prim(PrimTy::Unit);
        g.code = vec![
            Instr::GetUpval {
                dst: Reg(1),
                idx: 0,
            },
            Instr::IntArith {
                op: NumBinOp::Add,
                dst: Reg(1),
                a: Reg(0),
                b: Reg(1),
            },
            Instr::SetUpval {
                idx: 0,
                src: Reg(1),
            },
            Instr::Return { src: None },
        ];
        assert!(
            eligible_closure(&g, &ConstPool::default()),
            "a Unit body is eligible (the constant is interned at commit when missing)"
        );
        assert!(
            expand(&g, &[], 10, 5, Reg(5), &[CapSrc::Open(Reg(0))], None).is_none(),
            "without a Unit constant index the expansion refuses"
        );
        let mut consts = ConstPool::new();
        let u = consts.intern(pura_bytecode::Const::Unit);
        let (code, _, _) =
            expand(&g, &[], 10, 5, Reg(5), &[CapSrc::Open(Reg(0))], Some(u)).expect("expands");
        assert_eq!(
            code,
            vec![
                Instr::Move {
                    dst: Reg(6),
                    src: Reg(0)
                },
                Instr::IntArith {
                    op: NumBinOp::Add,
                    dst: Reg(6),
                    a: Reg(5),
                    b: Reg(6),
                },
                Instr::Move {
                    dst: Reg(0),
                    src: Reg(6)
                },
                Instr::LoadConst { dst: Reg(5), k: u },
            ],
            "the result register receives Unit"
        );
    }

    /// A `CollKey` (format 10) writes its destination register and only it, so
    /// rule K's flow queries count it as a writer: of the callee register between the creation and the site, and of a
    /// value capture's register on a loop back to the site.
    #[test]
    fn a_collkey_writes_its_destination_for_the_flow_queries() {
        use pura_bytecode::KeyOp;
        let ck = |dst: u32| Instr::CollKey {
            op: KeyOp::SetContains,
            dst: Reg(dst),
            coll: Reg(6),
            key: Reg(7),
        };
        assert!(
            super::may_write(&ck(0), 0),
            "a CollKey writes its destination"
        );
        assert!(
            !super::may_write(&ck(0), 6) && !super::may_write(&ck(0), 7),
            "a CollKey leaves its operands unchanged"
        );
        // The callee register rewritten by a key operation between the creation and the site.
        assert_eq!(
            resolve(&open_shape(vec![ck(2)]), CaptureKind::Cell),
            Err(KRefusal::NotACreation),
            "a CollKey into the callee register replaces the creation"
        );
        // A value capture's register rewritten by a key operation after the site, on a loop back to it.
        let mut code = vec![
            k0(),
            Instr::MakeClosure {
                dst: Reg(2),
                func: FuncIdx(1),
                targs: vec![],
                caps: vec![Reg(0)],
            },
            Instr::Move {
                dst: Reg(5),
                src: Reg(0),
            },
            Instr::CallIndirect {
                base: Reg(5),
                argc: 1,
                callee: Reg(2),
            },
            ck(0),
            Instr::Jump {
                target: CodeOffset(2),
            },
        ];
        code.push(Instr::Return { src: None });
        assert_eq!(
            resolve(&main_of(code), CaptureKind::Value),
            Err(KRefusal::ValueRewritten),
            "a CollKey into the captured register rewrites it"
        );
    }
}

/// Rule K builds a control-flow graph only for a function with an indirect call site (the flow queries
/// are only asked there); the count is exact, so building one for every function, or for the wrong ones, is visible.
#[cfg(test)]
mod k2f_tests {
    use super::CFG_BUILDS;
    use pura_bytecode::{BytecodeModule, Instr};

    fn lower(src: &str, k: bool) -> BytecodeModule {
        super::set_closure_inlining_for_tests(k);
        let (_, parsed) = pura_parser::parse_source("t.pr", src);
        assert!(!parsed.diagnostics.has_errors(), "parse: {src}");
        let a = pura_sema::analyze(&parsed.program);
        assert!(!a.diagnostics.has_errors(), "analysis: {src}");
        let model = a.model.expect("valid model");
        let consts = crate::evaluate_consts(&parsed.program, &model);
        let r = crate::lower_module(&parsed.program, &model, &consts, "t.pr");
        super::set_closure_inlining_for_tests(true);
        assert!(!r.diagnostics.has_errors(), "lower: {src}");
        r.module
    }

    #[test]
    fn the_flow_graph_is_built_only_for_functions_with_an_indirect_site() {
        // `main` and `k` hold an indirect site; `g` and the two closure bodies hold none.
        let src = "fn g(x: Int) -> Int { return x * 2 }\n\
                   fn k(x: Int) -> Int {\n    let f = fn(y: Int) -> Int { return y + x }\n    return f(3)\n}\n\
                   fn main() {\n    let h = fn(a: Int) -> Int { return a + 1 }\n    var i = 0\n    var s = 0\n    \
                   while i < 4 { s = s + h(i) + g(i) + k(i)\n i = i + 1 }\n    print(s)\n}\n";
        CFG_BUILDS.with(|c| c.set(0));
        let off = lower(src, false);
        assert_eq!(
            CFG_BUILDS.with(std::cell::Cell::get),
            0,
            "rule K off: no flow analysis"
        );
        let with_site = off
            .functions
            .iter()
            .filter(|f| {
                f.code
                    .iter()
                    .any(|i| matches!(i, Instr::CallIndirect { .. }))
            })
            .count() as u64;
        assert_eq!(with_site, 2, "main and k hold the indirect sites");
        assert!(
            off.functions.len() as u64 > with_site,
            "functions without an indirect site exist (g, the closure bodies)"
        );
        CFG_BUILDS.with(|c| c.set(0));
        let _ = lower(src, true);
        assert_eq!(
            CFG_BUILDS.with(std::cell::Cell::get),
            with_site,
            "one flow graph per function with an indirect site"
        );
    }
}
