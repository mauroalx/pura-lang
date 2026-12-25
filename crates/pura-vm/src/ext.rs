//! The extension tier: an internal execution mechanism of the VM (not a public interface). The simple loop has one
//! fixed arm for it (`CInstr::Ext`), which leaves the loop; the driver then runs the operation through [`step`], which
//! selects it from a table indexed by the entry's operation slot. Each operation is its own out-of-line function and
//! calls the operation's single semantic owner; a **family** is a label of the lowering that groups operations. The
//! simple loop's machine code depends only on the existence of the one arm, not on how many families or operations
//! exist behind it.
//!
//! Contract of an extension operation: it is exactly the operation the general dispatch would run for the same
//! instruction — same step charges (the arm's one step, then the owner's), same error class and pc, same ownership,
//! same integrity check point (the heap fault latch is checked before any effect, as on leaving the loop).
//! Lowering ([`lower`]) is load-time, from verified code only; anything it does not recognize stays `General`.

use pura_bytecode::{BytecodeModule, Instr, Reg, TypeExpr, TypeRef};

use crate::compact::CInstr;
use crate::error::VmError;
use crate::frame::FrameMut;
use crate::limits::Limits;

/// Collection instructions whose pc always advances by one: `IndexGet`, `IndexSet`, `Len` (owner: `coll_ops`).
pub(crate) const FAM_COLL: u8 = 0;
/// Typed native calls of collection members with inline results (owner: `native::coll_member`).
pub(crate) const FAM_MEMBER: u8 = 1;

/// Lowering switches per family (both on). With a switch off, that family's instructions stay `General` and run in the
/// general dispatch, whose behavior the extension operations must reproduce exactly (see the module contract).
const LOWER_COLL: bool = true;
const LOWER_MEMBER: bool = true;

/// What load-time lowering may consult: the verification witness, **one** type resolver over its frozen universe and
/// the host whose registry is the one the module was verified against. It can only be built by [`LowerCtx::new`],
/// which performs that registry check, so lowering never sees a host the verifier did not see; and the resolver is
/// built once per run by the caller, never per instruction (a resolver costs a pass over the whole type universe).
pub(crate) struct LowerCtx<'a> {
    verified: &'a pura_bytecode::Verified<'a>,
    resolver: &'a pura_bytecode::TypeResolver,
    host: &'a crate::native::NativeHost,
}

impl<'a> LowerCtx<'a> {
    /// # Errors
    /// [`VmError::NativeRegistryMismatch`] when the host's contracts are not the verified ones.
    pub(crate) fn new(
        verified: &'a pura_bytecode::Verified<'a>,
        resolver: &'a pura_bytecode::TypeResolver,
        host: &'a crate::native::NativeHost,
    ) -> Result<Self, VmError> {
        if !host.has_registry(verified.natives()) {
            return Err(VmError::NativeRegistryMismatch);
        }
        Ok(LowerCtx {
            verified,
            resolver,
            host,
        })
    }

    pub(crate) fn verified(&self) -> &'a pura_bytecode::Verified<'a> {
        self.verified
    }
}

/// Load-time lowering of one verified instruction to an extension entry, or `None` (stays general).
pub(crate) fn lower(
    module: &BytecodeModule,
    ctx: &LowerCtx<'_>,
    func: u32,
    i: &Instr,
) -> Option<CInstr> {
    // Test seam: with the general tier forced, nothing is lowered, so the same program runs every operation through
    // the general dispatch. The owners are the same functions in both tiers; the differential tests compare the two.
    #[cfg(test)]
    if GENERAL_ONLY.with(std::cell::Cell::get) {
        return None;
    }
    let e = |family, op, x, a, b, c| {
        #[cfg(test)]
        let op = FORGED_SLOT.with(std::cell::Cell::get).unwrap_or(op);
        Some(CInstr::Ext {
            label: crate::compact::ExtLabel::new(family)?,
            op,
            x,
            a,
            b,
            c,
        })
    };
    match *i {
        Instr::IndexGet { dst, coll, key } if LOWER_COLL => {
            e(FAM_COLL, SLOT_INDEX_GET, 0, dst, coll, key)
        }
        Instr::IndexSet { coll, key, src } if LOWER_COLL => {
            e(FAM_COLL, SLOT_INDEX_SET, 0, coll, key, src)
        }
        Instr::Len { dst, coll } if LOWER_COLL => e(FAM_COLL, SLOT_LEN, 0, dst, coll, Reg(0)),
        Instr::CallNativeT {
            native,
            base,
            argc,
            dst,
            ret,
        } if LOWER_MEMBER => {
            let m = ctx.host.member_of(native.0)?;
            if argc != m.arity() {
                return None;
            }
            let resolver = ctx.resolver;
            let (declared, resolve) = match ret {
                TypeRef::Instance(i) => (resolver.arg_ty(&pura_bytecode::ClosedArg::Ref(i))?, 0u8),
                TypeRef::Open(x) => match module
                    .functions
                    .get(func as usize)?
                    .type_exprs
                    .get(x as usize)?
                {
                    TypeExpr::Prim(p) => {
                        (resolver.arg_ty(&pura_bytecode::ClosedArg::Prim(*p))?, 1u8)
                    }
                    _ => return None,
                },
            };
            if declared != m.result() {
                return None;
            }
            // `x` packs the argument count (low nibble) and the resolve flag (bit 4): a count that does not fit the
            // nibble is not lowered, whatever the catalog says about arities.
            let argc4 = u8::try_from(argc).ok().filter(|n| *n <= 0x0F)?;
            e(
                FAM_MEMBER,
                member_slot(m as u8)?,
                argc4 | (resolve << 4),
                base,
                dst,
                Reg(0),
            )
        }
        _ => None,
    }
}

/// What an extension operation receives: the frame, the step counter, the limits and the instruction's location. One
/// reference, so an operation's own needs (how many values it keeps live, how large its frame is) stay inside its own
/// function.
pub(crate) struct OpCtx<'f, 'a> {
    pub(crate) f: &'f mut FrameMut<'a>,
    pub(crate) steps: &'f mut u64,
    pub(crate) limits: &'f Limits,
    pub(crate) func: u32,
    pub(crate) pc: u32,
}

impl<'f, 'a> OpCtx<'f, 'a> {
    #[inline]
    pub(crate) fn new(
        f: &'f mut FrameMut<'a>,
        steps: &'f mut u64,
        limits: &'f Limits,
        func: u32,
        pc: u32,
    ) -> Self {
        OpCtx {
            f,
            steps,
            limits,
            func,
            pc,
        }
    }
}

/// One extension operation: its own function, with the one flat signature. It decodes from the entry only the
/// operands it uses.
type ExtOp = fn(&mut OpCtx<'_, '_>, &CInstr) -> Result<(), VmError>;

/// The operation table, indexed by the entry's `op` slot. It has one row for every value of the slot's type, so the
/// selection is one load and one indirect call: no range test, no per-operation code in the selector, and therefore
/// nothing in the selector whose shape could depend on how many operations exist or on what any of them needs.
/// Adding an operation adds one function and one row; it changes no instruction of the entry and of no existing
/// operation. (The rows are function addresses: 256 load-time relocations, a fixed start-up cost.)
static OPS: [ExtOp; 256] = {
    let mut t: [ExtOp; 256] = [unassigned; 256];
    t[SLOT_INDEX_GET as usize] = op_index_get;
    t[SLOT_INDEX_SET as usize] = op_index_set;
    t[SLOT_LEN as usize] = op_len;
    t[SLOT_MEMBER as usize] = op_member::<0>;
    t[SLOT_MEMBER as usize + 1] = op_member::<1>;
    t[SLOT_MEMBER as usize + 2] = op_member::<2>;
    t[SLOT_MEMBER as usize + 3] = op_member::<3>;
    t[SLOT_MEMBER as usize + 4] = op_member::<4>;
    t[SLOT_MEMBER as usize + 5] = op_member::<5>;
    t[SLOT_MEMBER as usize + 6] = op_member::<6>;
    t[SLOT_MEMBER as usize + 7] = op_member::<7>;
    t
};
// The slot is a `u8` and the table has a row for each of its values.
const _: () = assert!(OPS.len() == u8::MAX as usize + 1);
// One row per member: the table above lists exactly the members that exist.
const _: () = assert!(crate::native::CollMember::COUNT == 8);

/// Table slots (the `op` of a lowered entry).
const SLOT_INDEX_GET: u8 = 0;
const SLOT_INDEX_SET: u8 = 1;
const SLOT_LEN: u8 = 2;
/// The first member slot; member `m` is at `SLOT_MEMBER + m`.
const SLOT_MEMBER: u8 = 3;

/// Test-only: whether `slot` is owned by an operation (the collection instructions and one slot per member).
#[cfg(test)]
pub(crate) fn slot_is_assigned(slot: u8) -> bool {
    slot < SLOT_MEMBER || slot - SLOT_MEMBER < crate::native::CollMember::COUNT
}
#[cfg(test)]
pub(crate) const SLOT_LEN_FOR_TEST: u8 = SLOT_LEN;
/// Test-only view of [`member_slot`] and of the first member slot (capacity tests).
#[cfg(test)]
pub(crate) const fn member_slot_for_test(code: u8) -> Option<u8> {
    member_slot(code)
}
#[cfg(test)]
pub(crate) const SLOT_MEMBER_FOR_TEST: u8 = SLOT_MEMBER;

/// The slot of member code `code`: `SLOT_MEMBER + code`, or `None` when it does not fit the slot space (the operation
/// is then not lowered and runs in the general tier). Slots never wrap onto another operation's.
const fn member_slot(code: u8) -> Option<u8> {
    SLOT_MEMBER.checked_add(code)
}
// Every member that exists today has a slot, and the slots do not collide with the collection instructions'.
const _: () = {
    assert!(member_slot(crate::native::CollMember::COUNT - 1).is_some());
    assert!(SLOT_LEN < SLOT_MEMBER);
    assert!(member_slot(u8::MAX - SLOT_MEMBER + 1).is_none());
};

/// A slot no lowering produces: reaching it is an integrity fault.
#[inline(never)]
fn unassigned(_: &mut OpCtx<'_, '_>, _: &CInstr) -> Result<(), VmError> {
    Err(VmError::HeapIntegrity)
}

#[inline(never)]
fn op_index_get(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { a, b, c, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    crate::coll_ops::index_get(cx, a, b, c)
}

#[inline(never)]
fn op_index_set(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { a, b, c, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    crate::coll_ops::index_set(cx, a, b, c)
}

#[inline(never)]
fn op_len(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { a, b, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    crate::coll_ops::len(cx, a, b)
}

/// Collection member `M` (the single owner is `exec::member_call`, shared with nothing else: the general tier reaches
/// the same member through its registered function, built from the same value).
#[inline(never)]
fn op_member<const M: u8>(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { x, a, b, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    crate::exec::member_call(cx, M, x & 0x0f, x >> 4, a, b)
}

/// The extension tier's entry from the simple-loop driver: the instruction's own step (metered), then the operation.
/// The frame's pc is on the instruction; it advances by one on success (an error leaves it on the instruction).
/// The integrity check point (heap fault latch) is the window's `leave!`, before this runs (as for every instruction
/// that leaves the simple loop). Inlined into its two callers (the lone operation and the stretch): the operation
/// itself is reached through the table, so nothing of an operation is inlined with it.
#[inline]
pub(crate) fn step<const METERED: bool>(
    f: &mut FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    entry: &CInstr,
    func: u32,
    pc: u32,
) -> Result<(), VmError> {
    let CInstr::Ext { op, .. } = *entry else {
        return Err(VmError::HeapIntegrity);
    };
    if METERED {
        crate::exec::charge_steps(steps, limits, 1)?;
    }
    #[cfg(test)]
    count(&EXECUTED, family_of(entry));
    #[cfg(test)]
    SLOT_EXECUTED.with(|c| {
        let mut v = c.get();
        v[usize::from(op)] += 1;
        c.set(v);
    });
    OPS[usize::from(op)](&mut OpCtx::new(f, steps, limits, func, pc), entry)?;
    #[cfg(test)]
    count(&COMPLETED, family_of(entry));
    f.pc = pc as usize + 1;
    Ok(())
}

#[cfg(test)]
fn family_of(e: &CInstr) -> u8 {
    match *e {
        CInstr::Ext { label, .. } => label.family(),
        _ => u8::MAX,
    }
}

/// The number of extension families. Family ids are `0..FAMILIES`, each used once. A family is a label of the lowering (tests count by it); execution selects by operation slot only.
pub(crate) const FAMILIES: usize = 2;
const _: () = assert!(
    (FAM_COLL as usize) < FAMILIES && (FAM_MEMBER as usize) < FAMILIES && FAM_COLL != FAM_MEMBER
);
// Every family id has a label: an id past the label's range would make its operations fall back to the general
// dispatch, so the range is a build-time bound of the family count.
const _: () =
    assert!(FAMILIES <= 128 && crate::compact::ExtLabel::new((FAMILIES - 1) as u8).is_some());

#[cfg(test)]
thread_local! {
    /// Test-only: with it set, [`lower`] lowers nothing (every operation runs in the general tier).
    pub(crate) static GENERAL_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test-only: with it set, every lowered entry carries this slot instead of its operation's (an entry no lowering
    /// produces), to exercise the rows of the operation table that no operation owns.
    pub(crate) static FORGED_SLOT: std::cell::Cell<Option<u8>> = const { std::cell::Cell::new(None) };
    /// Test-only: extension operations **entered** per family (counted once, in [`step`], for every family alike).
    pub(crate) static EXECUTED: std::cell::Cell<[u64; FAMILIES]> = const { std::cell::Cell::new([0; FAMILIES]) };
    /// Test-only: extension operations that **completed** (returned `Ok`) per family.
    pub(crate) static COMPLETED: std::cell::Cell<[u64; FAMILIES]> = const { std::cell::Cell::new([0; FAMILIES]) };
    /// Test-only: extension operations entered per table slot (per operation, not per family).
    pub(crate) static SLOT_EXECUTED: std::cell::Cell<[u64; 256]> = const { std::cell::Cell::new([0; 256]) };
}

/// One count for `family` in `counter`. An id outside `0..FAMILIES` is not counted (the dispatch refuses it): counts
/// are never folded onto another family's.
#[cfg(test)]
fn count(counter: &'static std::thread::LocalKey<std::cell::Cell<[u64; FAMILIES]>>, family: u8) {
    counter.with(|c| {
        let mut v = c.get();
        let Some(n) = v.get_mut(usize::from(family)) else {
            return;
        };
        *n += 1;
        c.set(v);
    });
}
