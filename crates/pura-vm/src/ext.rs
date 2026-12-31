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
/// Open-upvalue reads and writes of the active closure, `GetUpval` / `SetUpval` (format v9; owners:
/// `exec::get_upval` / `exec::set_upval`, shared with the general dispatch).
pub(crate) const FAM_UPVAL: u8 = 2;
/// A load-time-proven direct call of the enclosing function (lowered by `compact::lower_fast`, not by
/// [`lower`]): run by `exec::extension_entry` itself (it needs the frame stack), never through [`step`] or the table
/// (its row stays unassigned: reaching it there is an integrity fault). Not counted in [`FAMILIES`].
pub(crate) const FAM_SELF: u8 = 3;
/// The integer bit operation `IntBits` (format 13; owner: `exec::int_bits`, shared with the general dispatch).
pub(crate) const FAM_INT: u8 = 4;

/// Lowering switches per family (both on). With a switch off, that family's instructions stay `General` and run in the
/// general dispatch, whose behavior the extension operations must reproduce exactly (see the module contract).
const LOWER_COLL: bool = true;
const LOWER_MEMBER: bool = true;
const LOWER_UPVAL: bool = true;
const LOWER_INT: bool = true;

/// What load-time lowering may consult: the verification witness, **one** type resolver over its frozen universe and
/// the host whose registry is the one the module was verified against. It can only be built by [`LowerCtx::new`],
/// which performs that registry check, so lowering never sees a host the verifier did not see; and the resolver is
/// built once per run by the caller, never per instruction (a resolver costs a pass over the whole type universe).
pub(crate) struct LowerCtx<'a> {
    verified: &'a pura_bytecode::Verified<'a>,
    resolver: &'a pura_bytecode::TypeResolver,
    host: &'a crate::native::NativeHost,
    /// The `Option`-match fusion sites this run may still analyze (each was paid for in the preparation budget before
    /// lowering: `compact::OPT_MATCH_SITE_UNITS` per site). When it reaches 0, the remaining sites stay unfused.
    fusion_quota: std::cell::Cell<u64>,
}

impl<'a> LowerCtx<'a> {
    /// The host whose registry the module was verified against.
    pub(crate) fn host(&self) -> &'a crate::native::NativeHost {
        self.host
    }
    /// The run's type resolver.
    pub(crate) fn resolver(&self) -> &'a pura_bytecode::TypeResolver {
        self.resolver
    }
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
            fusion_quota: std::cell::Cell::new(0),
        })
    }

    /// Sets the number of fusion sites this run paid for (see `exec::prepare_fusion`).
    pub(crate) fn set_fusion_quota(&self, sites: u64) {
        self.fusion_quota.set(sites);
    }

    /// Takes one paid fusion site; `false` when none is left (the site is not analyzed).
    pub(crate) fn take_fusion_site(&self) -> bool {
        let q = self.fusion_quota.get();
        if q == 0 {
            return false;
        }
        self.fusion_quota.set(q - 1);
        true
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
        // Format 12: the typed map index write (`a` = map, `b` = key, `c` = src).
        Instr::MapSetInt { map, key, src, .. } if LOWER_COLL => {
            e(FAM_COLL, SLOT_MAP_SET_INT, 0, map, key, src)
        }
        // A set's `contains` / `insert` has its own slot ([`SLOT_SET_KEY`]), so the other `CollKey`
        // operations reach [`op_coll_key`] through the table exactly as before (no member test on their path).
        Instr::CollKey { op, dst, coll, key } if LOWER_COLL => {
            let slot = match op {
                pura_bytecode::KeyOp::SetContains | pura_bytecode::KeyOp::SetInsert => SLOT_SET_KEY,
                _ => SLOT_COLL_KEY,
            };
            e(FAM_COLL, slot, key_member_code(op), dst, coll, key)
        }
        // Format 11: a compiled map match whose registers fit the packed operands (map, key and destination below
        // 2^16).
        Instr::MapMatch {
            op,
            map,
            key,
            dst,
            val,
            none,
        } if LOWER_COLL => {
            let flags = crate::compact::map_match_flags(op, dst, val)?;
            let k = u16::try_from(key.0).ok()?;
            let d = u16::try_from(dst.map_or(0, |d| d.0)).ok()?;
            u16::try_from(map.0).ok()?;
            e(
                FAM_COLL,
                SLOT_MAP_MATCH,
                flags,
                map,
                Reg(u32::from(k) | (u32::from(d) << 16)),
                Reg(none.0),
            )
        }
        // Format 13: the integer bit operation (`x` = the sub-operation's wire byte, `a` = dst, `b` = a, `c` = b).
        Instr::IntBits { op, dst, a, b } if LOWER_INT => {
            e(FAM_INT, SLOT_INT_BITS, op.to_byte(), dst, a, b)
        }
        Instr::GetUpval { dst, idx } if LOWER_UPVAL => e(
            FAM_UPVAL,
            SLOT_GET_UPVAL,
            0,
            dst,
            Reg(u32::from(idx)),
            Reg(0),
        ),
        Instr::SetUpval { idx, src } if LOWER_UPVAL => e(
            FAM_UPVAL,
            SLOT_SET_UPVAL,
            0,
            Reg(u32::from(idx)),
            src,
            Reg(0),
        ),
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
    t[SLOT_MAP_SET_INT as usize] = op_map_set_int;
    t[SLOT_MEMBER as usize] = op_member::<0>;
    t[SLOT_MEMBER as usize + 1] = op_member::<1>;
    t[SLOT_MEMBER as usize + 2] = op_member::<2>;
    t[SLOT_MEMBER as usize + 3] = op_member::<3>;
    t[SLOT_MEMBER as usize + 4] = op_member::<4>;
    t[SLOT_MEMBER as usize + 5] = op_member::<5>;
    t[SLOT_MEMBER as usize + 6] = op_member::<6>;
    t[SLOT_MEMBER as usize + 7] = op_member::<7>;
    t[SLOT_COLL_KEY as usize] = op_coll_key;
    t[SLOT_SET_KEY as usize] = op_set_key;
    t[SLOT_GET_UPVAL as usize] = op_get_upval;
    t[SLOT_SET_UPVAL as usize] = op_set_upval;
    t[SLOT_INT_BITS as usize] = op_int_bits;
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
/// The upvalue operations' slots: the top of the slot space, far from the member range.
pub(crate) const SLOT_GET_UPVAL: u8 = u8::MAX - 1;
/// The `CollKey` slot (format 10): below the upvalue slots, above every member slot.
const SLOT_COLL_KEY: u8 = u8::MAX - 2;
const SLOT_SET_UPVAL: u8 = u8::MAX;
/// The self-call slot (family [`FAM_SELF`]): below the `CollKey` slot, above every member slot; no table row.
pub(crate) const SLOT_SELF_CALL: u8 = u8::MAX - 3;
/// The compiled map match's slot (format 11): below the self-call slot, above every member slot. Its table entry
/// is [`unassigned`]: [`step`] runs it before the table (it sets the next pc).
const SLOT_MAP_MATCH: u8 = u8::MAX - 4;
/// The typed map index write's slot (format 12): below the map match slot, above every member slot.
const SLOT_MAP_SET_INT: u8 = u8::MAX - 5;
/// The slot of `CollKey` `SetContains` / `SetInsert` (load-time selection; same format 12, the
/// bytecode is unchanged): below the typed map index write's slot, above every member slot.
const SLOT_SET_KEY: u8 = u8::MAX - 6;
/// The integer bit operation's slot (format 13): below the set key slot, above every member slot.
const SLOT_INT_BITS: u8 = u8::MAX - 7;

/// Every slot reserved for one operation outside the member range (`SLOT_MEMBER..SLOT_MEMBER + CollMember::COUNT`), with
/// its owner. Any dispatch on a slot (the table, [`step`], `exec::extension_entry`, the switch window) relies on these
/// being pairwise distinct; the assertion below makes a collision a build error.
pub(crate) const RESERVED_SLOTS: [(u8, &str); 11] = [
    (SLOT_INDEX_GET, "IndexGet"),
    (SLOT_INDEX_SET, "IndexSet"),
    (SLOT_LEN, "Len"),
    (SLOT_INT_BITS, "IntBits"),
    (SLOT_SET_KEY, "CollKey set"),
    (SLOT_MAP_SET_INT, "MapSetInt"),
    (SLOT_MAP_MATCH, "MapMatch"),
    (SLOT_SELF_CALL, "self call"),
    (SLOT_COLL_KEY, "CollKey"),
    (SLOT_GET_UPVAL, "GetUpval"),
    (SLOT_SET_UPVAL, "SetUpval"),
];

/// Build-time check of [`RESERVED_SLOTS`]: no reserved slot lies in the member range, and no two are equal.
const fn check_reserved_slots(slots: &[(u8, &str)]) {
    let first_member = SLOT_MEMBER as usize;
    let end_member = first_member + crate::native::CollMember::COUNT as usize;
    let mut i = 0;
    while i < slots.len() {
        let s = slots[i].0 as usize;
        assert!(
            s < first_member || s >= end_member,
            "a reserved extension slot lies in the member range"
        );
        let mut j = i + 1;
        while j < slots.len() {
            assert!(
                slots[i].0 != slots[j].0,
                "two reserved extension slots collide"
            );
            j += 1;
        }
        i += 1;
    }
}
const _: () = check_reserved_slots(&RESERVED_SLOTS);
const _: () = assert!(
    (SLOT_MEMBER as usize + crate::native::CollMember::COUNT as usize) < SLOT_INT_BITS as usize
        && SLOT_INT_BITS < SLOT_SET_KEY
        && SLOT_SET_KEY < SLOT_MAP_SET_INT
        && SLOT_MAP_SET_INT < SLOT_MAP_MATCH
        && SLOT_MAP_MATCH < SLOT_SELF_CALL
        && SLOT_SELF_CALL < SLOT_COLL_KEY
);

/// Test-only: whether `slot` is owned by an operation (the collection instructions and one slot per member).
#[cfg(test)]
pub(crate) fn slot_is_assigned(slot: u8) -> bool {
    slot < SLOT_MEMBER
        || slot - SLOT_MEMBER < crate::native::CollMember::COUNT
        || slot == SLOT_COLL_KEY
        || slot == SLOT_SET_KEY
        || slot == SLOT_INT_BITS
        || slot == SLOT_MAP_MATCH
        || slot == SLOT_MAP_SET_INT
        || slot == SLOT_GET_UPVAL
        || slot == SLOT_SET_UPVAL
}
#[cfg(test)]
pub(crate) const SLOT_LEN_FOR_TEST: u8 = SLOT_LEN;
/// Test-only: the `CollKey` slots (the set slot and the slot of every other `CollKey` operation).
#[cfg(test)]
pub(crate) const SLOT_SET_KEY_FOR_TEST: u8 = SLOT_SET_KEY;
#[cfg(test)]
pub(crate) const SLOT_COLL_KEY_FOR_TEST: u8 = SLOT_COLL_KEY;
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
    assert!(
        (SLOT_MEMBER as usize + crate::native::CollMember::COUNT as usize) < SLOT_COLL_KEY as usize
    );
    assert!(SLOT_COLL_KEY < SLOT_GET_UPVAL);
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

/// Format 12: `MapSetInt` (`a` = map, `b` = key, `c` = src).
#[inline(never)]
fn op_map_set_int(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { a, b, c, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    crate::coll_ops::map_set_int(cx, a, b, c)
}

/// `CollKey` (`x` = the member code, `a` = `dst`, `b` = `coll`, `c` = `key`).
#[inline(never)]
fn op_coll_key(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { x, a, b, c, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    crate::exec::coll_key(cx, x, a, b, c)
}

/// `CollKey` `SetContains` / `SetInsert` (slot [`SLOT_SET_KEY`]; `x` = the member code, `a` = `dst`,
/// `b` = `coll`, `c` = `key`): the typed set path `exec::set_coll_key`. Only those two members are lowered to this slot;
/// any other member code here is an integrity fault (before any effect).
#[inline(never)]
fn op_set_key(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    use crate::native::CollMember as M;
    let CInstr::Ext { x, a, b, c, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    if x != M::SetContains as u8 && x != M::SetInsert as u8 {
        return Err(VmError::HeapIntegrity);
    }
    if !crate::collections::table::set_key_int_on() {
        return crate::exec::coll_key(cx, x, a, b, c);
    }
    crate::exec::set_coll_key(cx, x, a, b, c)
}

/// The collection member implementing `CollKey`'s operation (its member code): the same implementation the
/// corresponding catalog member's `CallNativeT` runs.
pub(crate) const fn key_member_code(op: pura_bytecode::KeyOp) -> u8 {
    use crate::native::CollMember as M;
    match op {
        pura_bytecode::KeyOp::MapContainsKey => M::MapContainsKey as u8,
        pura_bytecode::KeyOp::SetContains => M::SetContains as u8,
        pura_bytecode::KeyOp::SetInsert => M::SetInsert as u8,
        pura_bytecode::KeyOp::SetRemove => M::SetRemove as u8,
        pura_bytecode::KeyOp::ListPush => M::ListPush as u8,
    }
}

#[inline(never)]
fn op_len(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { a, b, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    crate::coll_ops::len(cx, a, b)
}

/// `GetUpval dst, idx` (`a` = `dst`, `b` = the capture index): the general dispatch's own operation.
#[inline(never)]
fn op_get_upval(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { a, b, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    let idx = u16::try_from(b.0).map_err(|_| VmError::HeapIntegrity)?;
    crate::exec::get_upval(cx.f, a, idx, cx.func, cx.pc)
}

/// `SetUpval idx, src` (`a` = the capture index, `b` = `src`): the general dispatch's own operation.
#[inline(never)]
fn op_set_upval(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { a, b, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    let idx = u16::try_from(a.0).map_err(|_| VmError::HeapIntegrity)?;
    crate::exec::set_upval(cx.f, idx, b, cx.func, cx.pc)
}

/// `IntBits` (format 13; `x` = the sub-operation's wire byte, `a` = `dst`, `b` = `a`, `c` = `b`): the general dispatch's
/// own operation. A byte that names no operation is an integrity fault (before any effect): lowering only writes the
/// byte of a decoded, verified `IntBitsOp`.
#[inline(never)]
fn op_int_bits(cx: &mut OpCtx<'_, '_>, e: &CInstr) -> Result<(), VmError> {
    let CInstr::Ext { x, a, b, c, .. } = *e else {
        return Err(VmError::HeapIntegrity);
    };
    let op = pura_bytecode::IntBitsOp::from_byte(x).ok_or(VmError::HeapIntegrity)?;
    crate::exec::int_bits(cx.f, op, a, b, c, cx.func, cx.pc)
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
    step_in::<METERED, false>(f, steps, limits, 0, entry, func, pc)
}

/// V-B1: [`step`] for a caller that holds the metered instance's budget `step_max` (the window and the stretch):
/// the same decode, then the same one-step dispatch charge as [`charge_finite`](crate::exec::charge_finite) against
/// `step_max` — the budget of the finite policy that selected the metered instance (`execute`: `Finite(budget)` ⇒
/// `METERED` with `step_max == budget`), so it equals `charge_steps`' result and counter for every input — then the same
/// operation. Ordinary instance: no charge, as before.
#[inline(always)]
pub(crate) fn step_m<const METERED: bool>(
    f: &mut FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    step_max: u64,
    entry: &CInstr,
    func: u32,
    pc: u32,
) -> Result<(), VmError> {
    step_in::<METERED, true>(f, steps, limits, step_max, entry, func, pc)
}

/// The body of [`step`] / [`step_m`] (`HOIST`: the dispatch charge against `step_max`).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn step_in<const METERED: bool, const HOIST: bool>(
    f: &mut FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    step_max: u64,
    entry: &CInstr,
    func: u32,
    pc: u32,
) -> Result<(), VmError> {
    let CInstr::Ext { op, .. } = *entry else {
        return Err(VmError::HeapIntegrity);
    };
    if METERED {
        if HOIST {
            crate::exec::charge_finite(steps, step_max, 1)?;
        } else {
            crate::exec::charge_steps(steps, limits, 1)?;
        }
    }
    // Format 11: the compiled map match branches, so it sets the next pc itself.
    if op == SLOT_MAP_MATCH {
        return map_match_step(f, steps, limits, entry, func, pc);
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

/// Format 11: a compiled map match lowered to an extension entry (slot [`SLOT_MAP_MATCH`]; `x` = the
/// `exec::map_match` flags, `a` = the map register, `b` = the key register in the low 16 bits and the destination in the
/// high 16 bits, `c` = the `none` target), run by [`step`] after its step charge: `exec::map_match` returns the next pc
/// (the `Some` fall-through or the `none` target).
#[inline(never)]
fn map_match_step(
    f: &mut FrameMut<'_>,
    steps: &mut u64,
    limits: &Limits,
    entry: &CInstr,
    func: u32,
    pc: u32,
) -> Result<(), VmError> {
    let CInstr::Ext { x, a, b, c, .. } = *entry else {
        return Err(VmError::HeapIntegrity);
    };
    #[cfg(test)]
    MAP_MATCH_EXT.with(|c| c.set(c.get() + 1));
    let ops = crate::exec::MapMatchOps {
        map: a,
        key: Reg(b.0 & 0xFFFF),
        dst: Reg(b.0 >> 16),
        flags: x,
        none: c.0,
    };
    f.pc = crate::exec::map_match_inl(f, steps, limits, func, pc as usize, &ops)?;
    Ok(())
}

/// The `none` target of a compiled map match's extension entry, or `None` for any other entry.
pub(crate) fn map_match_target(e: &CInstr) -> Option<u32> {
    match *e {
        CInstr::Ext { op, c, .. } if op == SLOT_MAP_MATCH => Some(c.0),
        _ => None,
    }
}

/// The test counters of [`step`] for an operation run from the window without the table.
#[cfg(test)]
pub(crate) fn count_in_window(entry: &CInstr, completed: bool) {
    let CInstr::Ext { op, .. } = *entry else {
        return;
    };
    if completed {
        count(&COMPLETED, family_of(entry));
        return;
    }
    count(&EXECUTED, family_of(entry));
    SLOT_EXECUTED.with(|c| {
        let mut v = c.get();
        v[usize::from(op)] += 1;
        c.set(v);
    });
}

#[cfg(test)]
fn family_of(e: &CInstr) -> u8 {
    match *e {
        CInstr::Ext { label, .. } => label.family(),
        _ => u8::MAX,
    }
}

/// The number of extension family ids. Family ids are `0..FAMILIES`, each used once; id [`FAM_SELF`] is the self call's
/// label, whose entries never reach [`step`], so its counters stay zero. A family is a label of the lowering (tests count
/// by it); execution selects by operation slot only.
pub(crate) const FAMILIES: usize = 5;
const _: () = assert!(
    (FAM_COLL as usize) < FAMILIES
        && (FAM_MEMBER as usize) < FAMILIES
        && (FAM_UPVAL as usize) < FAMILIES
        && (FAM_INT as usize) < FAMILIES
        && FAM_COLL != FAM_MEMBER
        && FAM_UPVAL != FAM_COLL
        && FAM_UPVAL != FAM_MEMBER
        && FAM_INT != FAM_COLL
        && FAM_INT != FAM_MEMBER
        && FAM_INT != FAM_UPVAL
        && FAM_INT != FAM_SELF
);
// Every family id has a label: an id past the label's range would make its operations fall back to the general
// dispatch, so the range is a build-time bound of the family count.
const _: () =
    assert!(FAMILIES <= 128 && crate::compact::ExtLabel::new((FAMILIES - 1) as u8).is_some());

#[cfg(test)]
thread_local! {
    /// Test-only: with it set, [`lower`] lowers nothing (every operation runs in the general tier).
    pub(crate) static GENERAL_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Format 11: compiled map matches run through the extension entry ([`map_match_step`]) on this thread.
    pub(crate) static MAP_MATCH_EXT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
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
