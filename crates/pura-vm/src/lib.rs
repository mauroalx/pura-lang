//! Register virtual machine for the Milestone-0 subset of Pura-Lang (M0.4).
//!
//! **Batch 1 — VM Foundation (steps 1–3).** This crate establishes the runtime **value /
//! reference-counting** model, the **register / frame / execution-state** infrastructure, and the
//! **execution boundary**. Full instruction **dispatch** (arithmetic, control flow, calls) is
//! **Batch 2**.
//!
//! **Independence.** `pura-vm` depends on `pura-bytecode` only; it does **not** depend on the
//! frontend/compiler. Associating a runtime error with a source span is the outer layer's job.
//!
//! **Type safety.** Values carry an intrinsic tag checked at each typed instruction; see
//! `docs/internals/vm-type-safety.md` for why this is sufficient without format signatures.

mod coll_ops;
mod collections;
mod compact;
pub mod error;
pub mod exec;
mod export;
mod ext;
pub mod frame;
pub mod kernel;
pub mod limits;
pub mod native;
pub mod resources;
mod rheap;
pub mod value;

#[cfg(test)]
mod admission_tests;
#[cfg(test)]
mod coll_key_tests;
#[cfg(test)]
mod collection_paths_tests;
#[cfg(test)]
mod combined_workload_tests;
#[cfg(test)]
mod const_moves_tests;
#[cfg(test)]
mod ext_tier_structure_tests;
#[cfg(test)]
mod function_tests;
#[cfg(test)]
mod functional_tests;
#[cfg(test)]
mod fusion_harness;
#[cfg(test)]
mod generic_tests;
#[cfg(test)]
mod inline_closure_site_tests;
#[cfg(test)]
mod inline_leaf_tests;
#[cfg(test)]
mod inline_typed_evidence_tests;
#[cfg(test)]
mod inline_write_tests;
#[cfg(test)]
mod intbits_tests;
#[cfg(test)]
mod integrated_call_tests;
#[cfg(test)]
mod kernel_tests;
#[cfg(test)]
mod kernel_value_tests;
#[cfg(test)]
mod list_push_key_tests;
#[cfg(test)]
mod loop_latch_tests;
#[cfg(test)]
mod map_direct_fast_path_tests;
#[cfg(test)]
mod map_direct_index_tests;
#[cfg(test)]
mod map_flat_write_tests;
#[cfg(test)]
mod map_match_tests;
#[cfg(test)]
mod map_set_int_tests;
#[cfg(test)]
mod metering_tests;
#[cfg(test)]
mod move_region_tests;
#[cfg(test)]
mod native_opaque_tests;
#[cfg(test)]
mod native_shape_tests;
#[cfg(test)]
mod ownership_paths_tests;
#[cfg(test)]
mod prep_fault_tests;
#[cfg(test)]
mod prepare_tests;
#[cfg(test)]
mod rcall_tests;
#[cfg(test)]
mod set_key_int_tests;
#[cfg(test)]
mod source_coll_tests;
#[cfg(test)]
mod switch_in_loop_tests;
#[cfg(test)]
mod switch_window_admission_tests;
#[cfg(test)]
mod switch_window_depth_tests;
#[cfg(test)]
mod switch_window_frame_tests;
#[cfg(test)]
mod switch_window_fused_charge_tests;
#[cfg(test)]
mod switch_window_move_tests;
#[cfg(test)]
mod switch_window_shadow_tests;
#[cfg(test)]
mod table_unit_key_tests;
#[cfg(test)]
mod tier_equiv_tests;
#[cfg(test)]
mod typed_call_window_tests;
#[cfg(test)]
mod v6_tests;
#[cfg(test)]
mod v8_tests;
#[cfg(test)]
mod weak_release_tests;

pub use error::{PanicReport, Secondary, TerminationClass, VmError};
pub use exec::run;
pub use frame::{CleanupEntry, ExecState, Frame, FrameKind};
pub use kernel::{HostError, HostServices};
pub use limits::{Limits, StepBudget, StepPolicy, MAX_STEP_BUDGET};
pub use native::{NativeFailure, NativeHost};
pub use value::{Slot, Value};
#[cfg(test)]
mod fused_pair_tests;

/// A hand-built test module with the imports (bytecode v13) that `reg` requires for the natives it calls: the module
/// itself when it already has them (no copy: some test modules are too deep to clone on a small stack), otherwise a
/// copy that has them. A module calling an index the registry does not have gets no imports (its verification then
/// fails at that call, as it would without imports).
#[cfg(test)]
pub(crate) fn test_imported<'m>(
    m: &'m pura_bytecode::BytecodeModule,
    reg: &pura_bytecode::NativeRegistry,
) -> std::borrow::Cow<'m, pura_bytecode::BytecodeModule> {
    let imports = pura_bytecode::Imports::required(m, reg).unwrap_or_default();
    if imports == m.imports {
        return std::borrow::Cow::Borrowed(m);
    }
    let mut m = m.clone();
    m.imports = imports;
    std::borrow::Cow::Owned(m)
}
