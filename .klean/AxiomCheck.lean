import Klean.AxiomGate
import Klean.Proofs.BoundsStatements
import Klean.Proofs.Posix
import Klean.Lifecycle
import Klean.BPF
import Klean.Proofs.RingbufSpaceStatements
import Klean.Proofs.RingbufSpaceGenStatements
import Klean.Proofs.KernelHelpers
import Klean.Proofs.DynptrSize
import Klean.Proofs.NonVacuity
import Klean.Proofs.PreCovers
import Klean.Proofs.DynptrRdonly
import Klean.Proofs.DynptrSizeof
import Klean.Proofs.DynptrSet
import Klean.Proofs.RingbufTotal
import Klean.Proofs.MinUl
import Klean.Proofs.RingbufAvail
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let cs : List Name := [
    ``Klean.Bounds.clamp_nonneg_spec,
    ``Klean.Bounds.clamp_nonneg_safe,
    ``Klean.Bounds.slot_ok_spec,
    ``Klean.Bounds.slot_ok_safe,
    ``Klean.Bounds.Ring.mask_slot_spec,
    ``Klean.Bounds.Ring.mask_slot_safe,
    ``Klean.Posix.str_len_spec,
    ``Klean.Posix.str_len_safe,
    ``Klean.BPF.work_callback_not_freed,
    ``Klean.BPF.work_not_freed,
    ``Klean.BPF.reserve_ok,
    ``Klean.BPF.queue_complete_rc,
    ``Klean.BPF.get_put_rc,
    ``Klean.BPF.trampoline_no_uaf,
    ``Klean.BPF.dyn_released_no_step,
    ``Klean.BPF.hasSpace_true,
    ``Klean.BPF.hasSpace_non_overwrite,
    ``Klean.BPF.avail_lt_total_non_overwrite,
    ``Klean.BPF.avail_room_non_overwrite,
    ``Klean.BPF.availData_le_used,
    ``Klean.BPF.availData_overwrite_min,
    ``Klean.BPF.availData_le_over,
    ``Klean.BPF.availData_non_overwrite,
    ``Klean.BPF.availData_poll_user_iff,
    ``Klean.BPF.fitRecord_true,
    ``Klean.BPF.roundRecLen_ge,
    ``Klean.BPF.roundRecLen_mod8,
    ``Klean.BPF.roundRecLen_lt,
    ``Klean.BPF.fitRecord_total,
    ``Klean.BPF.roundRecLen_mono,
    ``Klean.BPF.fitRecord_limit,
    ``Klean.BPF.commitHdr_not_busy,
    ``Klean.BPF.commitHdr_len,
    ``Klean.BPF.commitHdr_discard,
    ``Klean.BPF.commitHdr_keep_discard,
    ``Klean.BPF.commitWakeup_force,
    ``Klean.BPF.commitWakeup_cases,
    ``Klean.BPF.commitWakeup_no_wakeup,
    ``Klean.BPF.userSampleOk_bounds,
    ``Klean.Bounds.clamp_pre_nonvacuous,
    ``Klean.Bounds.slot_pre_nonvacuous,
    ``Klean.Bounds.mask_pre_nonvacuous,
    ``Klean.Posix.strlen_pre_nonvacuous,
    ``Klean.RingbufSpace.has_space_spec,
    ``Klean.RingbufSpace.has_space_safe,
    ``Klean.RingbufSpace.space_pre_nonvacuous,
    ``Klean.RingbufSpaceGen.spaceG_spec,
    ``Klean.RingbufSpaceGen.spaceG_safe,
    ``Klean.KernelHelpers.Round.round_spec,
    ``Klean.KernelHelpers.Round.round_safe,
    ``Klean.DynptrSize.small_spec,
    ``Klean.DynptrSize.small_safe,
    ``Klean.NonVacuity.clamp_pre_reached,
    ``Klean.NonVacuity.slot_pre_reached,
    ``Klean.NonVacuity.mask_pre_reached,
    ``Klean.NonVacuity.round_pre_reached,
    ``Klean.NonVacuity.dynptr_pre_reached,
    ``Klean.NonVacuity.space_pre_reached,
    ``Klean.NonVacuity.strlen_pre_reached,
    ``Klean.PreCovers.clamp_covers,
    ``Klean.PreCovers.slot_covers,
    ``Klean.PreCovers.mask_covers,
    ``Klean.PreCovers.round_covers,
    ``Klean.PreCovers.dynptr_covers,
    ``Klean.DynptrRdonly.rdonly_specOK,
    ``Klean.DynptrRdonly.rdonly_spec,
    ``Klean.DynptrRdonly.rdonly_safe,
    ``Klean.DynptrSizeof.size_specOK,
    ``Klean.DynptrSizeof.size_spec,
    ``Klean.DynptrSizeof.size_safe,
    ``Klean.DynptrSet.rdonlySet_specOK,
    ``Klean.DynptrSet.rdonlySet_spec,
    ``Klean.DynptrSet.rdonlySet_safe,
    ``Klean.DynptrSet.typeSet_specOK,
    ``Klean.DynptrSet.typeSet_spec,
    ``Klean.DynptrSet.typeSet_safe,
    ``Klean.NonVacuity.setType_pre_reached,
    ``Klean.RingbufTotal.total_specOK,
    ``Klean.RingbufTotal.total_spec,
    ``Klean.RingbufTotal.total_safe,
    ``Klean.NonVacuity.total_pre_reached,
    ``Klean.MinUl.min_specOK,
    ``Klean.MinUl.min_spec,
    ``Klean.MinUl.min_safe,
    ``Klean.NonVacuity.min_pre_reached,
    ``Klean.RingbufAvail.avail_specOK,
    ``Klean.RingbufAvail.avail_spec,
    ``Klean.RingbufAvail.avail_safe,
    ``Klean.RingbufAvail.overwrite_specOK,
    ``Klean.RingbufAvail.overwrite_spec,
    ``Klean.RingbufAvail.overwrite_safe,
    ``Klean.RingbufAvail.minAvail_specOK,
    ``Klean.RingbufAvail.minAvail_spec,
    ``Klean.RingbufAvail.minAvail_safe,
    ``Klean.NonVacuity.avail_pre_reached,
    ``Klean.NonVacuity.availOW_pre_reached,
    ``Klean.RingbufAdd.fit_specOK,
    ``Klean.RingbufAdd.fit_spec,
    ``Klean.RingbufAdd.fit_safe,
    ``Klean.NonVacuity.fit_pre_reached,
    ``Klean.DynptrSetSize.setSize_specOK,
    ``Klean.DynptrSetSize.setSize_spec,
    ``Klean.DynptrSetSize.setSize_safe,
    ``Klean.NonVacuity.setSize_pre_reached,
    ``Klean.NonVacuity.set_pre_reached,
    ``Klean.NonVacuity.rdonly_pre_reached,
    ``Klean.NonVacuity.size_pre_reached]
  let bad := Klean.badAxiomsOf env cs
  if !bad.isEmpty then panic! s!"bad axioms: {bad}"
  IO.println s!"AxiomGate ok ({cs.length} statements)"
