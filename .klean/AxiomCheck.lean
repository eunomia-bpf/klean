import Solver.AxiomGate
import Solver.Core
import Solver.Machine.Interrupt
import Solver.Machine.Memory
import Solver.Lifecycle.Machine
import Solver.EndToEnd
import Solver.Flow
import Solver.FlowCheck
import Solver.Machine.DMA
import Solver.Llvm.Effect
import Solver.Llvm.Summary
import Solver.Llvm.Buffer
import Solver.Llvm.Equiv
import Solver.Lifecycle
import Solver.Lifecycle.Protocol
import Solver.Lifecycle.Drain
import Solver.Conformance
import Solver.BpfLean
import Solver.BpfLeanReal
import Solver.BPF
import Solver.Isa.Bytes
import Solver.Isa.AsmContract
import Solver.Isa.JitRefinement
import Solver.Isa.X86
import Solver.Isa.Arm
import Solver.Isa.Transfer
import Solver.Isa.System
import Solver.Tactics.BitArith
import EnvSpec.Asm
import EnvSpec.Flow
import EnvSpec.FlowScan
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let cs : List Name := [
    ``Solver.Core.Steps.single,
    ``Solver.Core.Steps.trans,
    ``Solver.Core.Reachable.step,
    ``Solver.Core.Reachable.invariant_induction,
    ``Solver.Core.GhostErasure.erase_steps,
    ``Solver.Core.GhostErasure.lift_steps,
    ``Solver.Core.ForwardSim.sound_steps,
    ``Solver.Core.ForwardSim.sound_safety,
    ``Solver.Core.ForwardSim.comp,
    ``Solver.Core.View.sound_reachable,
    ``Solver.Core.View.sound_certificate,
    ``Solver.Core.View.frameLift_sound,
    ``Solver.Core.View.product_sound,
    ``Solver.Core.dischargeAssumption,
    ``Solver.Core.contract_discharge_sound,
    ``Solver.Core.semantic_certificate_compose,
    ``Klean.Llvm.Effect.project,
    ``Solver.Machine.MMU.stale_hit_without_ack,
    ``Solver.Machine.MMU.no_stale_translation_after_reclaim,
    ``Solver.Machine.IommuState.unmap_preserves_hit,
    ``Solver.Machine.IommuState.invalidate_preserves_dma,
    ``Solver.Machine.DeviceConfig.irq_requires_completion,
    ``Solver.Machine.DeviceConfig.external_irq_order,
    ``Solver.Machine.Bus.posted_invisible,
    ``Solver.Machine.DMA.isolated_step,
    ``Solver.Machine.DMA.teardown_isolated,
    ``Solver.Machine.DMA.teardown_reaches_free,
    ``Solver.Machine.DMA.reclamation_invariant,
    ``Klean.Llvm.Equiv.concrete,
    ``Solver.Machine.Interrupt.raise_pending,
    ``Solver.Machine.Interrupt.delivery_requires,
    ``Solver.Machine.Interrupt.blocked_raise,
    ``Solver.Machine.Interrupt.up_reentrant,
    ``Solver.Machine.Interrupt.delivery_frames_other,
    ``Solver.Machine.Interrupt.return_restores_stack,
    ``Solver.Machine.Memory.tso_forward,
    ``Solver.Machine.Memory.sc_visible,
    ``Solver.Machine.Memory.tso_other,
    ``Solver.Machine.Memory.dma_pending,
    ``Solver.Machine.Memory.dma_publication,
    ``Solver.Machine.Memory.readback_drained,
    ``Solver.Machine.Memory.readback_without_publication,
    ``Solver.Machine.Memory.tso_buffered_trace,
    ``Klean.Lifecycle.implementation_refines_protocol,
    ``Klean.Lifecycle.protocol_reachable,
    ``Klean.Lifecycle.driver_no_access_after_free,
    ``Klean.Lifecycle.Drain.tracks_step,
    ``Klean.Lifecycle.Drain.mixed_safe,
    ``Klean.Lifecycle.retired_suffix,
    ``Klean.Llvm.mixedSimulation,
    ``Klean.Llvm.contextual_refinement,
    ``Klean.Llvm.mixed_contract,
    ``Klean.Llvm.mixed_returns,
    ``Solver.EndToEnd.checkMonotonic_sound,
    ``Solver.EndToEnd.lookup_holds,
    ``Solver.EndToEnd.checkClosure_sound,
    ``Klean.Llvm.equiv_of_eq,
    ``Klean.Flow.checkInv_sound,
    ``Klean.Flow.checkInv_step,
    ``Klean.Flow.checkInv_exit,
    ``Klean.Flow.checkInvH_sound,
    ``Klean.Flow.checkInvE_sound,
    ``Klean.FlowCheck.ok_balanced,
    ``Klean.FlowCheck.leak_rejected,
    ``Klean.FlowCheck.double_release_rejected,
    ``Klean.FlowCheck.kCfg_leak_rejected,
    ``Klean.FlowCheck.loop_balanced,
    ``Klean.FlowCheck.grow_rejected,
    ``Klean.FlowCheck.sleep_atomic_rejected,
    ``Klean.FlowCheck.held_balanced,
    ``Klean.FlowCheck.held_entry_rejected,
    ``Klean.FlowCheck.take_balanced,
    ``Klean.FlowCheck.rel_balanced,
    ``Klean.Lifecycle.full_lifecycle,
    ``Klean.Lifecycle.Drain.check_sound,
    ``Klean.Flow.checkRank_sound,
    ``Klean.Lifecycle.readerStep_other,
    ``Klean.Lifecycle.releaseStep_other,
    ``Klean.Lifecycle.advanceStep_other,
    ``Klean.Lifecycle.release_only_positive,
    ``Klean.Lifecycle.reader_commute,
    ``Klean.Lifecycle.readerStep_preserves,
    ``Klean.Lifecycle.advanceStep_preserves,
    ``Klean.Lifecycle.lookup_commute,
    ``Klean.Lifecycle.attach_lookup_commute,
    ``Klean.Lifecycle.step_other,
    ``Klean.Lifecycle.detached_not_freeable,
    ``Klean.BpfLeanReal.step_callHelper_ok,
    ``Klean.BpfLeanReal.run_add,
    ``Klean.BpfLeanReal.run_stopped,
    ``Klean.BpfLeanReal.ja_branch,
    ``Klean.BpfLean.mapLookup_no_fault,
    ``Klean.BpfLean.availOracle_step,
    ``Klean.BpfLean.helper_functional,
    ``Klean.BpfLean.reach_call,
    ``Klean.Conformance.vectors_check,
    ``Klean.Conformance.vector_agrees,
    ``EnvSpec.wordBytes_length,
    ``EnvSpec.discharges_of_find,
    ``Klean.Isa.bytesOf_length,
    ``Klean.Isa.bytesOfWith_succ,
    ``Klean.Isa.bytesOf_head,
    ``Klean.Isa.asmDischarges_of_find,
    ``Klean.Isa.env_discharges_of_find,
    ``Klean.Isa.runProg_mono,
    ``Klean.Isa.stepProg_mono,
    ``Klean.Isa.Transfer.directCall,
    ``Klean.Isa.Transfer.jump,
    ``Klean.Isa.Transfer.conditional,
    ``Klean.Isa.Transfer.trap,
    ``Klean.Isa.Transfer.emptyRegister,
    ``Klean.Isa.System.decoded,
    ``Klean.Isa.System.frame,
    ``Klean.Isa.System.shadow_retire,
    ``Klean.Isa.System.shadow_reachable,
    ``Klean.Isa.System.compareExchange_sound,
    ``Klean.Isa.X86.nop_step,
    ``Klean.Isa.X86.run_nil,
    ``Klean.Isa.X86.run_append,
    ``Klean.Isa.X86.run_invariant,
    ``Klean.Isa.X86.run_stopped,
    ``Klean.Isa.Arm.run_zero,
    ``Klean.Isa.Arm.pc_default,
    ``Klean.Isa.Arm.stepi_decode,
    ``Klean.Isa.Arm.run_stepi_comm,
    ``Klean.Isa.Arm.run_add,
    ``Klean.Isa.Arm.run_invariant,
    ``Klean.Isa.Arm.run_error_stuck,
    ``Klean.Tactics.add_u32,
    ``Klean.Tactics.or_u32,
    ``Klean.Tactics.cmp_eq_u32,
    ``Klean.Tactics.cast_u32_id,
    ``Klean.Tactics.shl_u32,
    ``Klean.Llvm.summarize_ranked,
    ``Klean.Llvm.Buffer.check_sound,
    ``Klean.Llvm.Buffer.validGuard_sound,
    ``Klean.Llvm.evalVal_of_cval,
    ``Klean.Llvm.evalBinop_of_instrSafe,
    ``Klean.Llvm.applyInstr_binop_safe,
    ``Klean.Llvm.evalBinop_ne_none_of_opSafeWide,
    ``Klean.Llvm.evalBinop_ne_none_of_binopSafe,
    ``Klean.Llvm.trap_sdiv_intmin,
    ``Klean.Llvm.poison_shl_range,
    ``Klean.Llvm.poison_add_nsw,
    ``Klean.Llvm.poison_sub_nuw,
    ``Klean.Llvm.overflow_is_poison,
    ``Klean.Llvm.freeze_defined,
    ``Klean.Llvm.fresh_alloc_read_none,
    ``Klean.Llvm.store_then_load,
    ``Klean.Llvm.load_oob_none,
    ``Klean.Llvm.layout_pair,
    ``Klean.Llvm.fieldOffset_pair,
    ``Klean.Llvm.runFn_mono,
    ``Klean.Llvm.runEntry_mono,
    ``Klean.Llvm.evalBinop_weaken,
    ``Klean.Llvm.refines_trans,
    ``Klean.Llvm.equiv_trans,
    ``Klean.Llvm.equiv_of_refines_ubImpl,
    ``Klean.Llvm.checkVectors_sound,
    ``Klean.Llvm.agreesOnGrid_sound,
    ``Klean.Llvm.runEntry_add_const,
    ``Klean.Llvm.runEntry_udiv_zero,
    ``Klean.Llvm.runEntry_alloca_store_load,
    ``Klean.Llvm.refines_addFn_drop_nsw]
  let bad := Klean.badAxiomsOf env cs
  if !bad.isEmpty then panic! s!"bad axioms: {bad}"
  IO.println s!"AxiomGate ok ({cs.length} generic solver statements)"
