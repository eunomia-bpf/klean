import Klean.FlowCheck
import Solver.Flow.Projection
import Solver.Core
import Solver.Certificate.FlowOwnership
open Klean.FlowCheck
#check Klean.Flow.checkInv_sound
#check Klean.FlowCheck.ok_balanced
#check Klean.FlowCheck.leak_rejected
#check Klean.FlowCheck.kCfg_leak_rejected
#check Klean.FlowCheck.loop_balanced
#check Klean.FlowCheck.sleep_atomic_rejected

namespace FlowProjectionCheck
open Klean.Flow Solver.Core

/-- A tiny platform and machine with one step that finishes the balanced block. -/
def tinyPlatform : Platform where
  archId := .custom "flow-test"
  memoryModel := .sequential
  ArchState := Unit
  ControlState := Unit
  TlbState := Unit
  PendingState := Unit
  MemoryState := Unit
  DeviceState := Unit
  IrqState := Unit
  IommuState := Unit
  BusState := Unit

def tinyInit : MachineState tinyPlatform where
  cpus := fun _ => ⟨(), (), (), ()⟩
  memory := fun _ => 0
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

/-- Memory word 0 records how many certified blocks executed (truncated at 1). -/
def tinyStep (s : MachineState tinyPlatform) (_ : Label)
    (s' : MachineState tinyPlatform) : Prop :=
  s.memory 0 = 0 ∧ s' = { s with memory := fun a => if a = 0 then 1 else s.memory a }

def tinyM : MachineSemantics tinyPlatform := ⟨tinyStep⟩

def proj (s : MachineState tinyPlatform) : Loc :=
  if s.memory 0 = 0 then ⟨0, []⟩ else ⟨1, ["resource"]⟩

theorem proj_step (s : MachineState tinyPlatform) (l : Label)
    (s' : MachineState tinyPlatform) (h : tinyM.step s l s') :
    proj s' = proj s ∨ FlowStep okCfg okInv (proj s) l (proj s') := by
  obtain ⟨h0, hs⟩ := h
  subst hs
  have hnext : FlowStep okCfg okInv ⟨0, []⟩ l ⟨1, ["resource"]⟩ :=
    FlowStep.next (by decide) (by decide) (by decide)
  simpa [proj, h0] using hnext

theorem flow_sound_on_tiny :
    ∀ s, Reachable tinyM tinyInit s → Certified okCfg okInv [] (proj s) :=
  flow_projection_sound (M := tinyM) okCfg okInv [] [] (by decide) ok_balanced rfl
    (fun s l s' h => proj_step s l s' h)

theorem flow_safe_on_tiny :
    ∀ s, Reachable tinyM tinyInit s → (proj s).block < okCfg.n :=
  flow_projection_safety (M := tinyM) okCfg okInv [] [] (by decide) ok_balanced rfl
    (fun s l s' h => proj_step s l s' h)
    (fun _ h => h.1)

theorem reachable_step_exists :
    ∃ s, Reachable tinyM tinyInit s ∧ proj s = ⟨0, []⟩ :=
  ⟨tinyInit, Reachable.refl tinyInit, by decide⟩

end FlowProjectionCheck

open Solver.Core Solver.EndToEnd.Flow Solver.Certificate.FlowOwnership Iris

-- A successful return from the acquisition fixture updates the exclusive
-- snapshot and preserves an arbitrary separate assertion.
example {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point)
    (ledger : AllAssumptionsHold (residual M init read takeCfg []))
    (frame : UPred (Option (Excl (DiscreteO (List String)))))
    (s : MachineState P) (hr : Reachable M init s) (returned : (read s).pc = none) :
    UPred.ownM (snapshot []) ∗ frame ⊢ |==> (UPred.ownM (snapshot ["resource"]) ∗ frame) := by
  have bound : takeCfg.entry < takeCfg.n := by decide
  obtain ⟨held, eq, upd⟩ := Solver.Certificate.FlowOwnership.verified snapshot
    (snapshot_updates takeCfg) read bound take_balanced ledger frame s hr
  have done : safe takeCfg ["resource"] (read s) :=
    (Solver.EndToEnd.Flow.verified bound take_balanced M init read ledger).reachPost s hr
  simp only [safe, returned, eq, Option.some.injEq] at done
  exact done ▸ upd
