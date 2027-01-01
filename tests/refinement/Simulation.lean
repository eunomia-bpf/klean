import Solver.EndToEnd.Simulation

/-! A two-instruction implementation of one abstract update. The first
instruction is hidden and stages the value. The second publishes it. -/
namespace Tests.Refinement
open Solver.Core Solver.EndToEnd Solver.EndToEnd.Simulation

/-- Memory-system state is a published counter and a staging flag. -/
def platform : Platform where
  archId := .custom "test"
  memoryModel := .sequential
  ArchState := Unit
  ControlState := Unit
  TlbState := Unit
  PendingState := Unit
  MemoryState := Nat × Bool
  DeviceState := Unit
  IrqState := Unit
  IommuState := Unit
  BusState := Unit

def state (n : Nat) (staged : Bool) : MachineState platform :=
  ⟨fun _ => ⟨(), (), (), ()⟩, fun _ => 0, (n, staged), fun _ => (), (), (), ()⟩

def count (s : MachineState platform) : Nat := s.memorySys.1

def publish : Label := .vis (.fence 0 .release)

inductive Concrete : MachineState platform → Label → MachineState platform → Prop where
  | stage (n) : Concrete (state n false) .tau (state n true)
  | commit (n) : Concrete (state n true) publish (state (n + 1) false)

inductive Abstract : MachineState platform → Label → MachineState platform → Prop where
  | add (n) : Abstract (state n false) publish (state (n + 1) false)

def concrete : MachineSemantics platform := ⟨Concrete⟩
def abstract : MachineSemantics platform := ⟨Abstract⟩

def visible : Label → Option Label
  | .tau => none
  | l => some l

def sim : ForwardSim concrete abstract visible where
  rel s u := u = state (count s) false
  sim s l t u related step := by
    subst u
    cases step with
    | stage n => exact ⟨_, .refl _, rfl⟩
    | commit n => exact ⟨_, Steps.single (M := abstract) (Abstract.add n), rfl⟩

def monotone : Contract platform :=
  observed count (fun n => n = 0) (fun _ => True) (· ≤ ·) (fun _ => True)

theorem abstract_monotone : ContractSatisfied abstract (state 0 false) monotone where
  initPre := rfl
  stepGuar s l t _ step := by
    cases step with
    | add n => exact Nat.le_succ n
  reachPost _ _ := trivial
  traceOk _ _ _ := trivial

theorem concrete_monotone : ContractSatisfied concrete (state 0 false) monotone :=
  satisfied_observed (init := state 0 false) (abstractInit := state 0 false) sim rfl
    (view := count) (fun s u related => by subst u; rfl)
    Nat.le_refl abstract_monotone

/-- The hidden instruction is reachable, so the transfer covers a stutter. -/
example : Reachable concrete (state 0 false) (state 0 true) :=
  (Reachable.refl _).step (Concrete.stage 0)

end Tests.Refinement
