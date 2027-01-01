import Solver.Core.Contract

/-! Weaken a proved contract along all four observable obligations. -/
namespace Tests.ContractWeaken
open Solver.Core

def platform : Platform where
  archId := .custom "contract"
  memoryModel := .sequential
  ArchState := Unit
  ControlState := Unit
  TlbState := Unit
  PendingState := Unit
  MemoryState := Nat
  DeviceState := Unit
  IrqState := Unit
  IommuState := Unit
  BusState := Unit

abbrev S := MachineState platform

def state (n : Nat) : S :=
  ⟨fun _ => ⟨(), (), (), ()⟩, fun _ => 0, n, fun _ => (), (), (), ()⟩

def value (s : S) : Nat := s.memorySys

inductive Transition : S → Label → S → Prop where
  | advance : Transition (state 0) .tau (state 1)

def machine : MachineSemantics platform := ⟨Transition⟩
def init : S := state 0

def strong : Contract platform where
  pre s := value s = 0
  post s := value s ≤ 1
  rely _ _ := True
  guarantee s t := value s ≤ value t
  traceSafe tr := tr.length ≤ 1

def weak : Contract platform where
  pre _ := True
  post s := value s ≤ 2
  rely _ _ := True
  guarantee s t := value s ≤ value t + 1
  traceSafe tr := tr.length ≤ 2

theorem bounded (s : S) (reach : Reachable machine init s) : value s ≤ 1 :=
  Reachable.invariant_induction (M := machine) (init := init)
    (Inv := fun s => value s ≤ 1) (by simp [init, value, state])
    (fun _ _ _ _ step => by
      change Transition _ _ _ at step
      cases step with
      | advance => simp [value, state]) s reach

theorem strong_satisfied : ContractSatisfied machine init strong where
  initPre := rfl
  stepGuar _ _ _ _ step := by
    change Transition _ _ _ at step
    cases step with
    | advance => simp [strong, value, state]
  reachPost s reach := bounded s reach
  traceOk _ _ run := by
    cases run with
    | refl => simp [strong]
    | step h rest =>
      change Transition _ _ _ at h
      cases h with
      | advance =>
        cases rest with
        | refl => simp [strong]
        | step h' _ =>
          change Transition _ _ _ at h'
          cases h'

example : ContractSatisfied machine init weak :=
  ContractSatisfied.weaken
    (fun _ => trivial)
    (fun _ _ h => Nat.le_trans h (Nat.le_succ 1))
    (fun _ _ _ h => Nat.le_trans h (Nat.le_succ _))
    (fun _ _ _ h => Nat.le_trans h (Nat.le_succ 1))
    strong_satisfied

end Tests.ContractWeaken
