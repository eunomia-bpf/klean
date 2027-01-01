import Solver.Core.Submachine

/-! A one-step machine embedded in a machine that may also reset. A
contract proved for the larger machine transfers to the smaller one, and
the larger machine's executions from the initial state stay inside its
reachable-state restriction. -/
namespace Tests.Submachine
open Solver.Core

def platform : Platform where
  archId := .custom "submachine"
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

inductive SmallStep : S → Label → S → Prop where
  | advance : SmallStep (state 0) .tau (state 1)

inductive BigStep : S → Label → S → Prop where
  | advance : BigStep (state 0) .tau (state 1)
  | reset : BigStep (state 1) .tau (state 0)

def small : MachineSemantics platform := ⟨SmallStep⟩
def big : MachineSemantics platform := ⟨BigStep⟩
def init : S := state 0

theorem small_subset_big : StepSubset small big := by
  intro s l t h
  cases h with
  | advance => exact BigStep.advance

theorem bounded (s : S) (reach : Reachable big init s) : value s ≤ 1 :=
  Reachable.invariant_induction (M := big) (init := init)
    (Inv := fun s => value s ≤ 1) (by simp [init, value, state])
    (fun _ _ _ _ step => by
      cases step with
      | advance => simp [value, state]
      | reset => simp [value, state]) s reach

def contract : Contract platform where
  pre s := value s = 0
  post s := value s ≤ 1
  rely _ _ := True
  guarantee s t := value t ≤ value s + 1 ∨ value t = 0
  traceSafe _ := True

theorem big_satisfied : ContractSatisfied big init contract where
  initPre := rfl
  stepGuar _ _ _ _ step := by
    cases step with
    | advance => left; simp [value, state]
    | reset => right; rfl
  reachPost s reach := bounded s reach
  traceOk := fun _ _ _ => trivial

theorem small_satisfied : ContractSatisfied small init contract :=
  ContractSatisfied.of_subset small_subset_big big_satisfied

theorem restricted_satisfied : ContractSatisfied (big.reachableRestrict init) init contract :=
  ContractSatisfied.reachableRestrict big_satisfied

example : Reachable small init (state 1) :=
  ⟨[.tau], Steps.single SmallStep.advance⟩

example : Reachable big init (state 1) :=
  Reachable.of_subset small_subset_big ⟨[.tau], Steps.single SmallStep.advance⟩

example : Reachable (big.reachableRestrict init) init (state 1) :=
  Reachable.reachableRestrict ⟨[.tau], Steps.single BigStep.advance⟩

example : Steps (big.reachableRestrict init) init [.tau] (state 1) :=
  Steps.reachableRestrict (Reachable.refl init) (Steps.single BigStep.advance)

example : contract.guarantee (state 0) (state 1) :=
  small_satisfied.stepGuar (state 0) .tau (state 1) (Reachable.refl init) SmallStep.advance

example (s : S) (reach : Reachable small init s) : value s ≤ 1 :=
  small_satisfied.reachPost s reach

example (s : S) (reach : Reachable (big.reachableRestrict init) init s) : value s ≤ 1 :=
  restricted_satisfied.reachPost s reach

end Tests.Submachine
