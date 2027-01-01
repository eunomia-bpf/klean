import Solver.CallGraph.IndirectTarget

open Solver.Core Solver.CallGraph

namespace MutableBindingTests

private def platform : Platform where
  archId := .custom "slot-test"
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

private def state (v : Nat) : MachineState platform where
  cpus := fun _ => ⟨(), (), (), ()⟩
  memory := fun _ => 0
  memorySys := v
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

private def init : MachineState platform := state 1
private def replaced : MachineState platform := state 2
private def outside : MachineState platform := state 3

private def read (s : MachineState platform) (_i : Nat) : Nat := s.memorySys

private theorem read_init : read init 0 = 1 := rfl
private theorem read_replaced : read replaced 0 = 2 := rfl
private theorem read_outside : read outside 0 = 3 := rfl

private def machine : MachineSemantics platform where
  step s _ u := s = init ∧ u = replaced

private theorem step_replaced : machine.step init .tau replaced := ⟨rfl, rfl⟩
private def outsideMachine : MachineSemantics platform where
  step s _ u := s = init ∧ u = outside

private theorem step_outside : outsideMachine.step init .tau outside := ⟨rfl, rfl⟩

private def table : Table := ⟨[1], [2], [1, 2]⟩

private theorem table_check : table.check = true := by decide +kernel

private def owned : MachineState platform → Nat → Prop :=
  fun _ i => i = 0

private theorem bound : Binding machine init table read owned := by
  constructor
  · intro i j h
    have hi : i = 0 := by
      cases i with
      | zero => rfl
      | succ n => simp [table] at h
    subst hi
    have hj : j = 1 := by
      have h' : ([1] : List Nat)[0]? = some j := h
      simp at h'
      exact h'.symm
    subst hj
    exact read_init
  · intro s l u i hr hs hi
    obtain ⟨rfl, rfl⟩ := hs
    have hi0 : i = 0 := by
      cases i with
      | zero => rfl
      | succ n => simp [table] at hi
    subst hi0
    exact .inr ⟨rfl, by simp [table, read_replaced]⟩

-- The owned replacement keeps every dispatched target in the table.
example : ∀ s j, Reachable machine init s → read s 0 = j → j ∈ table.targets := by
  intro s j hr hj
  exact included table_check bound (actual := fun u => some (read u 0))
    (fun u k _ hku => ⟨0, by simp [table], Option.some.inj hku⟩) s j hr (by rw [hj])

-- The same replacement cannot be justified without ownership.
example : ¬ Binding machine init table read (fun _ _ => False) := by
  intro bad
  rcases bad.step init .tau replaced 0 (Reachable.refl init) step_replaced (by simp [table])
    with h | h
  · rw [read_replaced, read_init] at h
    exact absurd h (by decide)
  · exact h.1

-- An owned replacement to a value outside `updates` cannot be justified.
example : ¬ Binding outsideMachine init table read owned := by
  intro bad
  rcases bad.step init .tau outside 0 (Reachable.refl init) step_outside (by simp [table])
    with h | h
  · rw [read_outside, read_init] at h
    exact absurd h (by decide)
  · obtain ⟨_, h2⟩ := h
    have : read outside 0 = 3 := rfl
    rw [this] at h2
    simp [table] at h2

-- A target list missing the replacement value fails the table check.
example : (⟨[1], [2], [1]⟩ : Table).check = false := by decide +kernel

end MutableBindingTests
