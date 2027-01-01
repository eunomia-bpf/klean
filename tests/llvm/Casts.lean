import Solver.Llvm.Private
import Solver.Llvm.ReducedProduct

open Klean.Llvm

private def state : Rt :=
  { mem := Mem.empty
    blockBase := fun b => 32 * b
    pointerAt := fun a => ptrOf (a / 32) (a % 32) }

example : castPointer state true 64 (.word (ptrOf 1 3)) = some (.word 35) := by decide
example : castPointer state true 64 (.word (ptrOf 2 3)) = some (.word 67) := by decide
example : castPointer state true 4 (.word (ptrOf 2 3)) = some (.word 3) := by decide
example : castPointer state false 64 (.word 32) = some (.word (ptrOf 1 0)) := by decide
example : 32 < ptrOf 1 0 := by decide
example : castPointer state false 64 (.word 67) = some (.word (ptrOf 2 3)) := by decide
example : castPointer state false 8 (.word 256) = some (.word 0) := by decide
example : castPointer state true 64 (.word (ptrOf 1 35)) = none := by decide
example : castPointer state true 64 .poison = some .poison := by decide
example : (applyInstr state (some "r") (.bitcast 32 .poison)).bind (·.get "r") =
    some .poison := by decide
example : (applyInstr state (some "r") (.bitcast 32 (.int 32 0x7fc12345))).bind (·.get "r") =
    some (.word 0x7fc12345) := by decide

private def slot : Val := .reg "slot"
private def store : Instr := .store (.i 8) slot (.int 8 17) 1
private def read (r : Rt) := (applyInstr r (some "x") (.load (.i 8) slot 1)).bind (·.get "x")

private def allocated : Option Rt := do
  let r ← applyInstr state (some "slot") (.alloca (.i 8) none)
  let r ← applyInstr r none (.lifetime true 1 slot)
  applyInstr r none store

private def ended := allocated.bind fun r => applyInstr r none (.lifetime false 1 slot)
private def restarted := ended.bind fun r => applyInstr r none (.lifetime true 1 slot)

example : allocated.bind read = some (.word 17) := by decide
example : ended.bind read = some .poison := by decide
example : (ended.bind fun r => applyInstr r none store).isNone := by decide
example : restarted.bind read = none := by decide
example : (restarted.bind fun r => applyInstr r none store).bind read = some (.word 17) := by decide
example : (allocated.bind fun r => applyInstr r none (.lifetime false 2 slot)).isNone := by decide
example : (allocated.bind (·.get "slot")) = (restarted.bind (·.get "slot")) := by decide

-- A small offset alone does not bound a block's numeric address.
example : Reduced.addressBits (some ⟨3, 7⟩) = some ⟨3, 7⟩ := by decide
example : Reduced.addressBits (some ⟨ptrOf 1 3, ptrOf 1 7⟩) = none := by decide
example : Reduced.addressBits (some ⟨0, ptrOf 1 0⟩) = none := by decide
