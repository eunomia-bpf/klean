import Solver.Llvm.Address

/-! The two-index form of a register index inside a constant field path, as
`tests/extractor/test_indexed_gep.py` checks the extractor emits it. -/
open Klean.Llvm Klean.Llvm.Address

/-- `table->slot[j]` with 24-byte slots that start at byte 8. -/
def member : Instr :=
  .gep (.arr 24 (.i 8)) (.reg "p")
    [{ ty := .i 32, value := .reg "j" }, { ty := .i 64, value := .int 64 8 }]

def state (j : Word) : Rt :=
  { mem := Mem.empty, regs := [("p", .word (ptrOf 1 64)), ("j", .word j)] }

def address (s : Option Rt) : Option Word :=
  s.bind fun t => evalVal t 64 (.reg "v")

example : address (applyInstr (state 3) (some "v") member) = some (ptrOf 1 (64 + 3 * 24 + 8)) := by
  decide +kernel

/-- The 32-bit index is signed, so all ones selects the previous element. -/
example : address (applyInstr (state 4294967295) (some "v") member) = some (ptrOf 1 (64 - 24 + 8)) := by
  decide +kernel

/-- The same displacement holds for every index value and register file. -/
example (r : Rt) :
    path (.arr 24 (.i 8)) r 0 (.arr 24 (.i 8))
        [{ ty := .i 32, value := .reg "j" }, { ty := .i 64, value := .int 64 8 }] =
      (idxVal r { ty := .i 32, value := .reg "j" }).map fun v => v * 24 + 8 :=
  path_strided 24 r _ _ rfl
