import Solver.Certificate.LinkedArrayReloc

open Solver.Certificate.LinkedArray Solver.Binary.Import

private def row (site pc : Nat) : Row :=
  ⟨0, 0, site, 0, 0, 0, 0, 0, [], pc, 8⟩

-- First and last slots overlap by one byte; the middle slot is far away.
private def batch : List Row := [row 0x1000 0x2000, row 0x4000 0x3000, row 0x1007 0x5000]
private def reversed : List Row := [row 0x1007 0x5000, row 0x4000 0x3000, row 0x1000 0x2000]
-- Exact adjacency: eight bytes apart, no overlap.
private def adjacent : List Row := [row 0x1000 0x2000, row 0x4000 0x3000, row 0x1008 0x5000]
-- Same site twice, bound to different target PCs.
private def duplicate : List Row := [row 0x1000 0x2000, row 0x4000 0x3000, row 0x1000 0x5000]

#guard checkSlots batch == false
#guard checkSlots reversed == false
#guard checkSlots adjacent == true
#guard checkSlots duplicate == false

example : checkSlots batch = false := by decide +kernel
example : checkSlots reversed = false := by decide +kernel
example : checkSlots adjacent = true := by decide +kernel
example : checkSlots duplicate = false := by decide +kernel
