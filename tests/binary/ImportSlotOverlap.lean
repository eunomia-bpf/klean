import Solver.Certificate.LinkedArrayReloc

/-! Admission of ELF64 import batches when only non-neighboring slots collide.
The overlap is between the first and last rows; every adjacent pair is
separate. The middle slot lies far outside both spans. -/

open Solver.Certificate.LinkedArray Solver.Binary.Import

private def row (site pc : Nat) : Row :=
  ⟨0, 0, site, 0, 0, 0, 0, 0, [], pc, 0⟩

-- First slot [0, 8) and last slot [7, 15) share byte 7. The middle slot
-- [100, 108) is disjoint from both.
private def overlap : List Row := [row 0 0x4000, row 100 0x5000, row 7 0x6000]

example : checkSlots overlap = false := by decide +kernel
example : checkSlots overlap.reverse = false := by decide +kernel
example : checkSlots [overlap[2], overlap[0], overlap[1]] = false := by decide +kernel

-- Only the colliding ends are separate; the collision itself is pairwise.
example : Solver.Binary.Save.Separate (BitVec.ofNat 64 0) (BitVec.ofNat 64 100) := by decide +kernel
example : Solver.Binary.Save.Separate (BitVec.ofNat 64 100) (BitVec.ofNat 64 7) := by decide +kernel
example : ¬ Solver.Binary.Save.Separate (BitVec.ofNat 64 0) (BitVec.ofNat 64 7) := by decide +kernel

-- Moving the last slot one byte at a time around the first slot:
-- 8 touches the exclusive end and is admitted, 9 is separate, 7 and 6
-- still overlap from the other side, and a high slot wrapping past the
-- top of the address space is rejected by the span bound.
example : checkSlots [row 0 0x4000, row 100 0x5000, row 8 0x6000] = true := by decide +kernel
example : checkSlots [row 0 0x4000, row 100 0x5000, row 9 0x6000] = true := by decide +kernel
example : checkSlots [row 0 0x4000, row 100 0x5000, row 6 0x6000] = false := by decide +kernel
example : checkSlots [row 0 0x4000, row 100 0x5000, row (2^64 - 6) 0x6000] = false := by
  decide +kernel

-- One byte of wrap at the top of the address space is rejected even though
-- the modular distance test alone treats it as far from every low slot.
example : checkSlots [row 0 0x4000, row 100 0x5000, row (2^64 - 7) 0x6000] = false := by
  decide +kernel

-- The same slot bound twice rejects even with agreeing PCs, and the PCs
-- play no role in the admission decision.
example : checkSlots [row 0 0x4000, row 100 0x5000, row 0 0x6000] = false := by
  decide +kernel
example : checkSlots [row 0 0x4000, row 100 0x5000, row 0 0x4000] = false := by
  decide +kernel
example : checkSlots [row 0 0x4000, row 8 0x4000, row 16 0x4000] = true := by
  decide +kernel
