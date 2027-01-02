import Solver.Llvm.PointerCast

open Klean.Llvm
open Klean.Llvm.PointerCast

/-- Two adjacent 4 KiB blocks. -/
def two : Layout where
  live b := b = 1 ∨ b = 2
  base b := b * 4096
  size _ := 4096
  null := rfl
  positive b h := by omega
  fits b h := by omega
  apart a b ha hb ne := by omega

-- The packed word does not fit in 64 bits, but its address does.
example : ptrOf 1 0 = 2 ^ 64 := by decide
example : ptrtoint two 64 (ptrOf 1 0) = 4096 := by decide

-- The same offset in two blocks gives two addresses.
example : ptrtoint two 64 (ptrOf 1 8) = 4104 := by decide
example : ptrtoint two 64 (ptrOf 2 8) = 8200 := by decide

-- One past the end of a block collides with the next block, so it is not in bounds.
example : ptrtoint two 64 (ptrOf 1 4096) = ptrtoint two 64 (ptrOf 2 0) := by decide
example : ¬ InBounds two (ptrOf 1 4096) := fun h => by
  have : ofsOf (ptrOf 1 4096) = 4096 := by decide
  have size : two.size (blockOf (ptrOf 1 4096)) = 4096 := rfl
  have := h.2
  omega

-- A narrow cast loses the distinction between the two blocks.
example : ptrtoint two 12 (ptrOf 1 8) = ptrtoint two 12 (ptrOf 2 8) := by decide

example : ptrtoint two 64 0 = 0 := ptrtoint_null two 64
