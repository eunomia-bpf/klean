import Solver.Certificate.LinkedArrayReloc

/-! Slot bounds in the ELF64 import admission check. The span test alone
carries the boundary at the top of the address space; no overlap exists
in a one-row batch. -/

open Solver.Certificate.LinkedArray Solver.Binary.Import

private def row (site pc : Nat) : Row :=
  ⟨0, 0, site, 0, 0, 0, 0, 0, [], pc, 0⟩

private def slots (a b : Nat) : List Row := [row a 0x4000, row b 0x5000]

-- A single slot may end exactly at 2^64 and may start at zero.
example : checkSlots [row (2^64 - 8) 0x4000] = true := by decide +kernel
example : checkSlots [row 0 0x4000] = true := by decide +kernel
example : checkSlots [row 8 0x4000] = true := by decide +kernel

-- One byte past either end wraps and rejects even when there is nothing
-- to overlap.
example : checkSlots [row (2^64 - 7) 0x4000] = false := by decide +kernel
example : checkSlots [row (2^64 - 1) 0x4000] = false := by decide +kernel
example : checkSlots [row (2^64) 0x4000] = false := by decide +kernel

-- Zero and the last legal slot are separate in either order.
example : checkSlots (slots 0 (2^64 - 8)) = true := by decide +kernel
example : checkSlots (slots (2^64 - 8) 0) = true := by decide +kernel
example : checkSlots (slots 0 (2^64 - 1)) = false := by decide +kernel

-- Zero also pairs with an ordinary next slot in either order.
example : checkSlots (slots 0 8) = true := by decide +kernel
example : checkSlots (slots 8 0) = true := by decide +kernel
example : checkSlots (slots 0 7) = false := by decide +kernel
example : checkSlots (slots 7 0) = false := by decide +kernel

-- A legal slot after which no second slot fits, since 0 repeats a site.
example : checkSlots (slots (2^64 - 8) (2^64 - 8)) = false := by decide +kernel
example : checkSlots (slots (2^64 - 8) (2^64 - 16)) = true := by decide +kernel
