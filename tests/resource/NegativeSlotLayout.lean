import Solver.Certificate.Slot

/-! Negative soundness tests for submission-ring slot layouts, which no
other negative suite pins: a layout with no address bits, a zero-width
descriptor, or a descriptor that spills past the stride must be rejected
by `Layout.check`, while the exact-fit boundary verifies. -/

open Solver.Machine.Transaction.Slot

private def layout (bits stride offset width : Nat) : Layout :=
  ⟨bits, stride, offset, width⟩

-- A 12-bit ring of 32-byte slots, descriptor at offset 8, width 16.
example : (layout 12 32 8 16).check = true := by decide +kernel

-- No address bits, or no descriptor bytes, leaves no slot to publish.
example : (layout 0 32 8 16).check = false := by decide +kernel
example : (layout 12 32 8 0).check = false := by decide +kernel

-- A descriptor ending one byte past the stride overlaps the next slot.
example : (layout 12 32 17 16).check = false := by decide +kernel
example : (layout 12 31 16 16).check = false := by decide +kernel

-- The exact fit is the boundary: offset plus width equal to the stride
-- verifies, at both ends of the slot.
example : (layout 12 32 16 16).check = true := by decide +kernel
example : (layout 12 32 0 32).check = true := by decide +kernel
example : (layout 12 32 1 32).check = false := by decide +kernel
