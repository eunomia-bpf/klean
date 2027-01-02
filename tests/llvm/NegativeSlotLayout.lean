import Solver.Certificate.Slot

/-! Negative soundness tests for `Slot.Layout.check`, the ring-layout
gate that `correct` consumes: a tampered layout — no address bits, a
zero-width descriptor, or a descriptor running past the slot stride —
must be rejected, while a descriptor that fills the stride exactly is
accepted. Each rejection is a kernel computation paired with the
untampered case, so a checker that rejected everything (or accepted
everything) fails. -/

open Solver.Machine.Transaction.Slot

-- 8-byte descriptors at offset 4 in 16-byte slots over 8 addresses.
private def good : Layout := ⟨3, 16, 4, 8⟩

example : good.check = true := by decide +kernel
-- A descriptor ending exactly at the stride boundary fits.
example : (⟨3, 16, 8, 8⟩ : Layout).check = true := by decide +kernel
-- A descriptor filling the whole stride at offset 0 fits.
example : (⟨1, 16, 0, 16⟩ : Layout).check = true := by decide +kernel
-- A zero stride cannot hold even a one-byte descriptor.
example : (⟨3, 0, 0, 1⟩ : Layout).check = false := by decide +kernel

-- No address bits means no ring at all.
example : (⟨0, 16, 4, 8⟩ : Layout).check = false := by decide +kernel
-- A zero-width descriptor describes no bytes.
example : (⟨3, 16, 4, 0⟩ : Layout).check = false := by decide +kernel
-- One byte past the stride spills into the next slot.
example : (⟨3, 16, 9, 8⟩ : Layout).check = false := by decide +kernel
example : (⟨3, 16, 0, 17⟩ : Layout).check = false := by decide +kernel
-- Shrinking the stride below the honest descriptor's end is the same
-- overflow from the other side.
example : (⟨3, 8, 4, 8⟩ : Layout).check = false := by decide +kernel
