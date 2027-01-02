import Solver.Certificate.Footprint

/-! Negative soundness tests for `Extent.checkLayout`, the footprint
layout gate that `field_byte` and `retired_fields` consume: a tampered
extent — a released size that disagrees with the allocation, a zero
allocation, no fields, a zero-width field, or a field running past the
allocation — must be rejected, while an extent whose fields merely sit
at an interior offset or fill the allocation exactly is accepted. Each
rejection is a kernel computation paired with the untampered case, so a
checker that rejected everything (or accepted everything) fails. -/

open Solver.Machine.Transaction

-- Two adjacent 8-byte fields in a 16-byte extent that is fully released.
private def good : Extent := ⟨16, 16, [⟨0, 8⟩, ⟨8, 8⟩]⟩

example : good.checkLayout = true := by decide +kernel
-- A single field covering the whole extent is also a layout.
example : (⟨16, 16, [⟨0, 16⟩]⟩ : Extent).checkLayout = true := by decide +kernel
-- An interior offset that still fits is not a tamper.
example : (⟨16, 16, [⟨1, 8⟩, ⟨9, 7⟩]⟩ : Extent).checkLayout = true := by decide +kernel

-- The released size must equal the allocated size, in either direction:
-- one byte short leaks a byte, one byte over claims unowned memory.
example : (⟨16, 15, [⟨0, 8⟩, ⟨8, 8⟩]⟩ : Extent).checkLayout = false := by decide +kernel
example : (⟨16, 17, [⟨0, 8⟩, ⟨8, 8⟩]⟩ : Extent).checkLayout = false := by decide +kernel
-- A zero allocation has no bytes to release.
example : (⟨0, 0, [⟨0, 8⟩]⟩ : Extent).checkLayout = false := by decide +kernel
-- An extent with no fields proves nothing about any byte.
example : (⟨16, 16, []⟩ : Extent).checkLayout = false := by decide +kernel
-- A zero-width field covers no byte, wherever it sits.
example : (⟨16, 16, [⟨0, 8⟩, ⟨8, 0⟩]⟩ : Extent).checkLayout = false := by decide +kernel
-- A field whose end passes the allocation end is rejected, even when
-- its offset alone lies inside the extent.
example : (⟨16, 16, [⟨0, 8⟩, ⟨9, 8⟩]⟩ : Extent).checkLayout = false := by decide +kernel
example : (⟨16, 16, [⟨0, 17⟩]⟩ : Extent).checkLayout = false := by decide +kernel
