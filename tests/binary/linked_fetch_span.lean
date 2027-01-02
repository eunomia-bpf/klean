import Solver.EndToEnd.LinkedWrites

/-! Canonical fetch spans at both edges of the noncanonical range. -/
open Solver.Isa.FetchSpan Solver.Binary Solver.EndToEnd.LinkedWrites

-- The last low-canonical byte can be fetched. The next one cannot.
example : occupied 0x7fffffffffff 1 = true := by decide +kernel
example : occupied 0x7ffffffffff6 10 = true := by decide +kernel
example : occupied 0x7ffffffffff7 10 = false := by decide +kernel
example : occupied 0x800000000000 1 = false := by decide +kernel
example : occupied 0xffff7ffffffffffb 5 = false := by decide +kernel
example : occupied 0xffff800000000000 5 = true := by decide +kernel

private def checked (pc : Nat) (body : Control.Body) : Option Bool :=
  (lift (layout pc body)).map fetchable

private def nop : List UInt8 := [0x90]
private def store : List UInt8 := [0x89, 0x07]
private def ret : List UInt8 := [0xc3]

example : checked 0x1000 [nop, store, ret] = some true := by decide +kernel
-- NOP on the last low-canonical byte falls through into the hole.
example : checked 0x7fffffffffff [nop, store, ret] = some false := by decide +kernel
-- A final RET may end at the boundary. A NOP in the same place may not.
example : checked 0x7fffffffffff [ret] = some true := by decide +kernel
example : checked 0x7fffffffffff [nop] = some false := by decide +kernel
example : checked 0x7ffffffffffd [store, ret] = some true := by decide +kernel
-- The store crosses the boundary.
example : checked 0x7fffffffffff [store, ret] = some false := by decide +kernel
