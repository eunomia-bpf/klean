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
-- A CALL of five bytes starting on the last low-canonical byte fetches one
example : occupied 0x7ffffffffffb 5 = true := by decide +kernel
example : occupied 0x7ffffffffffc 5 = false := by decide +kernel
-- A CALL starting in the hole returns to the first high-canonical byte:
-- the return is canonical but the fetch is not.
example : occupied 0xffff7ffffffffffb 5 = false := by decide +kernel
example : X86.canonical (BitVec.ofNat 64 (0xffff7ffffffffffb + 5)) = true := by decide +kernel
-- The allocation boundary: the first high-canonical byte fetches cleanly,
-- and a store ending exactly there may be followed by RET.
example : checked 0xffff800000000000 [store, ret] = some true := by decide +kernel
example : checked 0xffff800000000000 [nop, store, ret] = some true := by decide +kernel
-- A final JMP may end at the boundary; one byte earlier it crosses it.
private def jmp : List UInt8 := [0xe9, 0, 0, 0, 0]
example : checked 0x7ffffffffffb [jmp] = some true := by decide +kernel
example : checked 0x7ffffffffffc [jmp] = some false := by decide +kernel
-- A low-canonical fallthrough into the hole is rejected: the third NOP
-- ends at the first noncanonical address.
example : checked 0x7ffffffffffd [nop, nop] = some true := by decide +kernel
example : checked 0x7ffffffffffd [nop, nop, nop] = some false := by decide +kernel
-- The store crosses the boundary.
example : checked 0x7fffffffffff [store, ret] = some false := by decide +kernel

-- CALL span guard: a 5-byte CALL on the last low-canonical byte fetches
-- cleanly; one byte later its fetch crosses into the hole, even though
-- the return address (pc + 5) is canonical in both cases.
private def call : List UInt8 := [0xe8, 0, 0, 0, 0]
example : checked 0x7ffffffffffb [call] = some true := by decide +kernel
example : checked 0x7ffffffffffc [call] = some false := by decide +kernel
example : Solver.Isa.FetchSpan.occupied 0x7ffffffffffc 5 = false := by decide +kernel
example : X86.canonical (BitVec.ofNat 64 (0x7ffffffffffc + 5)) = true := by decide +kernel
-- Allocation prefix: a 4-byte `sub rsp, 8` ending on the last low-canonical
-- byte, followed by RET, is fetchable; starting one byte later is not.
private def sub : List UInt8 := [0x48, 0x83, 0xec, 0x08]
example : checked 0x7ffffffffffc [sub, ret] = some true := by decide +kernel
example : checked 0x7ffffffffffd [sub, ret] = some false := by decide +kernel
-- Passing control on the first high-canonical byte.
example : checked 0xffff800000000000 [sub, ret] = some true := by decide +kernel
