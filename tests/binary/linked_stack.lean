import Solver.Certificate.LinkedStackPair

open Solver.Certificate.LinkedStack

-- Two nested calls, a spill and a balanced callee cleanup. Each RET
-- resumes by reading the saved word, with both callers still in scope.
private def inner : X86.Val := 0 - 16
private def outer : X86.Val := 0 - 8
private def nested (disp : UInt8) : Graph :=
  let one := [(outer, 105)]
  let two := (inner, 111) :: one
  [((100, initial), [0xe8, 1, 0, 0, 0]),
   ((105, initial), [0xc3]),
   ((106, outer, one), [0xe8, 1, 0, 0, 0]),
   ((111, outer, one), [0xc3]),
   ((112, inner, two), [0x48, 0x83, 0xec, 8]),
   ((116, inner - 8, two), [0x89, 0x44, 0x24, disp]),
   ((120, inner - 8, two), [0x48, 0x83, 0xc4, 8]),
   ((124, inner, two), [0xc3])]

example : Verified 100 0 (nested 4) 24 false := verified (by decide +kernel)
#guard !check (nested 4) 19 false 100
#guard !check (nested 5) 24 false 100
#guard !check (nested 16) 24 false 100
#guard !check (nested 24) 32 false 100
#guard !check ((nested 4).eraseIdx 1) 24 false 100
#guard !check ((nested 4).eraseIdx 3) 24 false 100
#guard !check [((0, initial), [0x54]), ((1, outer, []), [0xc3])] 8 false 0
#guard !check [((0, initial), [0x48, 0x89, 0xfc]), ((3, initial), [0xc3])] 8 false 0

private def cut : Graph := [((0, initial), [0x75, 1]), ((2, initial), [0xc3]),
  ((3, initial), [0x0f, 0x05])]
example : Verified 0 0 cut 0 true := verified (by decide +kernel)
#guard !check cut 0 false 0
#guard !check (cut.take 2) 0 true 0

open Solver.Binary in
example : Solver.Binary.decode [0x48, 0x6b, 0xc7, 0xff] =
    some (.user ⟨.imulr .q .rax (.reg .rdi) (some (-1)), 4⟩) := by decide +kernel
#guard (Solver.Binary.decode [0x69, 0xc7, 1, 0, 0]).isNone
#guard (Solver.Binary.decode [0x6b, 0xc7, 1, 0]).isNone

-- The same callee can resume at two different PCs. A graph keyed
-- solely by the callee address would lose one of these continuations.
private def shared : Graph :=
  [((0, initial), [0xe8, 6, 0, 0, 0]),
   ((5, initial), [0xe8, 1, 0, 0, 0]),
   ((10, initial), [0xc3]),
   ((11, outer, [(outer, 5)]), [0xc3]),
   ((11, outer, [(outer, 10)]), [0xc3])]
example : Verified 0 0 shared 8 false := verified (by decide +kernel)
#guard !check (shared.take 4) 8 false 0
