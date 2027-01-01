import Solver.EndToEnd.LinkedInterleave

open Solver.EndToEnd.LinkedBlock

-- endbr64; mov rax, [rdi+8]; ret
def readBlock : Block := [[0xf3, 0x0f, 0x1e, 0xfa], [0x48, 0x8b, 0x47, 0x08], [0xc3]]

theorem readBlock_interleaved : Interleaved 0x401000 readBlock :=
  Closed.interleaved (closed (by decide +kernel))

-- The same range with the load turned into a store is not accepted.
example : accept 0x401000 [[0xf3, 0x0f, 0x1e, 0xfa], [0x48, 0x89, 0x47, 0x08], [0xc3]] = false := by
  decide +kernel
