import Solver.Certificate.LinkedBranchPair

open Solver.Certificate.LinkedBranch

private def branch : Solver.Certificate.LinkedValue.Chunks :=
  [[0x53], [0x85, 0xff], [0x74, 0xfb]]

example : Verified 100 32 branch 8 (.branch 132 137) := verified (by decide +kernel)
#guard (check 7 132 0 none branch).isNone
#guard (check 8 132 0 none (branch ++ [[0xc3]])).isNone
#guard (check 8 132 0 none [[0x89, 0x07], [0x74, 0xfb]]).isNone

private def literalCall : Solver.Certificate.LinkedValue.Chunks :=
  [[0x50], [0x48, 0xc7, 0x04, 0x24, 0, 0, 0, 0], [0xbf, 17, 0, 0, 0],
   [0x45, 0x31, 0xc0], [0xe8, 5, 0, 0, 0]]

example : Verified 0 32 literalCall 16 (.call 59 54 17) := verified (by decide +kernel)
#guard (check 15 32 0 none literalCall).isNone
#guard (check 16 32 0 none (literalCall.set 3 [0x89, 0xf7])).isNone
#guard (check 16 32 0 none (literalCall.set 1 [0x48, 0x89, 0x44, 0x24, 1])).isNone
