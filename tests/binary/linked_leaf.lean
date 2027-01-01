import Solver.Certificate.LinkedImage

namespace LeafTest
open Solver.Certificate.LinkedLeaf

-- The trailer is available for fetch, even after a one-byte RET.
private def window (body : List UInt8) := body ++ List.replicate 14 0xcc

-- Indexed load, extension, shift, compare and conditional move.
private def body : List UInt8 :=
  [0x48, 0x8b, 0x44, 0xf7, 0x08, 0x0f, 0xb6, 0xc0, 0xc1, 0xe0, 0x03,
   0x83, 0xf8, 0x08, 0x0f, 0x44, 0xc1, 0xc3]

example : Solver.Certificate.LinkedImage.Verified 4096 0 (window body) 6 :=
  Solver.Certificate.LinkedImage.verified (by decide +kernel)

-- An embedded RET byte belongs to the displacement or immediate.
example : check 0 (window [0x48, 0x8b, 0x44, 0xf7, 0xc3, 0xc3]) 2 = true := by decide +kernel
example : check 0 (window [0xb8, 0xc3, 0, 0, 0, 0xc3]) 2 = true := by decide +kernel
#guard !check 0 (window [0xb8, 0xc3, 0, 0, 0]) 2
#guard !check 0 (window [0x48, 0x8b, 0x44, 0xf7, 0xc3]) 2

-- Reverse the load, branch, trap, or end the window too early.
#guard !check 0 (window [0x48, 0x89, 0x44, 0xf7, 0x08, 0xc3]) 2
#guard !check 0 (window [0x74, 0, 0xc3]) 2
#guard !check 0 (window [0x0f, 0x05, 0xc3]) 2
#guard !check 0 (window body) 5
#guard !check 0 (body ++ List.replicate 13 0xcc) 6
#guard !check 0 (window [0xc3, 0x90]) 1
#guard !check (2^64 - 15) (window [0x90, 0xc3]) 2

end LeafTest
