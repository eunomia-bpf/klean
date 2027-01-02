import Solver.Certificate.LinkedImage

/-! Negative soundness tests for `Solver.Certificate.LinkedLeaf.check`,
the byte-level gate for a straight-line x86-64 leaf region: the fetch
is decoded instruction by instruction from the actual bytes, a final
RET must end the region with exactly 14 bytes of lookahead, and the
rank must count every instruction. No other negative suite pins this
checker. Tampering with the rank, the terminator, the instruction
kind, the lookahead length, or the PC bound must reject, while the
untampered sequences — a lone RET, a NOP before the RET, and a scalar
move before the RET — accept. Each rejection is paired with those
acceptances, so a checker that rejected or accepted everything fails
the suite. -/

open Solver.Certificate.LinkedLeaf

-- Untampered: a lone RET, a NOP before the RET, and a scalar move
-- (`mov rax, rbx`) before the RET. Rank counts every instruction,
-- RET included.
example : check 0 ([0xc3] ++ List.replicate 14 0) 1 = true := by decide
example : check 0 ([0x90, 0xc3] ++ List.replicate 14 0) 2 = true := by decide
example : check 0 ([0x48, 0x89, 0xd8, 0xc3] ++ List.replicate 14 0) 2 = true := by decide

-- The rank is exact: one less and one more than the instruction count
-- both reject.
example : check 0 ([0xc3] ++ List.replicate 14 0) 0 = false := by decide
example : check 0 ([0xc3] ++ List.replicate 14 0) 2 = false := by decide
example : check 0 ([0x90, 0xc3] ++ List.replicate 14 0) 1 = false := by decide
example : check 0 ([0x90, 0xc3] ++ List.replicate 14 0) 3 = false := by decide

-- The terminator must be a RET: replacing it with a second NOP leaves
-- no final return, and a trailing NOP after the move is not a RET.
example : check 0 ([0x90, 0x90] ++ List.replicate 14 0) 2 = false := by decide
example : check 0 ([0x48, 0x89, 0xd8] ++ List.replicate 15 0) 1 = false := by decide

-- A store, a branch, a push, or a locked instruction ends the leaf
-- fragment: none of them is a scalar fall-through, so each rejects
-- even with a RET following.
example : check 0 ([0x48, 0x89, 0x18, 0xc3] ++ List.replicate 14 0) 2 = false := by decide
example : check 0 ([0xeb, 0x00, 0xc3] ++ List.replicate 14 0) 2 = false := by decide
example : check 0 ([0x53, 0xc3] ++ List.replicate 14 0) 2 = false := by decide
example : check 0 ([0xf0, 0xff, 0xc0, 0xc3] ++ List.replicate 14 0) 2 = false := by decide

-- The move direction matters: `mov [rcx], eax` writes memory, not a
-- register, so it is not the scalar move the acceptance above uses.
example : check 0 ([0x89, 0x01, 0xc3] ++ List.replicate 14 0) 2 = false := by decide

-- A load from memory is a plain scalar here: `mov rdx, [rax]` followed
-- by a RET accepts. The byte tamper that swaps the direction into a
-- store is what the rejection above pins.
example : check 0 ([0x48, 0x8b, 0x10, 0xc3] ++ List.replicate 14 0) 2 = true := by decide

-- The buffer must cover a full 15-byte fetch window at every step:
-- a lone RET byte, or 14 bytes, cannot even be decoded.
example : check 0 [0xc3] 1 = false := by decide
example : check 0 ([0xc3] ++ List.replicate 13 0) 1 = false := by decide

-- The final RET must end exactly 14 lookahead bytes short of the end:
-- one extra trailing byte rejects, even though the RET still decodes.
example : check 0 ([0xc3] ++ List.replicate 15 0) 1 = false := by decide

-- The region must fit in the 64-bit address space: a PC of `2^64 - 15`
-- with a 15-byte window accepts exactly at the boundary, one byte
-- further rejects.
example : check (2^64 - 15) ([0xc3] ++ List.replicate 14 0) 1 = true := by decide
example : check (2^64 - 14) ([0xc3] ++ List.replicate 14 0) 1 = false := by decide
