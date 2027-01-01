import Solver.Binary.Forward

open Solver.Binary Solver.Binary.Transfer X86

example : Forward.Verified (layout 32 [[0xf3, 0x48, 0xa5]]) (Forward.addr 32) (.repeated .copy .q 3) :=
  Forward.verified (by rfl) rfl
example : Forward.Verified (layout 32 [[0xf3, 0x66, 0xab]]) (Forward.addr 32) (.repeated .fill .w 3) :=
  Forward.verified (by rfl) rfl
example : Forward.Verified (layout 32 [[0xa4], [0xff, 0xca], [0x75, 0xfb]]) (Forward.addr 32)
    (.counted ⟨.copy, .b, .rdx, .d, 1, 2, 2⟩) :=
  Forward.verified (by rfl) rfl
example : Forward.Verified (layout 32 [[0xab], [0xff, 0xc9], [0x75, 0xfb]]) (Forward.addr 32)
    (.counted ⟨.fill, .d, .rcx, .d, 1, 2, 2⟩) :=
  Forward.verified (by rfl) rfl

-- Forward overlap, equal pointers and a disjoint destination above the source.
example : Forward.Safe .copy 1 2 16 := by unfold Forward.Safe; decide
example : Forward.Safe .copy 8 8 16 := by unfold Forward.Safe; decide
example : Forward.Safe .copy 24 8 16 := by unfold Forward.Safe; decide
example : Forward.Safe .copy (2^64-1) (2^64-1) 0 := by unfold Forward.Safe; decide
example : Forward.Safe .fill (2^64-8) (2^64-1) 8 := by unfold Forward.Safe; decide
example : ¬ Forward.Safe .copy 2 1 16 := by unfold Forward.Safe; decide
example : ¬ Forward.Safe .fill (2^64-7) 0 8 := by unfold Forward.Safe; decide
example : ¬ Forward.Safe .copy 0 (2^64-7) 8 := by unfold Forward.Safe; decide

-- A partial overlap within one quadword still reads the original bytes.
private def initial := ((Mem.empty.write 10 0x42).write 11 0xab).write 19 0xfe
private def copied := run 2 ⟨.copy, .q, false, 2, 3, 0⟩ initial
#guard copied.read 9 == 0x42 && copied.read 10 == 0xab && copied.read 19 == 0xfe
private def filled := run 2 ⟨.fill, .w, false, 8, 0, 0x1234⟩ initial
#guard [8, 9, 10, 11].map filled.read == [0x34, 0x12, 0x34, 0x12]

-- Changing MOVSQ to STOSQ, dropping REX.W, or shifting the loop target
-- cannot justify the same operation and width.
example : (summarize 32 [[0xf3, 0x48, 0xab]]).map Family.ops ≠
    some [repOp .copy .q 3] := by decide +kernel
example : (summarize 32 [[0xf3, 0xa5]]).map Family.ops ≠
    some [repOp .copy .q 2] := by decide +kernel
example : (summarize 32 [[0xa4], [0xff, 0xca], [0x75, 0xfc]]).isNone := by decide +kernel
