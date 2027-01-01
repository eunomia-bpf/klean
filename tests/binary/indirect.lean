import Solver.Binary.Indirect

open Solver.Binary.Indirect X86

-- The target survives an accumulator update and a pop into another GPR.
private def regCall : Transfer := ⟨true, .reg .r9, 3⟩
private def regCode : List (List UInt8) := [[0x31, 0xed], [0x5f], [0x41, 0xff, 0xd1]]
example : accept 32 6 regCode regCall = true := by decide +kernel
example : accept 32 6 regCode {regCall with call := false} = false := by decide +kernel
#guard !accept 32 6 regCode {regCall with src := .reg .rcx}
#guard !accept 32 6 regCode {regCall with len := 2}
#guard !accept 32 5 regCode regCall
#guard !accept (2^64 - 5) 6 regCode regCall
#guard !accept 32 6 [[0x31, 0xed], [0x5f, 0x41], [0xff, 0xd1]] regCall
#guard !accept 32 5 [[0x41, 0x59], [0x41, 0xff, 0xd1]] regCall
#guard !accept 32 6 [[0x45, 0x31, 0xc9], [0x41, 0xff, 0xd1]] regCall
#guard !accept 32 5 [[0x0f, 5], [0x41, 0xff, 0xd1]] regCall

-- An indexed memory jump depends on both base and index, even when only
-- a low byte is written. A store may alias the destination word.
private def indexed : Transfer :=
  ⟨false, .mem { base := some .rdi, index := some .rcx, scale := .s8, disp := -8 }, 4⟩
private def jump : List UInt8 := [0xff, 0x64, 0xcf, 0xf8]
example : accept 16 7 [[0x48, 0x8b, 0x27], jump] indexed = true := by decide +kernel
example : accept 16 6 [[0x31, 0xff], jump] indexed = false := by decide +kernel
#guard !accept 16 6 [[0xb1, 1], jump] indexed
#guard !accept 16 6 [[0x89, 7], jump] indexed
#guard !accept 16 6 [[0x75, 1], jump] indexed
#guard !accept 16 4 [[0xff, 0x64, 0xcf, 0xf9]] indexed

-- CALL [rsp-8] may overwrite the very slot it reads. POP changes RSP.
private def slot : Transfer := ⟨true, .mem {base := some .rsp, disp := -8}, 4⟩
example : accept 64 4 [[0xff, 0x54, 0x24, 0xf8]] slot = true := by decide +kernel
#guard !accept 64 5 [[0x58], [0xff, 0x54, 0x24, 0xf8]] slot
example : accept 64 7 [[0x90], [0xff, 0x25, 4, 0, 0, 0]]
    ⟨false, .mem {ripRel := true, disp := 4}, 6⟩ = true := by decide +kernel
