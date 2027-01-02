import Solver.Llvm.ReducedProduct

/-! Negative soundness tests for the abstract `scalarTransfer` reversal
branch (`llvm.bitreverse` / `llvm.bswap`): a tampered input — wrong arity,
an unbound register, a poison operand, or a name/width the parser must
refuse — is rejected, while the untampered singleton and interval
reversals are accepted. Each rejection is paired with an accept, so a
checker that rejected (or accepted) everything fails. -/

open Klean.Llvm Klean.Llvm.Reduced

private def bits (b : Bound) : Value :=
  scalarTransfer [("x", b)] 8 (.reverse .bits) [.reg "x"]

private def bytes (b : Bound) : Value :=
  scalarTransfer [("x", b)] 16 (.reverse .bytes) [.reg "x"]

-- Singleton intervals reverse exactly: bit 0 becomes bit 7, and the
-- byte order of `0x1234` swaps.
example : bits (some ⟨1, 1⟩) = some (some ⟨128, 128⟩) := by decide +kernel
example : bits (some ⟨0x12, 0x12⟩) = some (some ⟨0x48, 0x48⟩) := by decide +kernel
example : bits (some ⟨0, 0⟩) = some (some ⟨0, 0⟩) := by decide +kernel
example : bits (some ⟨255, 255⟩) = some (some ⟨255, 255⟩) := by decide +kernel
example : bytes (some ⟨0x1234, 0x1234⟩) = some (some ⟨0x3412, 0x3412⟩) := by decide +kernel

-- The abstract reversal widens through must/may ones: `[1, 2]` can
-- reverse to `0` (from `1`) or `192` (from `2`), and `[0x0102, 0x0103]`
-- swaps its byte order while only the low byte varies.
example : bits (some ⟨1, 2⟩) = some (some ⟨0, 192⟩) := by decide +kernel
example : bytes (some ⟨0x0102, 0x0103⟩) = some (some ⟨0x0201, 0x0301⟩) := by decide +kernel

-- An unknown input stays unknown, never a guessed singleton.
example : bits none = some (some ⟨0, 255⟩) := by decide +kernel
example : bytes none = some (some ⟨0, 65535⟩) := by decide +kernel

-- At width 1 a bit reversal is the identity; a one-byte `bswap`
-- (reached only by calling the transfer directly) is also the identity.
example : scalarTransfer [("x", some ⟨1, 1⟩)] 1 (.reverse .bits) [.reg "x"] =
    some (some ⟨1, 1⟩) := by decide +kernel
example : scalarTransfer [("x", some ⟨0xAB, 0xAB⟩)] 8 (.reverse .bytes) [.reg "x"] =
    some (some ⟨0xAB, 0xAB⟩) := by decide +kernel

-- Tampered operand lists are rejected, not truncated or padded.
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.reverse .bits) [] = none := by decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.reverse .bits) [.reg "x", .reg "x"] = none := by
  decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.reverse .bytes) [] = none := by decide +kernel
example : scalarTransfer [("x", some ⟨1, 1⟩)] 8 (.reverse .bytes) [.reg "x", .reg "x"] = none := by
  decide +kernel

-- An unbound register and a poison operand have no reversal.
example : scalarTransfer [] 8 (.reverse .bits) [.reg "x"] = none := by decide +kernel
example : scalarTransfer [] 16 (.reverse .bytes) [.reg "x"] = none := by decide +kernel
example : scalarTransfer [] 8 (.reverse .bits) [.poison] = none := by decide +kernel
example : scalarTransfer [] 16 (.reverse .bytes) [.poison] = none := by decide +kernel

-- The concrete evaluator agrees on the poison and arity refusals.
example : Reversal.eval .bits 8 [.poison] = some .poison := by decide +kernel
example : Reversal.eval .bytes 16 [.poison] = some .poison := by decide +kernel
example : Reversal.eval .bits 8 [] = none := by decide +kernel
example : Reversal.eval .bits 8 [.word 1, .word 2] = none := by decide +kernel
example : Reversal.eval .bytes 16 [.word 0x1234] = some (.word 0x3412) := by decide +kernel

-- The parser admits only the modeled names and widths: `bswap` needs
-- a width divisible by 16, and vectors or a zero width never parse.
#guard (Reversal.parse "llvm.bitreverse.i8").isSome
#guard (Reversal.parse "llvm.bswap.i16").isSome
#guard (Reversal.parse "llvm.bswap.i8").isNone
#guard (Reversal.parse "llvm.bswap.i24").isNone
#guard (Reversal.parse "llvm.bswap.i0").isNone
#guard (Reversal.parse "llvm.bitreverse.i0").isNone
#guard (Reversal.parse "llvm.bitreverse.v2i32").isNone
#guard (Reversal.parse "llvm.bswap.v2i32").isNone
#guard (Reversal.parse "llvm.reverse.i8").isNone
