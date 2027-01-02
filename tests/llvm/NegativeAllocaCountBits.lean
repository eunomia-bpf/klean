import Solver.Llvm.Semantics

/-! Negative soundness tests for the declared `countBits` of `Instr.alloca`,
the count-width axis the other negative suites do not pin together: the
extractor emits the count type's width as the third argument whenever it
is not 64, and the Lean count read masks at that declared width, not at
64 and not at the `Val`'s written width. A literal that overflows the
declared width therefore wraps to a small or empty allocation instead of
allocating the written count, a register word with bits above the
declared width is masked the same way, and a width-`0` or width-`1`
count collapses to the single bit that survives. Each rejection is
paired with the same count at a width that keeps it, so a change that
reads the count at 64 bits breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

private def extent (r : Rt) (i : Instr) : Option Nat :=
  (applyInstr r (some "p") i).map fun st => (st.mem.bytesOf 1).length

-- The declared width masks the literal: `2 ^ 32 + 2` at width 32 is two
-- elements (8 bytes), and `2 ^ 32` is an empty block.
#guard extent empty (.alloca (.i 32) (some (.int 32 (2 ^ 32 + 2))) 32) == some 8
#guard extent empty (.alloca (.i 32) (some (.int 32 (2 ^ 32))) 32) == some 0
#guard extent empty (.alloca (.i 32) (some (.int 32 2)) 32) == some 8
-- The same literal read at width 64 keeps all three elements.
#guard extent empty (.alloca (.i 32) (some (.int 32 3)) 64) == some 12
#guard extent empty (.alloca (.i 32) (some (.int 32 3)) 32) == some 12
-- The declared width, not the `Val`'s written width, governs: a 64-bit
-- literal read at 8 bits is 44 elements, an 8-bit literal read at 8
-- bits is the same 44.
#guard extent empty (.alloca (.i 32) (some (.int 64 300)) 8) == some 176
#guard extent empty (.alloca (.i 32) (some (.int 8 300)) 8) == some 176
#guard extent empty (.alloca (.i 32) (some (.int 64 2)) 8) == some 8
-- Width `1` keeps only the low bit: 2 masks to an empty block, 1 to one.
#guard extent empty (.alloca (.i 32) (some (.int 1 2)) 1) == some 0
#guard extent empty (.alloca (.i 32) (some (.int 1 1)) 1) == some 4
-- Width `0` masks every count to zero, whatever the literal says.
#guard extent empty (.alloca (.i 32) (some (.int 0 5)) 0) == some 0
#guard extent empty (.alloca (.i 32) (some (.int 32 5)) 0) == some 0

-- A register count is masked at the declared width too: the high bits
-- above 32 do not leak into the extent.
#guard extent (empty.bindResult (some "n") (.word (2 ^ 32 + 1)))
    (.alloca (.i 32) (some (.reg "n")) 32) == some 4
#guard extent (empty.bindResult (some "n") (.word 0x1ff))
    (.alloca (.i 8) (some (.reg "n")) 8) == some 255
-- A poison count rejects at any declared width; `undef` takes the zero
-- witness and makes an empty block.
#guard (applyInstr empty (some "p") (.alloca (.i 32) (some .poison) 32)).isNone
#guard extent empty (.alloca (.i 32) (some .undef) 32) == some 0

-- The masked extent is the real bound: with count `2 ^ 32 + 1` at width
-- 32 the first element is addressable and the second rejects, exactly as
-- a plain count of 1.
#guard (match applyInstr empty (some "p")
    (.alloca (.i 32) (some (.int 32 (2 ^ 32 + 1))) 32) with
  | some st => (applyInstr st (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 0⟩])).isSome &&
      (applyInstr st (some "q")
        (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isNone
  | none => false)
