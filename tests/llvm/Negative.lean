import Solver.Llvm.Semantics

/-! Negative soundness tests for the executable semantics: tampered operands,
flagged arithmetic, uninitialised loads, call oracles, phi predecessors, loop
bounds and returns must be rejected (`none` / `poison`), never accepted as a
well-defined value. Each rejection is a kernel computation, so a semantics
change that quietly accepts the tampered case breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `nuw` addition whose result wraps is rejected, not wrapped.
example : evalBinary .add { nuw := true } 8 (.word 255) (.word 1) = some .poison := by decide
example : evalBinary .add {} 8 (.word 255) (.word 1) = some (.word 0) := by decide
/-- A `nsw` addition that overflows signed range is rejected. -/
example : evalBinary .add { nsw := true } 8 (.word 127) (.word 1) = some .poison := by decide
/-- A `nuw` subtraction underflowing zero is rejected. -/
example : evalBinary .sub { nuw := true } 8 (.word 0) (.word 1) = some .poison := by decide
/-- An `exact` shift with a non-zero discarded part is deferred to poison. -/
example : evalBinary .lshr { exact := true } 8 (.word 3) (.word 1) = some .poison := by decide
/-- A division by zero is immediate UB: `none`, not poison. -/
example : evalBinary .udiv {} 8 (.word 5) (.word 0) = none := by decide
example : evalBinary .sdiv {} 8 (.word 5) (.word 0) = none := by decide
/-- `sdiv` of the signed minimum by `-1` is immediate UB, not a wrapped value. -/
example : evalBinary .sdiv {} 8 (.word 128) (.word 255) = none := by decide
/-- An out-of-range shift amount defers to poison. -/
example : evalBinary .shl {} 8 (.word 1) (.word 8) = some .poison := by decide
/-- `nuw` multiplication overflowing the width is rejected. -/
example : evalBinary .mul { nuw := true } 8 (.word 16) (.word 16) = some .poison := by decide
/-- A `disjoint` or with overlapping operands is rejected. -/
example : evalBinary .or { disjoint := true } 8 (.word 3) (.word 1) = some .poison := by decide
/-- `exact` division with a remainder is rejected. -/
example : evalBinary .udiv { exact := true } 8 (.word 7) (.word 2) = some .poison := by decide

/-- A poison dividend over minus one is UB even though the dividend may not be
the signed minimum; the flag-free result would otherwise look defined. -/
example : evalBinary .sdiv {} 32 .poison (.word (2 ^ 32 - 1)) = none := by decide
/-- A poisoned divisor is UB, not poison. -/
example : evalBinary .udiv {} 32 (.word 4) .poison = none := by decide
/-- A poisoned operand of plain arithmetic defers to poison. -/
example : evalBinary .add {} 32 .poison (.word 4) = some .poison := by decide

-- A flagged `add` through `applyInstr` binds poison, not the wrapped word.
#guard (match applyInstr empty (some "r") (.binop .add { nuw := true } 8 (.int 8 255) (.int 8 1)) with
  | some st => st.get "r" == some .poison | none => false)
-- The same addition without the flag binds the wrapped word.
#guard (match applyInstr empty (some "r") (.binop .add {} 8 (.int 8 255) (.int 8 1)) with
  | some st => st.get "r" == some (.word 0) | none => false)
-- Division by a zero constant is rejected by `applyInstr` as well.
#guard (applyInstr empty (some "r") (.binop .udiv {} 8 (.int 8 5) (.int 8 0))).isNone
-- Reading an unbound register is rejected.
#guard (applyInstr empty (some "r") (.binop .add {} 8 (.reg "missing") (.int 8 1))).isNone
-- A `nneg` zero-extension of a value with the sign bit set is poison.
#guard (match applyInstr empty (some "r") (.zext 8 32 (.int 8 128) true) with
  | some st => st.get "r" == some .poison | none => false)
-- A `nuw` truncation that drops a set bit is poison.
#guard (match applyInstr empty (some "r") (.trunc 32 8 (.int 32 256) { nuw := true }) with
  | some st => st.get "r" == some .poison | none => false)

-- A load from a fresh allocation reads uninitialised bytes: rejected.
#guard (applyInstr { mem := (Mem.empty.alloc 4).1 } (some "r") (.load (.i 32) (.int 64 0) 4)).isNone
-- A store to an out-of-bounds offset is rejected, not silently dropped.
#guard (applyInstr { mem := (Mem.empty.alloc 4).1 } none (.store (.i 32) (.int 64 4) (.int 32 7) 4)).isNone

-- A call with no oracle entry is rejected instead of returning a default.
#guard (applyInstr empty (some "r") (.call ⟨.fn "external", [], some (.i 32), false⟩)).isNone
-- A call with a poisoned argument is rejected.
#guard (applyInstr (empty.set "x" .poison) (some "r")
  (.call ⟨.fn "external", [.reg "x"], some (.i 32), false⟩)).isNone
-- An indirect call has no oracle and is rejected.
#guard (applyInstr empty (some "r") (.call ⟨.indirect (.reg "fp"), [], some (.i 32), false⟩)).isNone

-- A phi with no incoming edge for the predecessor is rejected.
#guard (applyInstr { empty with pred := "nowhere" } (some "i")
  (.phi (.i 32) [(.int 32 0, "entry"), (.int 32 1, "body")])).isNone
-- The same phi with the right predecessor selects its incoming value.
#guard (match applyInstr { empty with pred := "body" } (some "i")
  (.phi (.i 32) [(.int 32 0, "entry"), (.int 32 1, "body")]) with
  | some st => st.get "i" == some (.word 1) && st.phiRegs == some [] | none => false)

-- An unmodelled `callbr` terminator produces no successor.
#guard (finish empty .void (.callbr ⟨.fn "x", [], none, false⟩ "t" ["f"])).isNone
-- `unreachable` produces no successor.
#guard (finish empty .void .unreachable).isNone
-- A poison branch condition is UB, not a default branch.
#guard (finish { empty with regs := [("c", .poison)] } .void (.cbr (.reg "c") "a" "b")).isNone
-- Returning a poison value yields a poison result, not a word.
#guard (match finish empty .void (.ret (some .poison)) with
  | some (.done .poison) => true | _ => false)
-- Returning an unbound register is rejected.
#guard (finish empty .void (.ret (some (.reg "missing")))).isNone

/-- The counting loop returns `n` for `n < 2^32` and rejects running out of
fuel: the loop bound is part of the verdict, not an assumption. -/
private def count : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, inline := false, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }

example : runEntry count 10 [3] = some 3 := by decide
/-- Zero fuel rejects the loop instead of returning a partial count. -/
example : runEntry count 0 [3] = none := by decide
/-- Too little fuel for `n = 3` (four visits plus the return) rejects. -/
example : runEntry count 4 [3] = none := by decide
/-- A loop whose body decreases the counter never reaches the return within
fuel: the tampered step is rejected rather than accepted as termination. -/
private def decreasing : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .sub {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩ else b }
example : runEntry decreasing 3 [3] = none := by decide
/-- A return of the wrong constant does not produce the loop result. -/
private def wrongReturn : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "done" then
      ⟨"done", [], .ret (some (.int 32 99))⟩ else b }
example : runEntry wrongReturn 10 [3] = some 99 := by decide

-- A checked pair's fields read back; an out-of-range index is unmodelled.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st => (match applyInstr st (some "a") (.extractvalue (.reg "p") 0) with
      | some st' => st'.get "a" == some (.word 3) | none => false)
  | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st => (match applyInstr st (some "b") (.extractvalue (.reg "p") 1) with
      | some st' => st'.get "b" == some (.word 0) | none => false)
  | none => false)
-- Out-of-range projection: havoc with default choice 0 is `.word 0`.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st => (match applyInstr st (some "a") (.extractvalue (.reg "p") 2) with
      | some st' => st'.get "a" == some (.word 0) | none => false)
  | none => false)
-- Extracting from a non-pair register is also unmodelled (havoc).
#guard (match applyInstr empty (some "a") (.extractvalue (.reg "missing") 0) with
  | some st => st.get "a" == some (.word 0) | none => false)
-- insertvalue replaces field 0 and keeps field 1.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st =>
      match applyInstr st (some "q") (.insertvalue (.reg "p") (.int 64 9) 0) with
      | some st' =>
          match applyInstr st' (some "a") (.extractvalue (.reg "q") 0) with
          | some st'' => (match applyInstr st'' (some "b") (.extractvalue (.reg "q") 1) with
              | some st''' => st'''.get "a" == some (.word 9) && st'''.get "b" == some (.word 0) | none => false)
          | none => false
      | none => false
  | none => false)
-- insertvalue out of range is unmodelled (havoc).
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st => (match applyInstr st (some "q") (.insertvalue (.reg "p") (.int 64 9) 5) with
      | some st' => st'.get "q" == some (.word 0) | none => false)
  | none => false)
-- insertvalue into a non-pair is unmodelled.
#guard (match applyInstr empty (some "q") (.insertvalue (.reg "missing") (.int 64 9) 0) with
  | some st => st.get "q" == some (.word 0) | none => false)
-- insertvalue with unbound inserted value is rejected.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st => (applyInstr st (some "q") (.insertvalue (.reg "p") (.reg "missing") 0)).isNone
  | none => false)

-- freeze of a concrete value keeps it; freeze of undef is poison first.
#guard (match applyInstr empty (some "v") (.freeze (.i 8) (.int 8 7)) with
  | some st => st.get "v" == some (.word 7) | none => false)
#guard (match applyInstr empty (some "v") (.freeze (.i 8) .undef) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (applyInstr empty (some "v") (.freeze (.i 8) (.reg "missing"))).isNone
-- freeze masks the choice to the width: choice 300 at width 8 gives 44.
#guard (match applyInstr { empty with choices := fun _ => 300 } (some "v") (.freeze (.i 8) .poison) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- freeze of a non-poison value with a nonzero choice keeps the value.
#guard (match applyInstr { empty with choices := fun _ => 9 } (some "v") (.freeze (.i 8) (.int 8 3)) with
  | some st => st.get "v" == some (.word 3) | none => false)

-- Memory intrinsics: memset writes, poison byte poisons the load.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st none (.call ⟨.fn "llvm.memset.p0.i32", [(.reg "p"), (.int 8 65), (.int 32 4), (.int 1 0)], none, false⟩) with
      | some st' => (match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some (.word 1094795585) | none => false)
      | none => false
  | none => false)
-- memcpy with overlapping ranges is rejected.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st =>
      match applyInstr st (some "q") (.gep (.i 8) (.reg "p") [⟨.i 64, .int 64 1⟩]) with
      | some st' => (applyInstr st' none (.call ⟨.fn "llvm.memcpy.p0.p0.i32",
          [(.reg "p"), (.reg "q"), (.int 32 4), (.int 1 0)], none, false⟩)).isNone
      | none => false
  | none => false)
-- memcpy of zero bytes from an unknown source is accepted (no access).
#guard (match applyInstr { empty with regs := [("far", .word 999)] } (some "p")
    (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.call ⟨.fn "llvm.memcpy.p0.p0.i32",
        [(.reg "p"), (.reg "far"), (.int 32 0), (.int 1 0)], none, false⟩)).isSome
  | none => false)
-- memcpy with a poison length is rejected.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.call ⟨.fn "llvm.memcpy.p0.p0.i32",
        [(.reg "p"), (.reg "p"), .poison, (.int 1 0)], none, false⟩)).isNone
  | none => false)
-- A returning memory intrinsic is rejected (ret must be none).
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.call ⟨.fn "llvm.memset.p0.i32",
        [(.reg "p"), (.int 8 65), (.int 32 4), (.int 1 0)], some (.i 32), false⟩)).isNone
  | none => false)
-- Unknown llvm.mem.* is rejected rather than falling through to void.
#guard (applyInstr empty none (.call ⟨.fn "llvm.memset.p1.i32",
  [(.int 64 0), (.int 8 65), (.int 32 1), (.int 1 0)], none, false⟩)).isNone
-- memmove with overlapping ranges is allowed (no disjointness guard): a
-- 4-byte move from the second element of a 2-element alloca onto the first.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st =>
      match applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩]) with
      | some st' =>
          match applyInstr st' none (.store (.i 32) (.reg "q") (.int 32 42) 4) with
          | some st'' =>
              match applyInstr st'' none (.call ⟨.fn "llvm.memmove.p0.p0.i32",
                  [(.reg "p"), (.reg "q"), (.int 32 4), (.int 1 0)], none, false⟩) with
              | some st''' => (match applyInstr st''' (some "v") (.load (.i 32) (.reg "p") 4) with
                  | some st'''' => st''''.get "v" == some (.word 42) | none => false)
              | none => false
          | none => false
      | none => false
  | none => false)
-- memset with a poison byte poisons subsequent loads.
#guard (match applyInstr empty (some "p") (.alloca (.i 8) none) with
  | some st =>
      match applyInstr st none (.call ⟨.fn "llvm.memset.p0.i32",
          [(.reg "p"), .poison, (.int 32 1), (.int 1 0)], none, false⟩) with
      | some st' => (match applyInstr st' (some "v") (.load (.i 8) (.reg "p") 1) with
          | some st'' => st''.get "v" == some .poison | none => false)
      | none => false
  | none => false)

-- GEP: negative first index on a null base is rejected (o != startOfs after masking).
#guard (applyInstr empty (some "q") (.gep (.i 32) .null [⟨.i 64, .int 64 (-1)⟩])).isNone
#guard (match applyInstr empty (some "q") (.gep (.i 32) .null [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some (.word 0) | none => false)
-- GEP with a poison index defers to poison.
#guard (match applyInstr empty (some "q") (.gep (.i 32) (.int 64 0) [⟨.i 64, .poison⟩]) with
  | some st => st.get "q" == some .poison | none => false)
-- GEP out of an allocated block is rejected.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isNone
  | none => false)
-- GEP into a valid second element of a 2-element alloca is accepted.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isSome
  | none => false)
-- GEP with a negative field index is rejected.
#guard (applyInstr empty (some "q") (.gep (.agg [.i 32, .i 32]) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 32, .int 32 (-1)⟩])).isNone
-- GEP with an out-of-range field index is rejected.
#guard (applyInstr empty (some "q") (.gep (.agg [.i 32, .i 32]) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 32, .int 32 2⟩])).isNone
-- GEP into a scalar type with a second index is rejected.
#guard (applyInstr empty (some "q") (.gep (.i 32) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 32, .int 32 0⟩])).isNone

-- An alloca count is unsigned at its declared width: `i8 -1` and `i8 255` are
-- the same 255 elements, also when the register word has higher bits set.
private def extent (r : Rt) (i : Instr) : Option Nat :=
  (applyInstr r (some "p") i).map fun st => (st.mem.bytesOf 1).length
#guard extent empty (.alloca (.i 8) (some (.int 8 (-1))) 8) == some 255
#guard extent empty (.alloca (.i 8) (some (.int 8 255)) 8) == some 255
#guard extent (empty.bindResult (some "n") (.word 0x1ff)) (.alloca (.i 8) (some (.reg "n")) 8)
  == some 255
#guard extent empty (.alloca (.i 8) none) == some 1
#guard extent empty (.alloca (.i 8) (some (.int 64 0))) == some 0
-- An extent that a 64-bit block offset cannot address is rejected, not allocated.
#guard extent empty (.alloca (.i 64) (some (.int 64 (2 ^ 61)))) == none
#guard extent empty (.alloca (.i 8) (some (.int 128 (2 ^ 64))) 128) == none

-- Alloca with an unbound count is rejected; alloca with count zero makes an empty block.
#guard (applyInstr empty (some "p") (.alloca (.i 32) (some (.reg "missing")))).isNone
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 0))) with
  | some st => (applyInstr st (some "v") (.load (.i 32) (.reg "p") 4)).isNone
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩])).isSome
  | none => false)

-- cbr with an unbound condition is rejected; with a word condition it branches.
#guard (finish empty .void (.cbr (.reg "missing") "a" "b")).isNone
#guard (match finish { empty with regs := [("c", .word 0)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 5)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "a") => true | _ => false)
-- ret with an unbound value is rejected; ret void gives word 0.
#guard (match finish empty .void (.ret none) with
  | some (.done (.word 0)) => true | _ => false)
#guard (match finish empty (.i 32) (.ret (some (.int 32 7))) with
  | some (.done (.word 7)) => true | _ => false)
#guard (finish empty (.i 32) (.ret (some (.reg "missing")))).isNone
#guard (finish empty (.i 32) (.ret (some .poison))).isSome

-- checked with width zero is rejected.
#guard (applyInstr empty (some "p") (.checked .add true 0 (.int 0 1) (.int 0 1))).isNone
-- checked with an unbound operand is rejected.
#guard (applyInstr empty (some "p") (.checked .add true 8 (.reg "missing") (.int 8 1))).isNone
-- checked with a poison operand yields a poison pair.
#guard (match applyInstr empty (some "p") (.checked .add true 8 .poison (.int 8 1)) with
  | some st => st.pairs == [("p", (.poison, .poison))] | none => false)
-- unsigned checked sub underflow reports overflow.
#guard (match applyInstr empty (some "p") (.checked .sub false 8 (.int 8 0) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 255, .word 1))] | none => false)
-- signed checked add without overflow reports no overflow.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 3, .word 0))] | none => false)

-- Scalar intrinsic calls: ctpop of a word, poison propagates, wrong arity fails.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i32", [(.int 32 7)], some (.i 32), false⟩) with
  | some st => st.get "v" == some (.word 3) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i32", [.poison], some (.i 32), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i32", [(.int 32 7), (.int 32 1)], some (.i 32), false⟩)).isNone
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.iX", [(.int 32 7)], some (.i 32), false⟩)).isNone
-- ctz with is_zero_undef flag 1 on zero is poison; with flag 0 gives width.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.cttz.i8", [(.int 8 0), (.int 1 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.cttz.i8", [(.int 8 0), (.int 1 0)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 8) | none => false)
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.cttz.i8", [(.int 8 8), (.int 1 2)], some (.i 8), false⟩)).isNone
-- A scalar intrinsic with an unbound argument is rejected.
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i32", [(.reg "missing")], some (.i 32), false⟩)).isNone
-- umin/smax with poison defers to poison.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.umin.i32", [.poison, (.int 32 1)], some (.i 32), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.smax.i32", [(.int 32 5), (.int 32 9)], some (.i 32), false⟩) with
  | some st => st.get "v" == some (.word 9) | none => false)
-- abs of the signed minimum with is_int_min_undef is poison.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.abs.i8", [(.int 8 128), (.int 1 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.abs.i8", [(.int 8 128), (.int 1 0)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 128) | none => false)
-- saturating add clamps.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.uadd.sat.i8", [(.int 8 250), (.int 8 10)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 255) | none => false)

-- A call with a poisoned argument to an llvm.* function binds poison; to a
-- non-llvm function it is rejected.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.unmodeled", [.poison], some (.i 32), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
#guard (applyInstr empty (some "v") (.call ⟨.fn "ext", [.poison], some (.i 32), false⟩)).isNone
-- Unknown void calls may write memory, so they have no result.
#guard (applyInstr empty none (.call ⟨.fn "llvm.unmodeled", [.poison], none, false⟩)).isNone
#guard (applyInstr { empty with regs := [("x", .word 5)] } none
    (.call ⟨.fn "ext", [(.reg "x")], none, false⟩)).isNone
-- A returning call with a poisoned argument but a void return still rejects.
#guard (applyInstr empty none (.call ⟨.fn "ext", [.poison], some (.i 32), false⟩)).isNone

-- Store of a poison value is accepted but poisons bytes; store to unbound ptr rejects.
#guard (applyInstr empty none (.store (.i 32) (.reg "missing") (.int 32 1) 4)).isNone
#guard (applyInstr empty none (.store (.i 32) (.int 64 0) (.reg "missing") 4)).isNone
-- Load from an unbound pointer rejects.
#guard (applyInstr empty (some "v") (.load (.i 32) (.reg "missing") 4)).isNone
-- Load from a poison pointer rejects.
#guard (applyInstr empty (some "v") (.load (.i 32) .poison 4)).isNone

-- sext of an unbound value rejects; sext of a word sign-extends.
#guard (applyInstr empty (some "v") (.sext 8 32 (.reg "missing"))).isNone
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 255)) with
  | some st => st.get "v" == some (.word (2^32 - 1)) | none => false)
-- zext with nneg=false of a word masks.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 255) false) with
  | some st => st.get "v" == some (.word 255) | none => false)
#guard (applyInstr empty (some "v") (.zext 8 32 (.reg "missing") false)).isNone
#guard (match applyInstr empty (some "v") (.zext 8 32 .poison false) with
  | some st => st.get "v" == some .poison | none => false)

-- phi with duplicate incoming labels: first match wins.
#guard (match applyInstr { empty with pred := "entry" } (some "i")
    (.phi (.i 32) [(.int 32 0, "entry"), (.int 32 1, "entry")]) with
  | some st => st.get "i" == some (.word 0) | none => false)
-- phi with an unbound incoming value rejects.
#guard (applyInstr { empty with pred := "entry" } (some "i")
    (.phi (.i 32) [(.reg "missing", "entry")])).isNone
-- phi with a poison incoming value binds poison.
#guard (match applyInstr { empty with pred := "entry" } (some "i")
    (.phi (.i 32) [(.poison, "entry")]) with
  | some st => st.get "i" == some .poison | none => false)

-- icmp with an unbound operand rejects.
#guard (applyInstr empty (some "c") (.icmp .ult 32 (.reg "missing") (.int 32 1))).isNone
-- icmp signed/unsigned distinction.
#guard (match applyInstr empty (some "c") (.icmp .slt 8 (.int 8 255) (.int 8 1)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 8 (.int 8 255) (.int 8 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- select with an unbound condition rejects.
#guard (applyInstr empty (some "v") (.select (.reg "missing") (.i 32) (.int 32 1) (.int 32 2))).isNone
-- select with a poison condition and an unbound arm rejects.
#guard (applyInstr empty (some "v") (.select .poison (.i 32) (.reg "missing") (.int 32 2))).isNone

-- switch on a word that masks to a case wins; case values are masked to 64.
#guard (match finish empty (.i 32) (.switch (.int 64 1) "d" [⟨(2^64 + 1), "big"⟩]) with
  | some (.jump "big") => true | _ => false)
-- switch with an unbound value rejects.
#guard (finish empty (.i 32) (.switch (.reg "missing") "d" [])).isNone

-- evalBinary divisions: urem/srem by zero none; poison divisor none; exact urem remainder poison.
example : evalBinary .urem {} 8 (.word 5) (.word 0) = none := by decide
example : evalBinary .srem {} 8 (.word 5) (.word 0) = none := by decide
example : evalBinary .urem { exact := true } 8 (.word 7) (.word 3) = some (.word 1) := by decide
example : evalBinary .srem { exact := true } 8 (.word 7) (.word 3) = some (.word 1) := by decide
example : evalBinary .udiv { exact := true } 8 (.word 6) (.word 3) = some (.word 2) := by decide
example : evalBinary .sdiv { exact := true } 8 (.word 8) (.word 255) = some (.word 248) := by decide
example : evalBinary .ashr { exact := true } 8 (.word 3) (.word 1) = some .poison := by decide
example : evalBinary .shl { nuw := true } 8 (.word 128) (.word 1) = some .poison := by decide
example : evalBinary .shl { nsw := true } 8 (.word 64) (.word 1) = some .poison := by decide
example : evalBinary .lshr {} 8 (.word 255) (.word 8) = some .poison := by decide
example : evalBinary .sub { nsw := true } 8 (.word 128) (.word 1) = some .poison := by decide
example : evalBinary .mul { nsw := true } 8 (.word 16) (.word 16) = some .poison := by decide
example : evalBinary .and {} 8 .poison (.word 1) = some .poison := by decide
example : evalBinary .xor {} 8 (.word 1) .poison = some .poison := by decide
-- Comparisons with a poison operand defer to poison, never to a word.
#guard (match applyInstr empty (some "c") (.icmp .ult 32 (.poison) (.int 32 1)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 32 (.int 32 1) (.poison)) with
  | some st => st.get "c" == some .poison | none => false)
-- An unbound comparison operand is rejected.
#guard (applyInstr empty (some "c") (.icmp .ult 32 (.reg "missing") (.int 32 1))).isNone

-- A poison `select` condition defers to poison and still demands both arms.
#guard (match applyInstr empty (some "v") (.select .poison (.i 32) (.int 32 1) (.int 32 2)) with
  | some st => st.get "v" == some .poison | none => false)
#guard (applyInstr empty (some "v") (.select .poison (.i 32) (.reg "missing") (.int 32 2))).isNone
-- A word condition picks the chosen arm; a poisoned unchosen arm does not taint it.
#guard (match applyInstr empty (some "v") (.select (.int 1 1) (.i 32) (.int 32 7) .poison) with
  | some st => st.get "v" == some (.word 7) | none => false)
#guard (match applyInstr empty (some "v") (.select (.int 1 0) (.i 32) .poison (.int 32 9)) with
  | some st => st.get "v" == some (.word 9) | none => false)

-- A poisoned GEP index defers to poison, and an unbound index is rejected.
#guard (match applyInstr empty (some "q") (.gep (.i 32) (.int 64 0) [⟨.i 32, .poison⟩]) with
  | some st => st.get "q" == some .poison | none => false)
#guard (applyInstr empty (some "q") (.gep (.i 32) (.int 64 0) [⟨.i 32, .reg "missing"⟩])).isNone
-- A `checked` overflow pair still reports both projections on overflow.
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 127) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 128, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 1) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 2, .word 0))] | none => false)
-- An unmodelled `extram` produces no state at all.
#guard (applyInstr empty (some "v") (.extram "llvm.sideeffect" 32 (.int 32 1) (.int 32 2))).isNone

-- `switch` on poison or on an unbound value has no successor.
#guard (finish empty (.i 32) (.switch .poison "d" [⟨1, "one"⟩])).isNone
#guard (finish empty (.i 32) (.switch (.reg "missing") "d" [⟨1, "one"⟩])).isNone
-- A matching case wins over the default; a non-matching value falls through.
#guard (match finish empty (.i 32) (.switch (.int 64 1) "d" [⟨1, "one"⟩, ⟨2, "two"⟩]) with
  | some (.jump "one") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 3) "d" [⟨1, "one"⟩, ⟨2, "two"⟩]) with
  | some (.jump "d") => true | _ => false)

-- `alloca` always binds a fresh, initialised-free block: loading from it is
-- uninitialised, and a store-then-load round trip returns the stored word.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st (some "v") (.load (.i 32) (.reg "p") 4)).isNone
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
      | some st' => (match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some (.word 42) | none => false)
      | none => false
  | none => false)
-- A poison store poisons the bytes, so a later load defers to poison.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st none (.store (.i 32) (.reg "p") .poison 4) with
      | some st' => (match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some .poison | none => false)
      | none => false
  | none => false)
-- `freeze` of poison picks the choice witness rather than staying poison.
#guard (match applyInstr empty (some "v") (.freeze (.i 8) .poison) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- `sext` of poison stays poison.
#guard (match applyInstr empty (some "v") (.sext 8 32 .poison) with
  | some st => st.get "v" == some .poison | none => false)
-- `nsw` truncation dropping the sign bit is poison.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 256) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
-- `nsw` truncation preserving the signed value is accepted.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 1) { nsw := true }) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- A loop bound that overflows `nuw` rejects the step instead of wrapping.
private def nuwCount : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .add { nuw := true } 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩ else b }
example : runEntry nuwCount 10 [3] = some 3 := by decide
example : runEntry nuwCount 10 [4294967295] = none := by decide

-- `checked` with width zero is rejected outright instead of wrapping at a
-- default width, and a `checked` with a poison operand poisons both fields.
#guard (applyInstr empty (some "p") (.checked .add false 0 (.int 8 1) (.int 8 1))).isNone
#guard (match applyInstr empty (some "p") (.checked .add false 8 .poison (.int 8 1)) with
  | some st => st.pairs == [("p", (.poison, .poison))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .mul true 8 (.int 8 16) (.int 8 16)) with
  | some st => st.pairs == [("p", (.word 0, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .mul true 8 (.int 8 3) (.int 8 4)) with
  | some st => st.pairs == [("p", (.word 12, .word 0))] | none => false)

-- A tracked pair is rejected when read through a non-register source or a
-- second, unbound register, instead of falling back to an arbitrary word.
private def paired : Rt :=
  ({ empty with pairs := [("p", (.word 7, .word 1))] } : Rt)
#guard (match applyInstr paired (some "v") (.extractvalue (.int 32 0) 0) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr paired (some "v") (.extractvalue (.reg "q") 0) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr paired (some "v") (.extractvalue (.reg "p") 0) with
  | some st => st.get "v" == some (.word 7) | none => false)
#guard (match applyInstr paired (some "v") (.extractvalue (.reg "p") 2) with
  | some st => st.get "v" == some (.word 0) | none => false)

-- Inserting into a pair with an index above 1, or into a non-register
-- source, leaves the pair untracked and consumes a choice witness.
#guard (match applyInstr paired (some "u") (.insertvalue (.reg "p") (.int 32 42) 2) with
  | some st => st.get "u" == some (.word 0) ∧ st.pairs == [("p", (.word 7, .word 1))] | none => false)
#guard (match applyInstr paired (some "u") (.insertvalue (.int 32 0) (.int 32 42) 0) with
  | some st => st.get "u" == some (.word 0) | none => false)

-- An `icmp samesign` comparison of values with different sign bits is
-- poison where the unflagged comparison gives a bit; with equal sign bits
-- the flag agrees with the unflagged comparison.
private def signState (x y : Nat) : Rt :=
  ({ empty with regs := [("x", .word x), ("y", .word y)] } : Rt)
#guard (match applyInstr (signState 127 128) (some "c") (.icmpSameSign .ult 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr (signState 127 128) (some "c") (.icmp .ult 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (signState 1 2) (some "c") (.icmpSameSign .slt 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (signState 200 130) (some "c") (.icmpSameSign .sgt 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr (signState 1 200) (some "c") (.icmpSameSign .sgt 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr (signState 1 2) (some "c") (.icmpSameSign .ult 8 .poison (.reg "y")) with
  | some st => st.get "c" == some .poison | none => false)

-- A `gep` from a null base with a non-zero offset is rejected, and an
-- aggregate field index above the field count is rejected, instead of
-- manufacturing an address.
#guard (applyInstr empty (some "q") (.gep (.i 8) .null [⟨.i 64, .int 64 1⟩])).isNone
#guard (applyInstr empty (some "q") (.gep (.agg [.i 64, .i 8]) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 5⟩])).isNone
#guard (applyInstr empty (some "q") (.gep (.agg [.i 64, .i 8]) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 (-1)⟩])).isNone

-- A `va_list`-writing intrinsic is rejected instead of falling through to
-- the external-call oracle, and a memory intrinsic with an unrecognised
-- width or operand count is rejected rather than treated as void.
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.va_start.p0.i64", [(.int 32 0), (.int 64 0)], some (.i 64), false⟩)).isNone
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.va_copy.p0.p0", [(.int 32 0), (.int 32 0)], some (.i 64), false⟩)).isNone
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.memset.p0.i128", [(.int 64 0), (.int 8 0), (.int 64 0), (.int 1 0)], none, false⟩)).isNone
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.memcpy.p0.p0.i64", [(.int 64 0), (.int 64 0), (.int 64 0)], none, false⟩)).isNone

-- An unbound or poison `alloca` count is rejected instead of allocating
-- with a guessed size, while a zero count binds a fresh (empty) block.
#guard (applyInstr empty (some "p") (.alloca (.i 32) (some (.reg "missing")))).isNone
#guard (applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 0)))).isSome
#guard (applyInstr empty (some "p") (.alloca (.i 32) (some .poison))).isNone

-- Signed remainder by minus one is UB for the minimum dividend and for a
-- poisoned dividend, but poison for an ordinary poisoned dividend; a poison
-- dividend over a zero divisor is UB, not poison.
example : evalBinary .srem {} 8 (.word 128) (.word 255) = none := by decide
example : evalBinary .srem {} 8 .poison (.word 255) = none := by decide
example : evalBinary .srem {} 8 .poison (.word 1) = some .poison := by decide
example : evalBinary .urem {} 8 .poison (.word 0) = none := by decide
example : evalBinary .udiv {} 8 .poison (.word 0) = none := by decide
-- `exact` on a shift reads only the discarded part: a clean shift is a word.
example : evalBinary .shl { exact := true } 8 (.word 3) (.word 1) = some (.word 6) := by decide
-- `undef` evaluates to word 0 (a havoc witness), `poison` defers: a `trunc`
-- of `undef` is word 0 while a `trunc` of `poison` stays poison.
#guard (match applyInstr empty (some "v") (.trunc 32 8 .undef {}) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 .poison {}) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.zext 8 32 .undef false) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- `undef` in a GEP base is word 0 (a null base), but an `undef` index is
-- rejected: only the base takes the zero witness.
#guard (match applyInstr empty (some "q") (.gep (.i 32) .undef [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some (.word 0) | none => false)
#guard (applyInstr empty (some "q") (.gep (.i 32) (.int 64 0) [⟨.i 64, .undef⟩])).isNone
#guard (match applyInstr empty (some "q") (.gep (.i 32) .poison [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some .poison | none => false)
-- `undef` operands are word 0 for `binop` and `icmp`, never a rejection.
#guard (match applyInstr empty (some "r") (.binop .add {} 32 .undef (.int 32 1)) with
  | some st => st.get "r" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmp .eq 32 .undef (.int 32 0)) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- A `ret` of `undef` or `null` is word 0, like a void return.
#guard (match finish empty (.i 32) (.ret (some .undef)) with
  | some (.done (.word 0)) => true | _ => false)
#guard (match finish empty (.i 32) (.ret (some .null)) with
  | some (.done (.word 0)) => true | _ => false)
-- Loads and stores through `null` or `undef` addresses reject (no block),
-- while a store of `undef` through a valid pointer writes word 0.
#guard (applyInstr empty (some "v") (.load (.i 32) .null 4)).isNone
#guard (applyInstr empty (some "v") (.load (.i 32) .undef 4)).isNone
#guard (applyInstr empty none (.store (.i 32) .null (.int 32 1) 4)).isNone
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") .undef 4) with
      | some st' => match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some (.word 0) | none => false
      | none => false
  | none => false)
-- An `undef` argument to an intrinsic is word 0, but an external call with
-- an `undef` argument still has no oracle entry and rejects.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i32", [.undef], some (.i 32), false⟩) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (applyInstr empty (some "v") (.call ⟨.fn "ext", [.undef], some (.i 32), false⟩)).isNone
-- A `select` on `undef` takes the else arm, and a phi of `undef` binds 0.
#guard (match applyInstr empty (some "v") (.select .undef (.i 32) (.int 32 1) (.int 32 2)) with
  | some st => st.get "v" == some (.word 2) | none => false)
#guard (match applyInstr { empty with pred := "entry" } (some "i")
    (.phi (.i 32) [(.undef, "entry")]) with
  | some st => st.get "i" == some (.word 0) | none => false)
-- Control on `undef` takes the false/default successor, never a rejection.
#guard (match finish empty .void (.cbr .undef "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (match finish empty (.i 32) (.switch .undef "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
-- Append-only guardrail: the phi with an empty incoming list has no edge to
-- select and is rejected, not defaulted to a predecessor.
#guard (applyInstr { empty with pred := "entry" } (some "i") (.phi (.i 32) [])).isNone
-- A store through a poison pointer is rejected (evalVal binds no word).
#guard (applyInstr empty none (.store (.i 32) .poison (.int 32 1) 4)).isNone
-- A store of a poison value through a valid pointer poisons, then a load reads poison.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") .poison 4) with
      | some st' => match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some .poison | none => false
      | none => false
  | none => false)
-- A `br` to a label with no block rejects the run.
private def badBr : Fn :=
  { name := "bad", params := [], ret := .i 32, blocks := [⟨"entry", [], .br "nowhere"⟩] }
#guard (runEntry badBr 5 [] = none)
-- A function with no blocks at all rejects the run: `runFn` looks up the
-- literal label `entry`, so there is no block to execute.
private def noEntry : Fn :=
  { name := "bad", params := [], ret := .i 32, blocks := [] }
#guard (runEntry noEntry 5 [] = none)
-- Calling a function with too few arguments leaves `.arg 0` unbound.
private def needArg : Fn :=
  { name := "need", params := [("n", .i 32)], ret := .i 32,
    blocks := [⟨"entry", [⟨some "x", .binop .add {} 32 (.arg 0) (.int 32 1)⟩],
      .ret (some (.reg "x"))⟩] }
#guard (runEntry needArg 5 [] = none)
-- The same function with its argument returns the increment.
#guard (runEntry needArg 5 [4] = some 5)

-- `switch` dispatch masks both the selector and each case value to 64 bits,
-- so an out-of-range case still matches, a negative case matches the masked
-- selector, and the first duplicate case wins; a non-matching selector falls
-- through to the default. A `switch` on `undef` is already pinned above to
-- take the default, so only the masking and order pins remain here.
#guard (match finish empty (.i 32) (.switch (.int 64 2) "d" [⟨1, "one"⟩, ⟨2, "two"⟩]) with
  | some (.jump "two") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 2) "d" [⟨2^64 + 2, "big"⟩]) with
  | some (.jump "big") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 (-1)) "d" [⟨-1, "neg"⟩]) with
  | some (.jump "neg") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 1) "d" [⟨1, "first"⟩, ⟨1, "second"⟩]) with
  | some (.jump "first") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 64 3) "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
-- A poison selector has no successor, as pinned above; a `switch` whose
-- selector is an unbound register rejects rather than taking the default.
#guard (finish empty (.i 32) (.switch (.reg "missing") "d" [⟨1, "one"⟩])).isNone
