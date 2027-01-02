import Solver.Llvm.Semantics

/-! Negative soundness tests for operand kinds, pointer comparisons, checked
overflow signedness, truncations and scalar intrinsics that the main negative
suites do not pin: a pointer `icmp` with distinct blocks defers to the order
oracle, signed and unsigned checked overflow differ only in the flag, a
`nuw`/`nsw` truncation drops only what its flag promises, and a scalar
intrinsic with a mismatched overload width or arity is rejected. Each
rejection is a kernel computation paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A pointer `icmp` between two distinct blocks is decided by the order
-- oracle, not by the packed addresses: the default oracle says false,
-- a true oracle says true. The same block compares equal / not less.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st (some "q") (.alloca (.i 32) none) with
    | some st' => match applyInstr st' (some "c") (.icmp .ult .ptr (.reg "p") (.reg "q")) with
      | some st'' => st''.get "c" == some (.word 0) | none => false
    | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st (some "q") (.alloca (.i 32) none) with
    | some st' => match applyInstr { st' with ptrOrder := fun _ _ _ => true }
        (some "c") (.icmp .ult .ptr (.reg "p") (.reg "q")) with
      | some st'' => st''.get "c" == some (.word 1) | none => false
    | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st (some "c") (.icmp .eq .ptr (.reg "p") (.reg "p")) with
    | some st' => st'.get "c" == some (.word 1) | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st (some "c") (.icmp .ult .ptr (.reg "p") (.reg "p")) with
    | some st' => st'.get "c" == some (.word 0) | none => false
  | none => false)
-- A poison pointer comparison defers to poison, never to the oracle.
#guard (match applyInstr empty (some "c") (.icmp .ult .ptr .poison (.int 64 0)) with
  | some st => st.get "c" == some .poison | none => false)

-- Signedness decides the flag, not the wrapped value: `64 * 2` wraps to
-- 128 in both, but only the signed form overflows; `1 - 2` wraps to 255
-- in both, but only the unsigned form underflows.
#guard (match applyInstr empty (some "p") (.checked .mul true 8 (.int 8 64) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 128, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .mul false 8 (.int 8 64) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 128, .word 0))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .sub true 8 (.int 8 1) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 255, .word 0))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .sub false 8 (.int 8 1) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 255, .word 1))] | none => false)
-- A signed subtraction from the minimum by one stays in range.
#guard (match applyInstr empty (some "p") (.checked .sub true 8 (.int 8 128) (.int 8 1)) with
  | some st => st.pairs == [("p", (.word 127, .word 1))] | none => false)
-- A checked pair of width zero is rejected outright.
#guard (applyInstr empty (some "p") (.checked .add true 0 (.int 0 1) (.int 0 1))).isNone

-- `nsw` truncation keeps a value whose signed reading survives (127) and
-- rejects one whose sign bit would flip (255); `nuw` rejects a discarded
-- high bit (256); a flag-free truncation masks.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 127) { nsw := true }) with
  | some st => st.get "v" == some (.word 127) | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 255) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 256) { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 128) {}) with
  | some st => st.get "v" == some (.word 128) | none => false)
-- A `zext` masks the source width first: 300 reads back as 44.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 300) false) with
  | some st => st.get "v" == some (.word 44) | none => false)

-- `freeze` masks to the frozen width, and a poison freeze takes the
-- replay choice instead of staying poison.
#guard (match applyInstr empty (some "v") (.freeze (.i 8) (.int 8 300)) with
  | some st => st.get "v" == some (.word 44) | none => false)
#guard (match applyInstr { empty with choices := fun _ => 7 } (some "v")
    (.freeze (.i 8) .poison) with
  | some st => st.get "v" == some (.word 7) | none => false)

-- A `select` reads only the chosen arm: an unbound or poison unchosen arm
-- does not taint the result, and the condition is read at width one, so
-- the literal `2` selects the false arm.
#guard (match applyInstr empty (some "v") (.select (.int 1 0) (.i 32) (.reg "missing") (.int 32 9)) with
  | some st => st.get "v" == some (.word 9) | none => false)
#guard (match applyInstr empty (some "v") (.select (.int 1 1) (.i 32) (.int 32 7) (.reg "missing")) with
  | some st => st.get "v" == some (.word 7) | none => false)
#guard (match applyInstr empty (some "v") (.select (.int 1 0) (.i 32) .poison (.int 32 9)) with
  | some st => st.get "v" == some (.word 9) | none => false)
#guard (match applyInstr empty (some "v") (.select (.int 1 2) (.i 32) (.int 32 7) (.int 32 9)) with
  | some st => st.get "v" == some (.word 9) | none => false)

-- Scalar intrinsics evaluate at the overload width in the name and reject
-- a wrong arity or a zero width; extrema are signed or unsigned by name.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i8",
    [(.int 32 255)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 8) | none => false)
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i8",
  [(.int 32 1), (.int 32 2)], some (.i 8), false⟩)).isNone
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.ctpop.i0",
  [(.int 32 1)], some (.i 0), false⟩)).isNone
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.smin.i8",
    [(.int 8 200), (.int 8 100)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 200) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.umin.i8",
    [(.int 8 200), (.int 8 100)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 100) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.smax.i8",
    [(.int 8 200), (.int 8 100)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 100) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.fshr.i8",
    [(.int 8 1), (.int 8 128), (.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 192) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.bitreverse.i8",
    [(.int 8 1)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 128) | none => false)
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.abs.i8",
    [(.int 8 200), (.int 1 0)], some (.i 8), false⟩) with
  | some st => st.get "v" == some (.word 56) | none => false)

-- A negative `gep` index into an allocated block is rejected, and a
-- `lifetime.start` forgets the bytes it marked so a later load rejects.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (applyInstr st (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 (-1)⟩])).isNone | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
    | some st' => match applyInstr st' none
        (.call ⟨.fn "llvm.lifetime.start.p0", [(.int 32 4), (.reg "p")], some (.i 1), false⟩) with
      | some st'' => (applyInstr st'' (some "v") (.load (.i 32) (.reg "p") 4)).isNone
      | none => false
    | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.call ⟨.fn "llvm.memcpy.p0.p0.i32",
      [(.reg "p"), (.reg "p"), (.int 32 4), .poison], none, false⟩)).isNone | none => false)

-- `exact` shifts with no discarded part give a word; a disjoint `and`
-- of disjoint operands is zero, a disjoint `or` unions them.
example : evalBinary .shl { exact := true } 8 (.word 4) (.word 1) = some (.word 8) := by decide
example : evalBinary .lshr { exact := true } 8 (.word 8) (.word 1) = some (.word 4) := by decide
example : evalBinary .and { disjoint := true } 8 (.word 3) (.word 4) = some (.word 0) := by decide
example : evalBinary .or { disjoint := true } 8 (.word 3) (.word 4) = some (.word 7) := by decide
example : evalBinary .and {} 8 (.word 3) (.word 1) = some (.word 1) := by decide
example : evalBinary .ashr { exact := true } 8 (.word 254) (.word 1) = some (.word 255) := by decide
example : evalBinary .ashr { exact := true } 8 (.word 255) (.word 1) = some .poison := by decide

-- A counting loop needs exactly four visits for `n = 3`; one fuel less
-- rejects, and a `uge` guard runs the body on the first visit.
private def count : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, inline := false, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry count 9 [3] = some 3 := by decide
example : runEntry count 8 [3] = none := by decide
private def geLoop : Fn :=
  { count with blocks := count.blocks.map fun b => if b.label = "head" then
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .uge 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩ else b }
example : runEntry geLoop 10 [3] = some 0 := by decide
-- Extra arguments beyond the parameter list are ignored.
private def needArg : Fn :=
  { name := "need", params := [("n", .i 32)], ret := .i 32,
    blocks := [⟨"entry", [⟨some "x", .binop .add {} 32 (.arg 0) (.int 32 1)⟩],
      .ret (some (.reg "x"))⟩] }
example : runEntry needArg 5 [4, 99] = some 5 := by decide
