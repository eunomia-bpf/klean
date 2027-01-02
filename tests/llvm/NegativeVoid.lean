import Solver.Llvm.Semantics

/-! Negative soundness tests for void calls and address-space guards that the
main negative suites do not pin: `llvm.assume` with a false, poison or
missing condition is UB, an asm or indirect void call may write memory so it
never steps over, a `llvm.lifetime.end` forgets bytes like `start`, a
returning `llvm.mem.*` is rejected, and a pointer `icmp` `ne`/`eq` between
distinct blocks is decided by identity, not the order oracle. Each rejection
is a kernel computation paired with the untampered case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `llvm.assume` with a true condition steps over and changes nothing;
-- false, poison and a missing condition are UB.
#guard (match applyInstr { empty with regs := [("t", .word 1), ("x", .word 5)] } none
    (.call ⟨.fn "llvm.assume", [(.reg "t")], none, false⟩) with
  | some st => st.get "x" == some (.word 5) | none => false)
#guard (applyInstr { empty with regs := [("f", .word 0)] } none
    (.call ⟨.fn "llvm.assume", [(.reg "f")], none, false⟩)).isNone
#guard (applyInstr { empty with regs := [("bad", .poison)] } none
    (.call ⟨.fn "llvm.assume", [(.reg "bad")], none, false⟩)).isNone
#guard (applyInstr empty none
    (.call ⟨.fn "llvm.assume", [], none, false⟩)).isNone
#guard (applyInstr empty none
    (.call ⟨.fn "llvm.assume", [.poison], none, false⟩)).isNone
-- An `assume` with a wider word still reads only the low bit: 2 is false.
#guard (applyInstr empty none
    (.call ⟨.fn "llvm.assume", [(.int 32 2)], none, false⟩)).isNone
#guard (match applyInstr empty none
    (.call ⟨.fn "llvm.assume", [(.int 32 3)], none, false⟩) with
  | some st => st.get "v" == none | none => false)

-- A void asm call or indirect call may write memory: never a step.
#guard (applyInstr { empty with regs := [("p", .word 0)] } none
    (.call ⟨.asm "incl (%0)" true, [(.reg "p")], none, false⟩)).isNone
#guard (applyInstr { empty with regs := [("p", .word 0)] } none
    (.call ⟨.indirect (.reg "p"), [], none, false⟩)).isNone

-- `lifetime.end` forgets bytes like `lifetime.start`: a later load rejects.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
    | some st' => match applyInstr st' none
        (.call ⟨.fn "llvm.lifetime.end.p0", [(.int 32 4), (.reg "p")], some (.i 1), false⟩) with
      | some st'' => (applyInstr st'' (some "v") (.load (.i 32) (.reg "p") 4)).isNone
      | none => false
    | none => false
  | none => false)
-- A lifetime marker with a poison pointer rejects.
#guard (applyInstr empty none
    (.call ⟨.fn "llvm.lifetime.start.p0", [(.int 32 4), .poison], some (.i 1), false⟩)).isNone
-- A returning `llvm.mem.*` is rejected: memory intrinsics have no return.
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.memset.p0.i32",
    [(.int 64 0), (.int 8 0), (.int 32 0), (.int 1 0)], some (.i 32), false⟩)).isNone

-- Pointer `eq`/`ne` use packed identity: distinct blocks are never equal,
-- regardless of the order oracle.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st (some "q") (.alloca (.i 32) none) with
    | some st' => match applyInstr st' (some "c") (.icmp .ne .ptr (.reg "p") (.reg "q")) with
      | some st'' => st''.get "c" == some (.word 1) | none => false
    | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st (some "c") (.icmp .ne .ptr (.reg "p") (.reg "p")) with
    | some st' => st'.get "c" == some (.word 0) | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st (some "q") (.alloca (.i 32) none) with
    | some st' => match applyInstr { st' with ptrOrder := fun _ _ _ => true }
        (some "c") (.icmp .eq .ptr (.reg "p") (.reg "q")) with
      | some st'' => st''.get "c" == some (.word 0) | none => false
    | none => false
  | none => false)

-- A signed checked `mul` of `64 * 2` reports overflow, while the unsigned
-- form does not; a checked `add` of the signed minimum and `-1` overflows.
#guard (match applyInstr empty (some "p") (.checked .mul true 8 (.int 8 64) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 128, .word 1))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .mul false 8 (.int 8 64) (.int 8 2)) with
  | some st => st.pairs == [("p", (.word 128, .word 0))] | none => false)
#guard (match applyInstr empty (some "p") (.checked .add true 8 (.int 8 128) (.int 8 255)) with
  | some st => st.pairs == [("p", (.word 127, .word 1))] | none => false)

-- Inserting a poison value into a tracked pair poisons that field and keeps
-- the other; inserting into a pair with an unbound inserted value rejects.
private def paired : Rt :=
  ({ empty with pairs := [("p", (.word 7, .word 1))] } : Rt)
#guard (match applyInstr paired (some "u") (.insertvalue (.reg "p") .poison 0) with
  | some st => st.project (.reg "u") 0 == some .poison &&
      st.project (.reg "u") 1 == some (.word 1) | none => false)
#guard (applyInstr paired (some "u") (.insertvalue (.reg "p") (.reg "missing") 0)).isNone

-- A `bswap` of width 16 is accepted (divisible by 16); width 8 is rejected
-- before any byte reversal could be guessed.
#guard (match applyInstr empty (some "v") (.call ⟨.fn "llvm.bswap.i16",
    [(.int 16 513)], some (.i 16), false⟩) with
  | some st => st.get "v" == some (.word 258) | none => false)
#guard (applyInstr empty (some "v") (.call ⟨.fn "llvm.bswap.i8",
  [(.int 8 1)], some (.i 8), false⟩)).isNone
