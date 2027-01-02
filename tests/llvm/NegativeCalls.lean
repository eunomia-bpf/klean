import Solver.Llvm.Semantics

/-! Negative soundness tests for void-call admission, call oracles and
result binding that the main negative suites do not pin: a void call is
stepped over only when `skipsVoid` admits it, and then it changes nothing
(a memory write before it stays visible); a returning call with no oracle
entry, an unbound argument or a poisoned argument to an external callee
rejects; and an `asm` or indirect call never reaches the word oracle.

Each rejection is a kernel computation paired with the untampered case
that the same guard accepts, so a relaxation of `skipsVoid`, the oracle
lookup or the `ret.isNone` split breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `llvm.assume` steps only on a true word: 1 steps, 0 and a poison
-- condition reject, and a second argument rejects the one-word shape.
#guard (applyInstr empty none (.call ⟨.fn "llvm.assume", [(.int 1 1)], none, false⟩)).isSome
#guard (applyInstr empty none (.call ⟨.fn "llvm.assume", [(.int 1 0)], none, false⟩)).isNone
#guard (applyInstr empty none (.call ⟨.fn "llvm.assume", [.poison], none, false⟩)).isNone
#guard (applyInstr empty none (.call ⟨.fn "llvm.assume", [(.int 1 1), (.int 1 1)], none, false⟩)).isNone
-- `llvm.dbg.*` and the alias-scope declaration step, but a near-miss name
-- that only shares the prefix does not: `llvm.dbgx` is unknown.
#guard (applyInstr empty none (.call ⟨.fn "llvm.dbg.value", [(.int 32 0)], none, false⟩)).isSome
#guard (applyInstr empty none (.call ⟨.fn "llvm.experimental.noalias.scope.decl", [], none, false⟩)).isSome
#guard (applyInstr empty none (.call ⟨.fn "llvm.dbgx.value", [], none, false⟩)).isNone
-- `llvm.va_end` steps; a shorter `llvm.va` name is not the prefix and rejects.
#guard (applyInstr empty none (.call ⟨.fn "llvm.va_end.p0", [(.int 32 0)], none, false⟩)).isSome
#guard (applyInstr empty none (.call ⟨.fn "llvm.va.p0", [(.int 32 0)], none, false⟩)).isNone
-- A void call to an ordinary callee, an asm block or an indirect target
-- rejects even with no arguments to evaluate.
#guard (applyInstr empty none (.call ⟨.fn "update", [], none, false⟩)).isNone
#guard (applyInstr empty none (.call ⟨.asm "" true, [], none, false⟩)).isNone
#guard (applyInstr empty none (.call ⟨.indirect (.reg "fp"), [], none, false⟩)).isNone
-- An admitted void call changes nothing: a stored byte is still there.
#guard (match applyInstr empty (some "p") (.alloca (.i 8) none) with
  | some st => match applyInstr st none (.store (.i 8) (.reg "p") (.int 8 7) 1) with
      | some st' => match applyInstr st' none
            (.call ⟨.fn "llvm.dbg.value", [], none, false⟩) with
          | some st'' => match applyInstr st'' (some "v") (.load (.i 8) (.reg "p") 1) with
              | some st''' => st'''.get "v" == some (.word 7) | none => false
          | none => false
      | none => false
  | none => false)

-- A returning call with no oracle entry rejects; supplying the oracle
-- entry makes the same call bind the word.
#guard (applyInstr empty (some "v") (.call ⟨.fn "ext", [(.int 32 1)], some (.i 32), false⟩)).isNone
#guard (match applyInstr { empty with callRet := fun _ _ => some 42 } (some "v")
    (.call ⟨.fn "ext", [(.int 32 1)], some (.i 32), false⟩) with
  | some st => st.get "v" == some (.word 42) | none => false)
-- An `asm` call uses the asm oracle, not the named-callee oracle: a
-- `callRet` entry alone does not supply its result.
#guard (applyInstr { empty with callRet := fun _ _ => some 42 } (some "v")
    (.call ⟨.asm "nop" false, [], some (.i 32), false⟩)).isNone
#guard (match applyInstr { empty with asmRet := fun _ _ => some 9 } (some "v")
    (.call ⟨.asm "nop" false, [], some (.i 32), false⟩) with
  | some st => st.get "v" == some (.word 9) | none => false)
-- An indirect call has no oracle at all, even when both oracles answer.
#guard (applyInstr { { empty with callRet := fun _ _ => some 42 }
                      with asmRet := fun _ _ => some 9 } (some "v")
    (.call ⟨.indirect (.reg "fp"), [], some (.i 32), false⟩)).isNone
-- An unbound argument rejects before any oracle is consulted.
#guard (applyInstr { empty with callRet := fun _ _ => some 42 } (some "v")
    (.call ⟨.fn "ext", [(.reg "missing")], some (.i 32), false⟩)).isNone
-- A poisoned argument to an external callee rejects, while the same
-- argument to an `llvm.*` callee binds poison instead of rejecting.
#guard (applyInstr { empty with callRet := fun _ _ => some 42 } (some "v")
    (.call ⟨.fn "ext", [.poison], some (.i 32), false⟩)).isNone
#guard (match applyInstr empty (some "v")
    (.call ⟨.fn "llvm.unmodeled", [.poison], some (.i 32), false⟩) with
  | some st => st.get "v" == some .poison | none => false)
-- A poisoned argument to an asm call rejects too: the asm oracle takes
-- words only, so the call cannot be answered.
#guard (applyInstr { empty with asmRet := fun _ _ => some 9 } (some "v")
    (.call ⟨.asm "nop" false, [.poison], some (.i 32), false⟩)).isNone

-- A `memcpy` with a nonzero length needs both pointers: a poison source
-- rejects, and a poison destination rejects, instead of copying nothing.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.call ⟨.fn "llvm.memcpy.p0.p0.i32",
      [(.reg "p"), .poison, (.int 32 4), (.int 1 0)], none, false⟩)).isNone
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.call ⟨.fn "llvm.memcpy.p0.p0.i32",
      [.poison, (.reg "p"), (.int 32 4), (.int 1 0)], none, false⟩)).isNone
  | none => false)
-- A `memset` with a poison volatile flag rejects: the flag must be a
-- defined word before any byte is written.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.call ⟨.fn "llvm.memset.p0.i32",
      [(.reg "p"), (.int 8 65), (.int 32 4), .poison], none, false⟩)).isNone
  | none => false)
-- A memory intrinsic that returns a word is not a void call: the
-- `ret.isNone` guard rejects it instead of treating it as a step.
#guard (applyInstr empty none (.call ⟨.fn "llvm.memset.p0.i32",
    [(.int 64 0), (.int 8 0), (.int 64 0), (.int 1 0)], some (.i 32), false⟩)).isNone
-- A `lifetime.end` marker with no argument has no object to forget, so
-- it rejects rather than stepping over.
#guard (applyInstr empty none (.call ⟨.fn "llvm.lifetime.end.p0", [], some (.i 1), false⟩)).isNone

-- `freeze` of a concrete value keeps it (masked to the width), and the
-- choice witness is consumed only for poison, so a following freeze of
-- poison still reads the first choice.
#guard (match applyInstr empty (some "v") (.freeze (.i 8) (.int 8 7)) with
  | some st => st.get "v" == some (.word 7) ∧ st.cursor = 1 | none => false)
#guard (match applyInstr { empty with choices := fun _ => 5 } (some "v")
    (.freeze (.i 8) .poison) with
  | some st => st.get "v" == some (.word 5) ∧ st.cursor = 1 | none => false)
#guard (applyInstr empty (some "v") (.freeze (.i 8) (.reg "missing"))).isNone
