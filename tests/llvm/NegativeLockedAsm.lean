import Solver.Llvm.Semantics

/-! Negative soundness tests for locked inline assembly (`lock` prefix):
the `asmRet` oracle is keyed by the exact template text, so a locked
instruction answers only when the text matches byte for byte. Dropping
the `lock`, changing the mnemonic, the operand slot, the case, or the
surrounding whitespace, or poisoning an argument, must reject instead
of reusing the oracle entry for the untampered template. Each rejection
is paired with the exact template, which binds. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

private def incOracle : Rt :=
  { empty with asmRet := fun t _ => if t == "lock incq $0" then some 42 else none }

-- The exact locked template binds through the asm oracle.
#guard (match applyInstr incOracle (some "v")
    (.call ⟨.asm "lock incq $0" true, [], some (.i 32), false⟩) with
  | some st => st.get "v" == some (.word 42) | none => false)
-- The same text binds with or without the sideeffect flag: the oracle
-- lookup keys on the text alone.
#guard (match applyInstr incOracle (some "v")
    (.call ⟨.asm "lock incq $0" false, [], some (.i 32), false⟩) with
  | some st => st.get "v" == some (.word 42) | none => false)
-- Dropping the `lock` prefix, or changing the mnemonic, does not reuse
-- the entry for the locked template.
#guard (applyInstr incOracle (some "v")
    (.call ⟨.asm "incq $0" true, [], some (.i 32), false⟩)).isNone
#guard (applyInstr incOracle (some "v")
    (.call ⟨.asm "lock decq $0" true, [], some (.i 32), false⟩)).isNone
#guard (applyInstr incOracle (some "v")
    (.call ⟨.asm "lock incq $1" true, [], some (.i 32), false⟩)).isNone
-- Case and trailing whitespace are part of the key.
#guard (applyInstr incOracle (some "v")
    (.call ⟨.asm "LOCK INCQ $0" true, [], some (.i 32), false⟩)).isNone
#guard (applyInstr incOracle (some "v")
    (.call ⟨.asm "lock incq $0 " true, [], some (.i 32), false⟩)).isNone
#guard (applyInstr incOracle (some "v")
    (.call ⟨.asm " lock incq $0" true, [], some (.i 32), false⟩)).isNone
-- The default oracle answers no locked template at all.
#guard (applyInstr empty (some "v")
    (.call ⟨.asm "lock incq $0" true, [], some (.i 32), false⟩)).isNone
-- A poisoned or unbound argument rejects before the oracle is read.
#guard (applyInstr incOracle (some "v")
    (.call ⟨.asm "lock incq $0" true, [.poison], some (.i 32), false⟩)).isNone
#guard (applyInstr incOracle (some "v")
    (.call ⟨.asm "lock incq $0" true, [(.reg "missing")], some (.i 32), false⟩)).isNone

private def cmpxchgOracle : Rt :=
  { empty with asmRet := fun t _ => if t == "lock cmpxchgq $3, $1" then some 7 else none }

-- The exact locked compare-exchange binds; a different second operand,
-- a dropped `lock`, or a different width suffix does not.
#guard (match applyInstr cmpxchgOracle (some "v")
    (.call ⟨.asm "lock cmpxchgq $3, $1" true, [], some (.i 64), false⟩) with
  | some st => st.get "v" == some (.word 7) | none => false)
#guard (applyInstr cmpxchgOracle (some "v")
    (.call ⟨.asm "lock cmpxchgq $3, $2" true, [], some (.i 64), false⟩)).isNone
#guard (applyInstr cmpxchgOracle (some "v")
    (.call ⟨.asm "cmpxchgq $3, $1" true, [], some (.i 64), false⟩)).isNone
#guard (applyInstr cmpxchgOracle (some "v")
    (.call ⟨.asm "lock cmpxchgw $3, $1" true, [], some (.i 64), false⟩)).isNone
#guard (applyInstr cmpxchgOracle (some "v")
    (.call ⟨.asm "lock cmpxchgq $3, $1" true, [.poison], some (.i 64), false⟩)).isNone

-- A locked call in a chain leaves earlier memory alone, and the same
-- chain with the `lock` dropped rejects outright.
#guard (match applyInstr incOracle (some "p") (.alloca (.i 8) none) with
  | some st => match applyInstr st none (.store (.i 8) (.reg "p") (.int 8 7) 1) with
      | some st' => match applyInstr st' (some "v")
            (.call ⟨.asm "lock incq $0" true, [], some (.i 32), false⟩) with
          | some st'' => st''.get "v" == some (.word 42) &&
              (match applyInstr st'' (some "w") (.load (.i 8) (.reg "p") 1) with
               | some st''' => st'''.get "w" == some (.word 7) | none => false)
          | none => false
      | none => false
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 8) none) with
  | some st => match applyInstr st none (.store (.i 8) (.reg "p") (.int 8 7) 1) with
      | some st' => (applyInstr st' (some "v")
            (.call ⟨.asm "incq $0" true, [], some (.i 32), false⟩)).isNone
      | none => false
  | none => false)
