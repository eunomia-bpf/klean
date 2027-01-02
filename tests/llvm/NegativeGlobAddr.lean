import Solver.Llvm.Semantics

/-! Negative soundness tests for `Val.globAddr`, the integer address of a
global the other negative suites do not pin: a `ptrtoint (ptr @g to i64)`
reads as a word only when the state's address for `g` is a flat word below
`2 ^ 64`. The default oracle names a block-tagged allocation, so the
address has no integer value and every read rejects — arithmetic, `icmp`,
control, returns and memory — where the pointer form `.glob` keeps the
tagged word and continues. A concrete oracle below `2 ^ 64` answers, at
the boundary `2 ^ 64 - 1` included, and a narrow read does not rescue a
tagged address. Each rejection is paired with the untampered case, so a
change that truncates the tag to its offset, or that routes the address
through the pointer form, breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The default oracle names a block-tagged allocation: the pointer form
-- keeps the tagged word, but the address form has no integer value.
#guard (evalScalar empty 64 (.glob "g")) == some (.word (symbolicGlobal "g"))
#guard (evalScalar empty 64 (.globAddr "g")).isNone
-- A flat oracle answers at any width, including the `2 ^ 64 - 1` boundary.
#guard (evalScalar { empty with globalAddr := fun _ => 64 } 64 (.globAddr "g"))
  == some (.word 64)
#guard (evalScalar { empty with globalAddr := fun _ => 2 ^ 64 - 1 } 64 (.globAddr "g"))
  == some (.word (2 ^ 64 - 1))
-- At `2 ^ 64` and above there is no flat word: the tag is never dropped
-- to its offset, however small the offset is.
#guard (evalScalar { empty with globalAddr := fun _ => 2 ^ 64 } 64 (.globAddr "g")).isNone
#guard (evalScalar { empty with globalAddr := fun _ => 2 ^ 64 + 64 } 64 (.globAddr "g")).isNone
#guard (evalScalar { empty with globalAddr := fun _ => ptrOf 1 0 } 64 (.globAddr "g")).isNone
#guard (evalScalar { empty with globalAddr := fun _ => ptrOf 2 7 } 64 (.globAddr "g")).isNone
-- A block-0 address is flat: `ptrOf 0 42` is word 42, so it answers.
#guard (evalScalar { empty with globalAddr := fun _ => ptrOf 0 42 } 64 (.globAddr "g"))
  == some (.word 42)
-- A narrow read does not rescue a tagged address: the refusal is the
-- tag, not the width.
#guard (evalScalar { empty with globalAddr := fun _ => ptrOf 1 0 } 32 (.globAddr "g")).isNone

-- Arithmetic on a tagged address rejects; a concrete address binds.
#guard (applyInstr empty (some "v")
  (.binop .add {} 64 (.int 64 5) (.globAddr "g"))).isNone
#guard (match applyInstr { empty with globalAddr := fun _ => 64 } (some "v")
    (.binop .add {} 64 (.int 64 5) (.globAddr "g")) with
  | some st => st.get "v" == some (.word 69) | none => false)
-- The pointer form masks to its offset in 64-bit arithmetic instead:
-- the same addition binds word 5, so the rejection above is the
-- address form, not the addition.
#guard (match applyInstr empty (some "v")
    (.binop .add {} 64 (.int 64 5) (.glob "g")) with
  | some st => st.get "v" == some (.word 5) | none => false)

-- `icmp` on a tagged address rejects even against itself; distinct flat
-- addresses compare by word.
#guard (applyInstr empty (some "c")
  (.icmp .eq 64 (.globAddr "g") (.globAddr "g"))).isNone
#guard (match applyInstr { empty with globalAddr := fun n => if n = "g" then 64 else 128 }
    (some "c") (.icmp .ult 64 (.globAddr "g") (.globAddr "h")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr { empty with globalAddr := fun n => if n = "g" then 128 else 64 }
    (some "c") (.icmp .ult 64 (.globAddr "g") (.globAddr "h")) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- Control reads the address as a word: a tagged address has no
-- successor, while a concrete one branches and dispatches by value.
#guard (controlWord empty 64 (.globAddr "g")).isNone
#guard (finish empty (.i 32) (.switch (.globAddr "g") "d" [⟨0, "zero"⟩])).isNone
#guard (match finish { empty with globalAddr := fun _ => 1 } (.i 32)
    (.switch (.globAddr "g") "d" [⟨1, "one"⟩]) with
  | some (.jump "one") => true | _ => false)
#guard (finish empty .void (.cbr (.globAddr "g") "a" "b")).isNone
#guard (match finish { empty with globalAddr := fun _ => 1 } .void
    (.cbr (.globAddr "g") "a" "b") with
  | some (.jump "a") => true | _ => false)
#guard (match finish { empty with globalAddr := fun _ => 2 } .void
    (.cbr (.globAddr "g") "a" "b") with
  | some (.jump "b") => true | _ => false)

-- A tagged address is not a return value: the function rejects end to
-- end, while a concrete oracle returns the word.
private def retG : Fn :=
  { name := "retG", params := [], ret := .i 64,
    blocks := [⟨"entry", [], .ret (some (.globAddr "g"))⟩] }
example : runEntry retG 2 [] = none := by decide
example : runEntry retG 2 [] ({ mem := Mem.empty, globalAddr := fun _ => 42 } : Rt)
    = some 42 := by decide

-- Memory reads through a tagged address reject: the pointer form loads
-- through the allocation the oracle names, the address form does not.
#guard (applyInstr empty (some "v") (.load (.i 64) (.globAddr "g") 8)).isNone
#guard (applyInstr empty none (.store (.i 64) (.globAddr "g") (.int 64 1) 8)).isNone
#guard (match applyInstr empty (some "p") (.alloca (.i 64) none) with
  | some st => (applyInstr { st with globalAddr := fun _ => ptrOf 1 0 } (some "v")
      (.load (.i 64) (.globAddr "g") 8)).isNone
  | none => false)
-- The untampered pointer form stores and loads through the same block.
#guard (match applyInstr empty (some "p") (.alloca (.i 64) none) with
  | some st => (match applyInstr { st with globalAddr := fun _ => ptrOf 1 0 } none
        (.store (.i 64) (.glob "g") (.int 64 42) 8) with
      | some st' => (match applyInstr st' (some "v") (.load (.i 64) (.glob "g") 8) with
          | some st'' => st''.get "v" == some (.word 42) | none => false)
      | none => false)
  | none => false)
