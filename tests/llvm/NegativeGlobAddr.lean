import Solver.Llvm.Semantics

/-! Negative soundness tests for the `globAddr` operand (`ptrtoint (ptr @name
to i64)`) that no other suite pins: a global address is an integer only
when the state's address oracle names a flat word below `2 ^ 64`. The
default oracle tags every global, so a `globAddr` used as a word, a
pointer, a memory base, a branch selector, a phi incoming, or a return
value rejects instead of reading the packed tag as an address. With a
concrete address the same operand behaves exactly like that word — and
at or above `2 ^ 64` it rejects again, at every width. Each rejection is
paired with the untampered concrete case. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The default oracle tags the global, so the address operand has no
-- integer value at all: `evalScalar` itself rejects.
example : evalScalar empty 64 (.globAddr "g") = none := by decide
-- A concrete address below `2 ^ 64` reads as that word; the boundary
-- word and anything above it reject, matching `evalPtrtoint`.
example : evalScalar { empty with globalAddr := fun _ => 64 } 64 (.globAddr "g")
    = some (.word 64) := by decide
example : evalScalar { empty with globalAddr := fun _ => 2 ^ 64 - 1 } 64 (.globAddr "g")
    = some (.word (2 ^ 64 - 1)) := by decide
example : evalScalar { empty with globalAddr := fun _ => 2 ^ 64 } 64 (.globAddr "g")
    = none := by decide
example : evalScalar { empty with globalAddr := fun _ => 2 ^ 64 + 7 } 32 (.globAddr "g")
    = none := by decide

-- Arithmetic on a tagged address rejects; with a concrete address it
-- adds that word, and the boundary address rejects again.
#guard (applyInstr empty (some "v") (.binop .add {} 64 (.globAddr "g") (.int 64 1))).isNone
#guard (match applyInstr { empty with globalAddr := fun _ => 64 } (some "v")
    (.binop .add {} 64 (.globAddr "g") (.int 64 1)) with
  | some st => st.get "v" == some (.word 65) | none => false)
#guard (applyInstr { empty with globalAddr := fun _ => 2 ^ 64 } (some "v")
    (.binop .add {} 64 (.globAddr "g") (.int 64 1))).isNone
#guard (match applyInstr { empty with globalAddr := fun _ => 2 ^ 64 - 1 } (some "v")
    (.binop .add {} 64 (.globAddr "g") (.int 64 1)) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- A tagged address is not a word for comparisons either.
#guard (applyInstr empty (some "c") (.icmp .eq 64 (.globAddr "g") (.int 64 0))).isNone
-- A pointer `icmp` reads the operand through `evalScalar` first, so a
-- tagged address rejects the comparison outright — even the same name
-- against itself, and even with an order oracle that answers true.
#guard (applyInstr empty (some "c") (.icmp .eq .ptr (.globAddr "g") (.globAddr "g"))).isNone
#guard (applyInstr { empty with ptrOrder := fun _ _ _ => true } (some "c")
    (.icmp .eq .ptr (.globAddr "g") (.globAddr "g"))).isNone
#guard (applyInstr empty (some "c") (.icmp .eq .ptr (.globAddr "g") (.globAddr "h"))).isNone
-- With concrete addresses the comparison is on the words: the same
-- address is equal, a different one is not.
#guard (match applyInstr { empty with globalAddr := fun _ => 64 } (some "c")
    (.icmp .eq .ptr (.globAddr "g") (.globAddr "g")) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr { empty with globalAddr := fun n => if n == "g" then 64 else 65 } (some "c")
    (.icmp .eq .ptr (.globAddr "g") (.globAddr "h")) with
  | some st => st.get "c" == some (.word 0) | none => false)

-- A `ptrtoint` of the pointer, not the address, also rejects while the
-- global is tagged, and masks the concrete address to its width.
#guard (applyInstr empty (some "v") (.ptrtoint 64 (.glob "g"))).isNone
#guard (match applyInstr { empty with globalAddr := fun _ => 42 } (some "v")
    (.ptrtoint 32 (.glob "g")) with
  | some st => st.get "v" == some (.word 42) | none => false)

-- A `gep` off a tagged address rejects; off a concrete flat address the
-- zero step keeps the address, and a nonzero step leaves the null block.
#guard (applyInstr empty (some "q") (.gep (.i 32) (.globAddr "g") [⟨.i 64, .int 64 0⟩])).isNone
#guard (match applyInstr { empty with globalAddr := fun _ => 64 } (some "q")
    (.gep (.i 32) (.globAddr "g") [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some (.word 64) | none => false)
#guard (applyInstr { empty with globalAddr := fun _ => 64 } (some "q")
    (.gep (.i 32) (.globAddr "g") [⟨.i 64, .int 64 1⟩])).isNone

-- Loads and stores through an address operand reject whether the global
-- is tagged or merely flat: no allocation carries that identity.
#guard (applyInstr empty (some "v") (.load (.i 32) (.globAddr "g") 4)).isNone
#guard (applyInstr { empty with globalAddr := fun _ => 64 } (some "v")
    (.load (.i 32) (.globAddr "g") 4)).isNone
#guard (applyInstr empty none (.store (.i 32) (.globAddr "g") (.int 32 1) 4)).isNone

-- `freeze` and `select` read the operand, so a tagged address rejects
-- there too instead of freezing a guessed word or taking an arm.
#guard (applyInstr empty (some "v") (.freeze (.i 64) (.globAddr "g"))).isNone
#guard (applyInstr empty (some "v")
  (.select (.int 1 1) (.i 64) (.globAddr "g") (.int 64 0))).isNone
#guard (match applyInstr { empty with globalAddr := fun _ => 9 } (some "v")
    (.select (.int 1 1) (.i 64) (.globAddr "g") (.int 64 0)) with
  | some st => st.get "v" == some (.word 9) | none => false)
-- A `trunc` of a tagged address rejects; of a concrete one it masks.
#guard (applyInstr empty (some "v") (.trunc 64 32 (.globAddr "g"))).isNone
#guard (match applyInstr { empty with globalAddr := fun _ => 2 ^ 32 + 7 } (some "v")
    (.trunc 64 32 (.globAddr "g")) with
  | some st => st.get "v" == some (.word 7) | none => false)

-- A `phi` incoming naming a tagged address rejects on arrival; with a
-- concrete address it binds that word.
#guard (applyInstr { empty with pred := "entry" } (some "v")
  (.phi (.i 64) [(.globAddr "g", "entry")])).isNone
#guard (match applyInstr { empty with pred := "entry", globalAddr := fun _ => 9 } (some "v")
    (.phi (.i 64) [(.globAddr "g", "entry")]) with
  | some st => st.get "v" == some (.word 9) | none => false)

-- A tagged address is not a switch selector or a return value; a
-- concrete one dispatches on and returns the word.
#guard (finish empty (.i 32) (.switch (.globAddr "g") "d" [⟨0, "z"⟩])).isNone
#guard (match finish { empty with globalAddr := fun _ => 5 } (.i 32)
    (.switch (.globAddr "g") "d" [⟨5, "five"⟩]) with
  | some (.jump "five") => true | _ => false)
#guard (finish empty (.i 64) (.ret (some (.globAddr "g")))).isNone
#guard (match finish { empty with globalAddr := fun _ => 64 } (.i 64)
    (.ret (some (.globAddr "g"))) with
  | some (.done (.word 64)) => true | _ => false)

-- End to end: adding the address to an argument rejects while the
-- global is tagged or at the boundary, and returns the sum when the
-- oracle names a flat address.
private def addrFn : Fn :=
  { name := "addrFn", params := [("x", .i 64)], ret := .i 64, blocks := [
      ⟨"entry", [⟨some "r", .binop .add {} 64 (.arg 0) (.globAddr "g")⟩],
        .ret (some (.reg "r"))⟩] }
example : runEntryValue addrFn 2 [5] = none := by decide
example : runEntryValue addrFn 2 [5] { mem := Mem.empty, globalAddr := fun _ => 64 }
    = some (.word 69) := by decide
example : runEntryValue addrFn 2 [5] { mem := Mem.empty, globalAddr := fun _ => 2 ^ 64 }
    = none := by decide
