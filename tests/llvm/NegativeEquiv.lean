import Solver.Llvm.Equiv

/-! Negative soundness tests for the relational gates in `Solver.Llvm.Equiv`
(`obsEqB`, `checkVectors`, `agreesOnBox`, `agreesOnGrid`) that no other
negative suite pins: a tampered return value, a defined result checked
against a trap, a poison result checked against a word, or a vector list
whose last entry disagrees must be rejected, while genuinely agreeing
pairs — including two functions that both trap, and two that both return
poison — are accepted. Each rejection is paired with the untampered
acceptance it was derived from, so a gate that rejected or accepted
everything fails the suite. These are concrete fixed-vector replays, not
unbounded equivalence proofs: they pin the finite checker that
`checkVectors_sound` lifts to observational equality per vector. -/

open Klean.Llvm

-- A function returning a fixed `i32` word.
private def constFn (n : Nat) : Fn :=
  { name := "c", params := [], ret := Ty.i 32,
    blocks := [⟨"entry", [], .ret (some (.int 32 n))⟩] }

-- The identity function on its one `i32` parameter.
private def idFn : Fn :=
  { name := "id", params := [("a", Ty.i 32)], ret := Ty.i 32,
    blocks := [⟨"entry", [], .ret (some (.reg "a"))⟩] }

-- A function whose only instruction poisons the result.
private def poisonFn : Fn :=
  { name := "p", params := [], ret := Ty.i 32,
    blocks := [⟨"entry", [⟨some "v", .binop .add {} 32 .poison (.int 32 1)⟩],
      .ret (some (.reg "v"))⟩] }

-- A function that divides by zero at `i32`, trapping on every input.
private def udivZero : Fn := udivFn

-- A second trapping function, dividing a different dividend by zero:
-- observationally equal to `udivZero` because both always fail.
private def udivZero8 : Fn :=
  { name := "u8", params := [], ret := Ty.i 32,
    blocks := [⟨"entry", [⟨some "r",
      .binop .udiv noFlags 32 (.int 32 8) (.int 32 0)⟩],
      .ret (some (.reg "r"))⟩] }

-- A function that branches to itself and only stops when fuel runs out.
private def spinFn : Fn :=
  { name := "spin", params := [], ret := Ty.i 32,
    blocks := [⟨"entry", [], .br "entry"⟩] }

private def vec (fuel : Nat) (args : List Word := []) : TestVec :=
  ⟨args, fuel, { mem := Mem.empty }⟩

-- The observation gate itself: equal words and matching failures accept;
-- a word against a trap, or poison against a word, reject.
example : obsEqB none none = true := by decide
example : obsEqB (some (.word 16)) (some (.word 16)) = true := by decide
example : obsEqB (some (.poison)) (some (.poison)) = true := by decide
example : obsEqB (some (.word 16)) (some (.word 17)) = false := by decide
example : obsEqB (some (.word 16)) none = false := by decide
example : obsEqB none (some (.word 16)) = false := by decide
example : obsEqB (some (.poison)) (some (.word 0)) = false := by decide
example : obsEqB (some (.word 0)) (some (.poison)) = false := by decide

-- Untouched functions agree with themselves and with a different
-- function computing the same word: `7 + 9` is `constFn 16`.
example : checkVectors (addFn noFlags) (addFn noFlags) [vec 2] = true := by decide
example : checkVectors (addFn noFlags) (constFn 16) [vec 2] = true := by decide
example : checkVectors (constFn 16) (addFn noFlags) [vec 2] = true := by decide
example : checkVectors idFn idFn [vec 1 [7], vec 1 [8]] = true := by decide

-- Tampering the returned word rejects, in either order.
example : checkVectors (constFn 16) (constFn 17) [vec 2] = false := by decide
example : checkVectors (constFn 17) (constFn 16) [vec 2] = false := by decide
example : checkVectors (addFn noFlags) (constFn 15) [vec 2] = false := by decide
example : checkVectors idFn (constFn 7) [vec 1 [7], vec 1 [8]] = false := by decide
-- One disagreeing vector among agreeing ones rejects the whole list.
example : checkVectors idFn (constFn 7) [vec 1 [7], vec 1 [7]] = true := by decide
example : checkVectors idFn (constFn 7) [vec 1 [7], vec 1 [9]] = false := by decide

-- A defined result checked against a trap rejects, and vice versa.
example : checkVectors (addFn noFlags) udivZero [vec 2] = false := by decide
example : checkVectors udivZero (addFn noFlags) [vec 2] = false := by decide
example : checkVectors (constFn 0) udivZero [vec 2] = false := by decide

-- Two functions that both trap agree observationally, as do two that
-- both return poison; poison checked against a word rejects.
example : checkVectors udivZero udivZero [vec 2] = true := by decide
example : checkVectors udivZero udivZero8 [vec 2] = true := by decide
example : checkVectors poisonFn poisonFn [vec 1] = true := by decide
example : checkVectors poisonFn (constFn 0) [vec 1] = false := by decide
example : checkVectors (constFn 0) poisonFn [vec 1] = false := by decide

-- With no fuel both sides fail, so they agree; with fuel the spinning
-- function still fails while the constant returns, so they reject.
example : checkVectors spinFn udivZero [vec 0] = true := by decide
example : checkVectors spinFn (constFn 0) [vec 0] = true := by decide
example : checkVectors spinFn (constFn 0) [vec 2] = false := by decide
example : checkVectors spinFn spinFn [vec 2] = true := by decide

-- The input-box gate: every listed argument vector must agree.
example : agreesOnBox idFn idFn 1 { mem := Mem.empty } [[7], [8]] = true := by decide
example : agreesOnBox (constFn 16) (addFn noFlags) 2 { mem := Mem.empty } [[]] = true := by decide
example : agreesOnBox idFn (constFn 7) 1 { mem := Mem.empty } [[7]] = true := by decide
example : agreesOnBox idFn (constFn 7) 1 { mem := Mem.empty } [[7], [8]] = false := by decide
example : agreesOnBox (constFn 16) (constFn 17) 2 { mem := Mem.empty } [[]] = false := by decide
example : agreesOnBox udivZero udivZero8 2 { mem := Mem.empty } [[]] = true := by decide
example : agreesOnBox (addFn noFlags) udivZero 2 { mem := Mem.empty } [[]] = false := by decide

-- The grid gate: one tampered case rejects the whole grid.
example : agreesOnGrid (constFn 16) (addFn noFlags)
    [(2, { mem := Mem.empty }, [[]])] = true := by decide
example : agreesOnGrid idFn idFn
    [(1, { mem := Mem.empty }, [[7], [8]])] = true := by decide
example : agreesOnGrid (constFn 16) (constFn 17)
    [(2, { mem := Mem.empty }, [[]])] = false := by decide
example : agreesOnGrid idFn (constFn 7)
    [(1, { mem := Mem.empty }, [[7]]), (1, { mem := Mem.empty }, [[8]])] = false := by decide
