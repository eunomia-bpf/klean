import Solver.Llvm.Summary

/-! Negative soundness tests for the UB-freedom and summary-ranking
checkers in `Solver.Llvm.Summary`, which previously shipped only positive
theorems: a flagged operation whose known constants overflow, a division
by a known zero, a sign-promised `zext` of an unknown or negative value,
a flagged `trunc` that discards bits, a `ptrtoint` of a register, a
summary rank that does not sit above its callee, a function whose callee
is not yet summarised, and a mutually recursive pair must all be
rejected, while the untampered counterparts are accepted. Every
rejection is paired with the acceptance it was derived from, so a checker
that accepted or rejected everything fails this file. These are concrete
fixed-input replays of the checkers, not unbounded proofs: they pin the
definitions that the kernel-checked theorems (`evalBinop_of_instrSafe`,
`summarizeStep_ranked`, `summarize_ranked`) lift. -/

open Klean.Llvm

private def stmt (r : String) (b : Instr) : Stmt := ⟨some r, b⟩

private def fnOf (name : String) (body : List Stmt) : Fn :=
  ⟨name, [], .i 32, [⟨"entry", body, .ret (some (.int 32 0))⟩], false⟩

private def callFn (name : String) : Instr := .call ⟨.fn name, [], some (.i 32), false⟩

-- `opSafeWide`: flagged arithmetic is never safe for all operand words,
-- even when a neighbouring unflagged form is. -/
example : opSafeWide .add {} 32 = true := by decide
example : opSafeWide .add { nsw := true } 32 = false := by decide
example : opSafeWide .add { nuw := true } 32 = false := by decide
example : opSafeWide .or {} 32 = true := by decide
example : opSafeWide .or { disjoint := true } 32 = false := by decide
example : opSafeWide .udiv {} 32 = false := by decide
example : opSafeWide .urem {} 32 = false := by decide

-- `opSafeRight`: a known zero divisor rejects, a known nonzero divisor
-- accepts, and `exact` does not rescue a zero divisor. -/
example : opSafeRight .udiv {} 32 0 = false := by decide
example : opSafeRight .udiv {} 32 5 = true := by decide
example : opSafeRight .udiv { exact := true } 32 0 = false := by decide
example : opSafeRight .urem {} 32 0 = false := by decide
example : opSafeRight .urem {} 32 5 = true := by decide
example : opSafeRight .add { nsw := true } 32 5 = false := by decide
example : opSafeRight .add {} 32 0 = true := by decide

-- `binopSafe`: known overflowing constants reject, known safe constants
-- accept, and an unknown left operand does not hide a known zero divisor. -/
example : binopSafe .add { nsw := true } 32 (some (2 ^ 31 - 1)) (some 1) = false := by decide
example : binopSafe .add { nsw := true } 32 (some (2 ^ 31 - 1)) (some 0) = true := by decide
example : binopSafe .add { nuw := true } 32 (some (2 ^ 32 - 1)) (some 1) = false := by decide
example : binopSafe .udiv {} 32 none (some 0) = false := by decide
example : binopSafe .udiv {} 32 none (some 2) = true := by decide
example : binopSafe .add { nsw := true } 32 none none = false := by decide
example : binopSafe .add {} 32 none none = true := by decide

-- `instrSafe` under the empty environment: constant divisors and flagged
-- casts are decided on the constants, and unknown operands cannot justify
-- a flag. -/
example : instrSafe [] (.binop .udiv {} 32 (.int 32 5) (.int 32 0)) = false := by decide
example : instrSafe [] (.binop .udiv {} 32 (.int 32 5) (.int 32 2)) = true := by decide
example : instrSafe [] (.binop .add { nsw := true } 32 (.int 32 (2 ^ 31 - 1 : Int)) (.int 32 1)) = false := by decide
example : instrSafe [] (.zext 32 64 (.int 32 5) true) = true := by decide
example : instrSafe [] (.zext 32 64 (.int 32 (-1)) true) = false := by decide
example : instrSafe [] (.zext 32 64 (.reg "%x") true) = false := by decide
example : instrSafe [] (.zext 32 64 (.reg "%x") false) = true := by decide
example : instrSafe [] (Instr.ptrtoint 64 (.reg "%p")) = false := by decide
example : instrSafe [] (Instr.ptrtoint 64 (.int 64 7)) = true := by decide
example : instrSafe [] (Instr.ptrtoint 64 .null) = true := by decide
example : instrSafe [] (.trunc 32 8 (.int 32 256) { nuw := true }) = false := by decide
example : instrSafe [] (.trunc 32 8 (.int 32 255) { nuw := true }) = true := by decide
example : instrSafe [] (.trunc 32 8 (.reg "%x") { nuw := true }) = false := by decide
example : instrSafe [] (.trunc 32 8 (.int 32 256) {}) = true := by decide

-- `fnSafe`: a poison-producing instruction anywhere in the entry block
-- rejects the whole function, including one reached only after constant
-- propagation binds its operand. -/
example : fnSafe (fnOf "f" [stmt "%1" (.binop .udiv {} 32 (.int 32 5) (.int 32 0))]) = false := by decide
example : fnSafe (fnOf "f" [stmt "%1" (.binop .udiv {} 32 (.int 32 5) (.int 32 2))]) = true := by decide
example : fnSafe (fnOf "f" [
    stmt "%1" (.binop .add {} 32 (.int 32 10) (.int 32 20)),
    stmt "%2" (.binop .udiv {} 32 (.reg "%1") (.int 32 0))]) = false := by decide
example : fnSafe (fnOf "f" [
    stmt "%1" (.binop .add {} 32 (.int 32 10) (.int 32 20)),
    stmt "%2" (.binop .udiv {} 32 (.reg "%1") (.int 32 2))]) = true := by decide
example : fnSafe (fnOf "f" [
    stmt "%1" (.binop .add { nsw := true } 32 (.int 32 (2 ^ 31 - 1 : Int)) (.int 32 1))]) = false := by decide

-- `rankOf`: the rank sits one above the largest summarised callee, and a
-- missing or unranked callee contributes nothing. -/
private def leaf : FnSum := ⟨"g", 2, [], true⟩

example : rankOf [leaf] ["g"] = 3 := by decide
example : rankOf [leaf] ["g"] ≠ 2 := by decide
example : rankOf [] ["g"] = 0 := by decide
example : rankOf [leaf] ["missing"] = 0 := by decide
example : rankOf [leaf, ⟨"h", 4, [], true⟩] ["g", "h"] = 5 := by decide

-- `ready`: only an unsummarised function whose callees are summarised
-- (or itself) may be summarised next. -/
example : ready [leaf] (fnOf "f" [stmt "%1" (callFn "g")]) = true := by decide
example : ready [] (fnOf "f" [stmt "%1" (callFn "g")]) = false := by decide
example : ready [⟨"f", 0, [], true⟩] (fnOf "f" []) = false := by decide
example : ready [] (fnOf "f" [stmt "%1" (callFn "f")]) = true := by decide
example : ready [] (fnOf "f" []) = true := by decide

-- `summarize`: a leaf is ranked 0 and its caller one above it; a
-- mutually recursive pair has no ready function and ranks nothing. -/
private def leafFn : Fn := fnOf "g" []
private def callerFn : Fn := fnOf "f" [stmt "%1" (callFn "g")]

example : summarize ⟨"m", [callerFn, leafFn], [], []⟩ =
    [⟨"g", 0, [], true⟩, ⟨"f", 1, ["g"], true⟩] := by rfl
example : (summarize ⟨"m", [callerFn, leafFn], [], []⟩).length = 2 := by decide

private def recA : Fn := fnOf "a" [stmt "%1" (callFn "b")]
private def recB : Fn := fnOf "b" [stmt "%1" (callFn "a")]

example : (summarize ⟨"m", [recA, recB], [], []⟩).length = 0 := by decide
example : summarize ⟨"m", [recA, recB], [], []⟩ ≠ [⟨"a", 1, ["b"], true⟩] := by
  intro h
  have hlen : (summarize ⟨"m", [recA, recB], [], []⟩).length = 0 := by decide
  rw [h] at hlen
  simp at hlen

-- `Ranked`: a caller whose rank does not exceed its callee's is rejected,
-- while the correctly ordered table is accepted. -/
-- `decide` cannot discharge the `∀ s ∈ table` form, so unfold it directly:
-- the only callee of the only entry with a callee is witnessed by the
-- second entry, whose rank is strictly smaller; in the tampered table the
-- same witness has the larger rank, so the strict inequality fails.
example : Ranked [⟨"f", 1, ["g"], true⟩, ⟨"g", 0, [], true⟩] := by
  intro s hs c hc _
  rcases List.mem_cons.mp hs with hs1 | hs2
  · subst hs1
    have hc' : c = "g" := List.mem_singleton.mp hc
    exact ⟨⟨"g", 0, [], true⟩, by simp, hc'.symm, by decide⟩
  · rcases List.mem_singleton.mp hs2 with hs3
    subst hs3
    exact absurd hc (by simp)
example : ¬ Ranked [⟨"f", 0, ["g"], true⟩, ⟨"g", 1, [], true⟩] := by
  intro h
  obtain ⟨t, ht, hname, hlt⟩ :=
    h ⟨"f", 0, ["g"], true⟩ (by simp) "g" (by decide) (by decide)
  rcases List.mem_cons.mp ht with ht1 | ht2
  · subst ht1; simp at hname
  · rcases List.mem_singleton.mp ht2 with ht3
    subst ht3; simp at hlt
