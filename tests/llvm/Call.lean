import Solver.Llvm.Symbolic.Call

/-!
A recursive function and a caller of it, each verified once against contracts,
for every 32-bit input.
-/
namespace Klean.Tests.LlvmCall
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Symbolic.Call

def call (f : String) (a : Val) : Instr := .call ⟨.fn f, [a], some (.i 32), false⟩

/-- `count n = if n = 0 then 0 else count (n - 1) + 1`. -/
def count : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [⟨some "z", .icmp .eq 32 (.reg "n") (.int 32 0)⟩], .cbr (.reg "z") "done" "more"⟩,
      ⟨"done", [], .ret (some (.int 32 0))⟩,
      ⟨"more", [⟨some "m", .binop .sub {} 32 (.reg "n") (.int 32 1)⟩,
                ⟨some "r", call "count" (.reg "m")⟩,
                ⟨some "s", .binop .add {} 32 (.reg "r") (.int 32 1)⟩], .ret (some (.reg "s"))⟩] }

/-- Two calls whose results feed each other. -/
def twice : Fn :=
  { name := "twice", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [⟨some "a", call "count" (.reg "n")⟩,
                 ⟨some "b", call "count" (.reg "a")⟩], .ret (some (.reg "b"))⟩] }

def prog (name : String) : Option Fn := if name = "count" then some count else none

def contracts : Contracts := fun name =>
  if name = "count" then
    some ⟨fun a => ∃ n, n < 2 ^ 32 ∧ a = [n], fun a v => v = .word (a.headD 0)⟩
  else none

def measure (_ : String) (a : List Word) : Nat := a.headD 0

def init (_ : String) (_ : List Word) : Rt := { mem := Mem.empty }

/- The width stays a variable so that neither checker evaluates `2 ^ 32`. -/
theorem sub_one (w x : Nat) (fits : x + 1 < 2 ^ w) :
    evalBinary .sub {} w (.word (x + 1)) (.word 1) = some (.word x) := by
  have one : 1 < 2 ^ w := by omega
  have small : x < 2 ^ w := by omega
  simp [evalBinary, deferred, evalBinop, maskU, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt one,
    Nat.mod_eq_of_lt small]

theorem add_one (w x : Nat) (fits : x + 1 < 2 ^ w) :
    evalBinary .add {} w (.word x) (.word 1) = some (.word (x + 1)) := by
  have one : 1 < 2 ^ w := by omega
  have small : x < 2 ^ w := by omega
  simp [evalBinary, deferred, evalBinop, maskU, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt one,
    Nat.mod_eq_of_lt small]

theorem count_discharges : Discharges prog init contracts measure := by
  intro name c a found pre
  by_cases h : name = "count"
  case neg => simp [contracts, h] at found
  subst name
  simp only [contracts, ↓reduceIte, Option.some.injEq] at found
  subst c
  obtain ⟨n, small, rfl⟩ := pre
  refine ⟨count, 2, rfl, ?_⟩
  by_cases base : n = 0
  · subst n
    exact Wp.of_run (by rfl) (by rfl)
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := Nat.exists_eq_succ_of_ne_zero base
    refine ⟨_, by rfl, by rfl, ?_⟩
    simp [Body, site, internal, applyInstr, entryState, init, count, evalScalar, Rt.get, Rt.set,
      Rt.bindResult, Rt.arrive, finish]
    have zero : maskU 32 (mask 32 0) = 0 := rfl
    have own : maskU 32 (k + 1) = k + 1 := Nat.mod_eq_of_lt small
    have less : k < 2 ^ 32 := Nat.lt_of_succ_lt small
    refine ⟨.jump "more", by simp [zero, own, evalVal, evalScalar, Rt.get, Scalar.concrete], ?_⟩
    refine ⟨_, by rfl, by rfl, ?_⟩
    have down : evalBinary .sub {} 32 (.word (k + 1)) (.word (mask 32 1)) = some (.word k) :=
      sub_one 32 k small
    have up : evalBinary .add {} 32 (.word k) (.word (mask 32 1)) = some (.word (k + 1)) :=
      add_one 32 k small
    have plain : ScalarOp.parse "count" = none := by rfl
    simp [Body, site, call, scalarCall, plain, internal, applyInstr, evalScalar, Rt.get, Rt.set,
      Rt.bindResult, down]
    refine ⟨count, rfl, [k], by rfl, by rfl, _, rfl, Nat.lt_succ_self k, ⟨k, less, rfl⟩, ?_⟩
    intro v result
    cases result
    have bound : k < 2 ^ (Ty.i 32).bits ∧ (Ty.i 32).bits ≤ 64 := ⟨less, by decide⟩
    simp only [List.headD_cons, receive, bound, and_self, ↓reduceIte, Option.some.injEq,
      exists_eq_left']
    simp [Rt.bindResult, Rt.set, up, finish, evalScalar, Rt.get]

/-- The caller is verified against the contract alone. -/
theorem twice_relies (n : Nat) (small : n < 2 ^ 32) :
    Wp prog (assume contracts) twice 1 (entryState twice [n] (init "twice" [n])) "entry"
      (fun _ v => v = .word n) := by
  refine ⟨_, by rfl, by rfl, ?_⟩
  have bound : n < 2 ^ (Ty.i 32).bits ∧ (Ty.i 32).bits ≤ 64 := ⟨small, by decide⟩
  have plain : ∀ a, Effect.localCall ⟨.fn "count", [a], some (.i 32), false⟩ = false := fun _ => by rfl
  simp only [Body, twice, site, call, plain]
  have got : ∀ (r : Rt) (name : String), receive r (some name) (some (Ty.i 32)) (.word n) =
      some (r.bindResult (some name) (.word n)) := by
    intro r name
    simp only [receive, bound, and_self, ↓reduceIte]
  refine ⟨count, [n], rfl, by rfl, by rfl, _, rfl, trivial, ⟨n, small, rfl⟩, fun v result => ?_⟩
  cases result
  refine ⟨_, got _ _, ?_⟩
  refine ⟨count, [n], rfl, by rfl, by rfl, _, rfl, trivial, ⟨n, small, rfl⟩, fun v result => ?_⟩
  cases result
  refine ⟨_, got _ _, ?_⟩
  exact ⟨.done (.word n), by rfl, rfl⟩

/-- Every call in the linked execution runs the body of `count`, with as many
nested calls as the input requires. -/
theorem twice_returns (n : Nat) (small : n < 2 ^ 32) :
    ∃ depth, Wp prog (linked prog init depth) twice 1
      (entryState twice [n] (init "twice" [n])) "entry" (fun _ v => v = .word n) :=
  composition count_discharges (twice_relies n small)

end Klean.Tests.LlvmCall
