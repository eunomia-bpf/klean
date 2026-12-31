import Solver.Isa.Bytes

/-!
Generic C-JIT refinement shape: an emitted program is a list of decoded ISA
instructions; a per-instruction refinement theorem lifts to a run theorem.
Instances for real upstream ISA models (`x86lean` for x86-64, `LNSym` for
ARM64) live in `Klean/Isa/X86.lean` and `Klean/Isa/Arm.lean`.
-/
namespace Klean.Isa

/-- Abstract ISA instruction: `.hlt` is kind `0`. -/
structure JitInstr where
  kind : Nat
  deriving DecidableEq, Repr

/-- Run a decoded program; kind `0` halts. -/
def runProg : List JitInstr → Nat → Nat
  | [], n => n
  | i :: rest, n =>
      if i.kind = 0 then n else runProg rest (n + 1)

theorem runProg_mono (prog : List JitInstr) (n : Nat) : n ≤ runProg prog n := by
  induction prog generalizing n with
  | nil => exact Nat.le_refl n
  | cons i rest ih =>
      by_cases h : i.kind = 0
      · simp only [runProg, ite_eq_left h]; exact Nat.le_refl n
      · simp only [runProg, ite_eq_right h]
        exact Nat.le_trans (Nat.le_succ n) (ih (n + 1))

/-- Bounded run of a decoded program. -/
def stepProg : List JitInstr → Nat → Nat → Nat
  | [], n, _ => n
  | i :: rest, n, k =>
      match k with
      | 0 => n
      | k + 1 => if i.kind = 0 then n else stepProg rest (n + 1) k

theorem stepProg_mono : ∀ (k : Nat) (prog : List JitInstr) (n : Nat),
    n ≤ stepProg prog n k := by
  intro k
  induction k with
  | zero => intro prog n; cases prog <;> exact Nat.le_refl n
  | succ k ih =>
      intro prog n
      cases prog with
      | nil => exact Nat.le_refl n
      | cons i rest =>
          simp only [stepProg]
          by_cases h : i.kind = 0
          · simp only [ite_eq_left h]; exact Nat.le_refl n
          · simp only [ite_eq_right h]
            exact Nat.le_trans (Nat.le_succ n) (ih rest (n + 1))

end Klean.Isa
