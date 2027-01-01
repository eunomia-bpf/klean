import Solver.EndToEnd.LinkedBlock

/-! Step bound for a closed linked range. Each retirement consumes one
recorded instruction, so no execution from the entry is longer than the
partition, and a state with instructions left can always step. The bound
covers the selected processor without interference. -/
namespace Solver.EndToEnd.LinkedBlock
open Solver.Core

variable {p : Platform}

/-- A trace from a good state accounts for every recorded instruction. -/
theorem Good.steps {s t : State p} {i : CpuId} {tr : Trace} (ok : Good s i)
    (path : Steps (machine p i true) s tr t) :
    Good t i ∧ tr.length + (code t i).length = (code s i).length ∧
      (cpu t i).mem = (cpu s i).mem ∧ t.memory = s.memory := by
  induction path with
  | refl => exact ⟨ok, by simp, rfl, rfl⟩
  | @step s u t l tr first _ ih =>
    have more : code s i ≠ [] := fun h => by simp [machine, h] at first
    obtain ⟨v, det, _, next, mem, ram, tail⟩ := advance ok more
    obtain ⟨_, rfl⟩ := (det l u).mp first
    obtain ⟨good, count, mem', ram'⟩ := ih next
    refine ⟨good, ?_, mem'.trans mem, ram'.trans ram⟩
    have : (code s i).length ≠ 0 := by simpa using more
    rw [tail, List.length_tail] at count
    rw [List.length_cons]
    omega

/-- Every execution from the entry retires at most `xs.length` instructions
and preserves memory. It has stopped exactly when it reaches that length. -/
def Bounded (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (tr : Trace) (t : State p),
    Steps (machine p i true) (entry s i pc xs) tr t →
    tr.length ≤ xs.length ∧ t.memory = (entry s i pc xs).memory ∧
    (tr.length < xs.length → ∃ l u, (machine p i true).step t l u) ∧
    (tr.length = xs.length → ∀ l u, ¬ (machine p i true).step t l u)

theorem Closed.bounded {pc : Nat} {xs : Block} (closed : Closed pc xs) : Bounded pc xs := by
  intro p s i tr t path
  have ok : Good (entry s i pc xs) i := (closed p s i).1.initPre
  obtain ⟨good, count, _, ram⟩ := ok.steps path
  rw [show code (entry s i pc xs) i = xs from code_install ..] at count
  refine ⟨by omega, ram, fun short => ?_, fun full l u step => ?_⟩
  · have more : code t i ≠ [] := fun h => by simp [h] at count; omega
    obtain ⟨u, det, _⟩ := advance good more
    exact ⟨.tau, u, (det _ _).mpr ⟨rfl, rfl⟩⟩
  · have done : code t i = [] := List.length_eq_zero_iff.mp (by omega)
    simp [machine, done] at step

theorem Receipt.bounded {pc : Nat} {raw : List UInt8} {xs : Block}
    (receipt : Receipt pc raw xs) : Bounded pc xs :=
  receipt.2.2.1.bounded

end Solver.EndToEnd.LinkedBlock
