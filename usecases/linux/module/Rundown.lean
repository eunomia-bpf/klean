import Klean.Flow
import Klean.AxiomGate

/-!
The removable-entry path in fs/proc/inode.c. The two inlined pin loops
use the same signed comparison and increment. Both xadd comparisons
test the OLD word. The three wait tests read the biased word.
-/
namespace Rundown
open Klean.Flow

structure Protocol where
  graph : Cfg
  pinAbove : Int
  increment : Int
  decrement : Int
  wakeOld : Int
  bias : Int
  emptyOld : Int
  drained : Int
  equalEdges : List (Nat × Nat)
  deriving DecidableEq

def reviewed : Protocol := {
  graph := {
    n := 13, entry := 0
    edges := [(0,1), (0,5), (1,2), (1,5), (2,3), (2,4), (3,3), (3,4),
      (4,5), (5,6), (5,12), (6,7), (6,8), (7,8), (8,9), (8,12),
      (9,10), (9,11), (10,10), (10,11), (11,12)]
    actions := [(12,"ret")] }
  pinAbove := -1, increment := 1, decrement := -1, wakeOld := -2147483647
  bias := -2147483648, emptyOld := 0, drained := -2147483648
  equalEdges := [(0,5), (1,5), (2,4), (3,4)] }

/-- Block 0 linearizes at the bias addition. Blocks 1–3 linearize at
    their acquire loads. After the wait, take either arm of every test. -/
def follows (p : Protocol) (b d : Nat) (word : Int) : Prop :=
  (b,d) ∈ p.graph.edges ∧
  (b < 4 → ((b,d) ∈ p.equalEdges ↔ word = if b = 0 then p.emptyOld else p.drained))

/-- Arbitrary finite interleavings on one initially unused entry. The ghost
    count tracks outstanding pins. A successful compare-exchange must still
    match its observed value. Failed attempts do not change this state.
    Assume fewer than 2^31 simultaneous pins and one unpin per held pin. -/
inductive Reach (p : Protocol) : Nat → Int → Nat → Prop where
  | start : Reach p p.graph.entry 0 0
  | pin {b w n seen} : Reach p b w n → seen > p.pinAbove → seen = w →
      n + 1 < 2147483648 → Reach p b (w + p.increment) (n + 1)
  | unpin {b w n} : Reach p b w (n + 1) → Reach p b (w + p.decrement) n
  | advance {b d w n} : Reach p b w n → follows p b d w →
      Reach p d (if b = 0 then w + p.bias else w) n

theorem exits_wait :
    ∀ e ∈ reviewed.graph.edges, e.2 ≠ 0 ∧
      (e.1 < 4 → 4 ≤ e.2 → e ∈ reviewed.equalEdges) := by decide

/-- Signed arithmetic stays in range. Beyond the wait, the word remains
    at BIAS even if removal takes the loop over open files. -/
theorem counter {b w n} (r : Reach reviewed b w n) :
    n < 2147483648 ∧ w = (if b = 0 then (n : Int) else n - 2147483648) ∧
    (4 ≤ b → n = 0) := by
  induction r with
  | start => decide
  | @pin b w n seen _ guard same bound ih =>
    change _ > (-1 : Int) at guard
    change _ ∧ _ + (1 : Int) = _ ∧ _
    by_cases h : b = 0 <;> simp only [h, ↓reduceIte] at ih ⊢ <;> omega
  | @unpin b w n _ ih =>
    change _ ∧ _ + (-1 : Int) = _ ∧ _
    by_cases h : b = 0 <;> simp only [h, ↓reduceIte] at ih ⊢ <;> omega
  | @advance b d w n _ step ih =>
    obtain ⟨pos, cut⟩ := exits_wait (b,d) step.1
    change d ≠ 0 at pos
    refine ⟨ih.1, ?_, ?_⟩
    · rw [ite_eq_right pos]
      change (if b = 0 then w + (-2147483648 : Int) else w) = _
      by_cases h : b = 0 <;> simp only [h, ↓reduceIte] at ih ⊢ <;> omega
    · intro hd
      by_cases hb : b < 4
      · have test := (step.2 hb).mp (cut hb hd)
        change w = (if b = 0 then 0 else -2147483648) at test
        by_cases h : b = 0 <;> simp only [h, ↓reduceIte] at ih test <;> omega
      · exact ih.2.2 (by omega)

theorem no_late_pin {b w n seen} (r : Reach reviewed b w n) (closed : b ≠ 0)
    (guard : seen > reviewed.pinAbove) : seen ≠ w := by
  obtain ⟨bound, word, _⟩ := counter r
  rw [ite_eq_right closed] at word
  change seen > (-1 : Int) at guard
  omega

theorem wake_last {b w n} (r : Reach reviewed b w (n + 1)) :
    w = reviewed.wakeOld ↔ b ≠ 0 ∧ n = 0 := by
  have word := (counter r).2.1
  change w = -2147483647 ↔ _
  split at word <;> omega

theorem returned {b w n} (r : Reach reviewed b w n)
    (exit : isExit reviewed.graph b = true) : n = 0 ∧ w = reviewed.bias := by
  have eq : b = 12 := by
    by_cases h : b = 12
    · exact h
    simp [isExit, actionsAt, reviewed, Ne.symm h] at exit
  subst b
  obtain ⟨_, word, done⟩ := counter r
  have zero := done (by decide)
  exact ⟨zero, by rw [zero] at word; exact word⟩

/-- A real wait iteration can finish after the final decrement. -/
theorem contended : Reach reviewed 12 (-2147483648) 0 := by
  have a : Reach reviewed 0 1 1 :=
    Reach.pin (seen := 0) .start (by decide) rfl (by decide)
  have b : Reach reviewed 1 (-2147483647) 1 := a.advance (by unfold follows; decide)
  have c : Reach reviewed 2 (-2147483647) 1 := b.advance (by unfold follows; decide)
  have d : Reach reviewed 3 (-2147483647) 1 := c.advance (by unfold follows; decide)
  have e : Reach reviewed 3 (-2147483647) 1 := d.advance (by unfold follows; decide)
  have f : Reach reviewed 4 (-2147483648) 0 := e.unpin.advance (by unfold follows; decide)
  have g : Reach reviewed 5 (-2147483648) 0 := f.advance (by unfold follows; decide)
  exact g.advance (by unfold follows; decide)

/-- Swapping the first wait test's successors keeps the edge set intact
    but allows removal to return with a live pin. -/
def reversedTest := { reviewed with equalEdges := [(0,5), (1,2), (2,4), (3,4)] }

theorem premature_return : Reach reversedTest 12 (-2147483647) 1 ∧
    isExit reversedTest.graph 12 = true := by
  have a : Reach reversedTest 0 1 1 :=
    Reach.pin (seen := 0) .start (by decide) rfl (by decide)
  have b : Reach reversedTest 1 (-2147483647) 1 := a.advance (by unfold follows; decide)
  have c : Reach reversedTest 5 (-2147483647) 1 := b.advance (by unfold follows; decide)
  exact ⟨c.advance (by unfold follows; decide), by decide⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``exits_wait, ``counter, ``no_late_pin, ``wake_last, ``returned,
    ``contended, ``premature_return]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} rundown statements)"

end Rundown
