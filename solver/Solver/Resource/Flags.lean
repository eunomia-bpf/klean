/-!
# Flag bits of a bounded counter word

A bound counter lives in a machine word together with flag bits declared by
the pack's `[flag_masks]`. The counter proposer's `update` treats an `and`
whose constant keeps every non-flag bit, and an `or` whose constant sets no
non-flag bit, as changing no nesting. This module proves the side conditions
those rules rely on, generically over the word width and the flag mask, and
instantiates them at bit 63 of a 64-bit counter word.
-/

namespace Solver.Resource.Flags

/-- The counter bits of a word: the word with its flag bits cleared. -/
def count (f x : BitVec n) : BitVec n := x &&& ~~~f

/-- Masking a word by a constant that keeps every non-flag bit leaves its
counter bits unchanged. -/
theorem count_and_keep {f v x : BitVec n} (h : v ||| f = BitVec.allOnes n) :
    count f (x &&& v) = count f x := by
  unfold count
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := congrArg (fun b : BitVec n => b.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, hi, decide_true] at hbit
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true]
  cases hf : f.getLsbD i with
  | false =>
      have hv : v.getLsbD i = true := by
        cases hv : v.getLsbD i with
        | false => rw [hv, hf] at hbit; simp at hbit
        | true => rfl
      rw [hv]; cases x.getLsbD i <;> simp
  | true => cases x.getLsbD i <;> simp

/-- Or-ing a constant that sets no non-flag bit leaves the counter bits
unchanged. -/
theorem count_or_keep {f v x : BitVec n} (h : v &&& ~~~f = 0) :
    count f (x ||| v) = count f x := by
  unfold count
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := congrArg (fun b : BitVec n => b.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true] at hbit
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    hi, decide_true]
  cases hf : f.getLsbD i with
  | false =>
      have hv : v.getLsbD i = false := by
        cases hv : v.getLsbD i with
        | false => rfl
        | true => rw [hv, hf] at hbit; simp at hbit
      rw [hv]; cases x.getLsbD i <;> simp
  | true => cases x.getLsbD i <;> simp

/-- Bit 63 of a 64-bit counter word, the flag bit declared for
`__preempt_count`. -/
def flag63 : BitVec 64 := 9223372036854775808

/-- Clearing bit 63 with `and` leaves the counter bits unchanged. -/
theorem count_and_clear63 (x : BitVec 64) :
    count flag63 (x &&& 9223372036854775807) = count flag63 x :=
  count_and_keep (by decide)

/-- Setting bit 63 with `or` leaves the counter bits unchanged. -/
theorem count_or_set63 (x : BitVec 64) :
    count flag63 (x ||| 9223372036854775808) = count flag63 x :=
  count_or_keep (by decide)

end Solver.Resource.Flags
