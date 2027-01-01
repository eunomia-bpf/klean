/-! Counter words that keep flag bits beside the count. The proposer drops an
`and` or `or` with a constant operand only under the side condition proved
sufficient here. -/

namespace Solver.Resource.Flags

/-- The count of a counter word whose bits in `flags` are not part of it. -/
def count {w : Nat} (flags word : BitVec w) : BitVec w := word &&& ~~~flags

/-- Clearing only flag bits preserves the count. -/
theorem count_and {w : Nat} (flags word value : BitVec w)
    (h : value ||| flags = BitVec.allOnes w) :
    count flags (word &&& value) = count flags word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit := congrArg (·.getLsbD i) h
  simp [count, hi] at bit ⊢
  revert bit
  generalize word[i] = a, value[i] = b, flags[i] = c
  revert a b c
  decide

/-- Setting only flag bits preserves the count. -/
theorem count_or {w : Nat} (flags word value : BitVec w)
    (h : value &&& ~~~flags = 0#w) :
    count flags (word ||| value) = count flags word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit := congrArg (·.getLsbD i) h
  simp [count, hi] at bit ⊢
  revert bit
  generalize word[i] = a, value[i] = b, flags[i] = c
  revert a b c
  decide

end Solver.Resource.Flags
