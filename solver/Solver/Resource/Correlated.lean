/-!
# Checked branch-correlation facts for `i1` values

The Python search proposes summaries over a control-flow graph without
path facts, so a function that acquires and releases under the same flag
can look unbounded. `resource_tx.py` splits on the values already branched
on, and records for each `cbr` the fact its taken edge establishes, also
about a value defined as `xor i1 %x, true`. This file is the checked
domain for those facts: a fact is a list of `(name, value)` pairs, and a
relation is a list of `(negation, source)` pairs.

A branch on a negation carries the opposite fact about the source, and a
branch on a source carries the opposite fact about each of its negations.
The relation is dropped when either value is redefined, and never extends
through `freeze`: `freeze` produces a fresh value whose fact is only the
fact established by a branch on the frozen value itself.
-/

namespace Solver.Resource.Correlated

/-- A fact set: `Nat` names an SSA value, `Bool` its known value. -/
abbrev Facts := List (Nat × Bool)

/-- Negation relations: `(negation, source)` for `xor i1 source, true`. -/
abbrev Negs := List (Nat × Nat)

/-- Facts from taking the true or false edge of a branch on `cond`. -/
def branchFacts (neg : Negs) (cond : Nat) (taken : Bool) : Facts :=
  (cond, taken) :: (List.filterMap (fun p => if p.2 == cond then some (p.1, !taken) else none) neg
    ++ (match neg.lookup cond with | some src => [(src, !taken)] | none => []))

theorem branchFacts_self (neg : Negs) (cond : Nat) (taken : Bool) :
    (cond, taken) ∈ branchFacts neg cond taken := by
  simp [branchFacts]

theorem branchFacts_neg (neg : Negs) {dst src : Nat} (h : (dst, src) ∈ neg) (taken : Bool) :
    (dst, !taken) ∈ branchFacts neg src taken := by
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_filterMap.mpr
  exact ⟨(dst, src), h, by simp⟩

theorem branchFacts_source (neg : Negs) {dst src : Nat} (h : neg.lookup dst = some src)
    (taken : Bool) : (src, !taken) ∈ branchFacts neg dst taken := by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  simp [h]

/-- Facts recorded after redefining a value: every fact about it is gone. -/
def forget (a : Facts) (name : Nat) : Facts := a.filter (fun p => p.1 != name)

theorem forget_self (a : Facts) (name : Nat) : ∀ v, (name, v) ∉ forget a name := by
  intro v hp
  simp only [forget, List.mem_filter] at hp
  obtain ⟨_, hkeep⟩ := hp
  simp at hkeep

/-- Negation relations surviving a redefinition of `name`. -/
def dropNeg (neg : Negs) (name : Nat) : Negs :=
  neg.filter (fun p => p.1 != name && p.2 != name)

theorem dropNeg_neg (neg : Negs) (name : Nat) : ∀ src, (name, src) ∉ dropNeg neg name := by
  intro src hp
  simp only [dropNeg, List.mem_filter, Bool.and_eq_true] at hp
  obtain ⟨_, h1, _⟩ := hp
  simp at h1

theorem dropNeg_source (neg : Negs) (name : Nat) : ∀ dst, (dst, name) ∉ dropNeg neg name := by
  intro dst hp
  simp only [dropNeg, List.mem_filter, Bool.and_eq_true] at hp
  obtain ⟨_, _, h2⟩ := hp
  simp at h2

/-- A `freeze` of `name` drops its negation relations, and no fact about
the frozen value is inferred from facts about `name`. -/
def freezeDrop (neg : Negs) (name : Nat) : Negs := dropNeg neg name

theorem freezeDrop_neg (neg : Negs) (name : Nat) : ∀ src, (name, src) ∉ freezeDrop neg name :=
  dropNeg_neg neg name

theorem freezeDrop_source (neg : Negs) (name : Nat) : ∀ dst, (dst, name) ∉ freezeDrop neg name :=
  dropNeg_source neg name

end Solver.Resource.Correlated
