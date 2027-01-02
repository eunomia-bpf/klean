import Solver.Llvm.Private

/-!
# Lifetime markers

`llvm.lifetime.start` and `llvm.lifetime.end` run no code, and LLVM leaves the
marked object's contents undefined. The word evaluator keeps every register and
every other block, and makes the marked block unreadable until it is written
again.
-/
namespace Klean.Llvm

/-- A marker changes nothing but the contents of the block it names. -/
theorem applyInstr_lifetime {r t : Rt} {name : Option String} {c : Call} {ptr : Val}
    (marker : lifetimeMarker c = some ptr) (scalar : scalarCall c = none)
    (mem : memCall c = none)
    (h : applyInstr r name (.call c) = some t) :
    ∃ p, evalVal r 64 ptr = some p ∧ t = { r with mem := r.mem.forget (blockOf p) } := by
  simp only [applyInstr, scalar, mem] at h
  split at h
  · simp only [marker, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, p, hp, rfl⟩ := h
    exact ⟨p, hp, rfl⟩
  · simp only [marker, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨p, hp, rfl⟩

/-- Forgetting one block keeps every other block. -/
theorem Mem.forget_block_other (m : Mem) {b c : Nat} (apart : c ≠ b) :
    (m.forget b).block? c = m.block? c := by
  have list : ∀ l : List (Nat × Data),
      ((l.map fun x => if x.1 == b then (x.1, { x.2 with
          init := List.replicate x.2.init.length false,
          poison := List.replicate x.2.poison.length false }) else x).find?
        (fun x => x.1 == c)).map Prod.snd = (l.find? (fun x => x.1 == c)).map Prod.snd := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      by_cases hit : x.1 = b
      · have miss : x.1 ≠ c := fun e => apart (e.symm.trans hit)
        simp only [List.map_cons, List.find?_cons, beq_iff_eq, hit, ↓reduceIte,
          beq_false_of_ne (hit ▸ miss)] at ih ⊢
        exact ih
      · simp only [List.map_cons, List.find?_cons, beq_iff_eq, hit, ↓reduceIte] at ih ⊢
        cases x.1 == c
        · exact ih
        · rfl
  exact list m.blocks

end Klean.Llvm
