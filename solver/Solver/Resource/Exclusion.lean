import Solver.Resource.Compose

/-!
# Calls excluded while a counter is held

Replay the complement `K - held` of a counter: an acquisition releases it and a
release acquires it. A forbidden call is `rel K; acq K`. The release cannot
underflow only if the complement is still at least `K`, that is, nothing is
held. The graph semantics and checker are those of `Compose`. The translation
of a program into the complemented graph is not proved here.
-/

namespace Solver.Resource

/-- A function checked with requirement at most `K` reaches a release of `n`
only with a counter of at least `n`, in every execution entered at `K`. -/
theorem release_enabled {t : Tree} (ok : check t = true) {f : Nat} {F : Fn} {B : Block}
    (hf : t.lookup f = some F) (hb : F.blocks[0]? = some B) {K : Nat} (req : F.sum.req ≤ K)
    {c n g b : Nat} {rest : List Act} {k : List Frame}
    (run : Steps t (initial f B K) ⟨c, false, ⟨g, b, .rel n :: rest⟩ :: k⟩) : n ≤ c := by
  refine Nat.le_of_not_lt fun short => ?_
  have failed := (sound ok hf hb req (.tail run (.relShort short))).noUnderflow
  simp at failed

end Solver.Resource
