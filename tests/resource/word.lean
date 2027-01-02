import Solver.Resource.Word

/-! A nested acquisition on narrow counter words: it is exact when the checked
peak fits, and wraps to zero when it does not. -/

open Solver.Core Solver.Resource Solver.Resource.Word

def body : Block := ⟨[.acq 1, .acq 1, .rel 1, .rel 1], [], true, [0], [], []⟩
def nest : Fn := ⟨⟨0, 2, [0], []⟩, [body]⟩
def tree : Tree := .leaf 0 nest

theorem tree_checked : check tree = true := by decide

/-- Two bits hold the peak, so no execution wraps. -/
example (s : Word.State 2) (run : Word.Steps tree ⟨0, [⟨0, 0, body.acts, none⟩]⟩ s) :
    s.count.toNat ≤ 2 :=
  (Word.sound tree_checked (f := 0) (F := nest) (B := body) rfl rfl (c₀ := 0) (by decide)
    (by decide) run).bounded

def thread : Shared.Thread := ⟨0, nest, body, 0⟩

theorem valid : ∀ th ∈ [thread, thread], th.Checked tree := by
  intro th mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
  subst mem
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- Two threads reach at most four units: three bits hold every interleaving. -/
example (s : Word.World 3) (run : Word.SharedSteps tree (Word.start 3 0 [thread, thread]) s) :
    s.count.toNat ≤ 4 :=
  (Word.sound_shared tree_checked valid (by decide) run).bounded

/-- On one bit the second acquisition wraps the word to zero, so a reader of the
counter would see nothing held. The checked peak is 2, which does not fit. -/
example : Word.Steps (w := 1) tree ⟨0, [⟨0, 0, body.acts, none⟩]⟩ ⟨0, [⟨0, 0, [.rel 1, .rel 1], none⟩]⟩ :=
  .tail (.tail (.refl _) (.acq (c := 0) (n := 1))) (.acq (c := 1) (n := 1))

example : ¬ nest.sum.peak < 2 ^ 1 := by decide
