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

/-! The shared bound is strict. Two threads that each hold one unit and acquire
one more need the value 4, which two bits do not hold. -/

def once : Block := ⟨[.acq 1, .rel 1], [], true, [0], [], []⟩
def one : Fn := ⟨⟨0, 1, [0], []⟩, [once]⟩
def holder : Shared.Thread := ⟨0, one, once, 1⟩
def held (rest : List Act) : List Frame := [⟨0, 0, rest, none⟩]

example : check (.leaf 0 one) = true := by decide

/-- Each thread fits in two bits alone, and the sum of both does not. -/
example : limit 0 [holder] < 2 ^ 2 ∧ ¬ limit 0 [holder, holder] < 2 ^ 2 := by decide

/-- The second acquisition wraps the word of four units to zero. -/
example : SharedSteps (w := 2) (.leaf 0 one) (start 2 0 [holder, holder])
    ⟨0, [held [.rel 1], held [.rel 1]]⟩ :=
  .tail (.tail (.refl _) (.thread [] [held once.acts] (.acq (c := 2) (n := 1))))
    (.thread [held [.rel 1]] [] (.acq (c := 3) (n := 1)))



/-! Every checked action, including restore and set, has a word move. -/

/-- A checked restore is mirrored by a word restore to the saved value. -/
example : ∃ c' : BitVec 4, Word.Step (.leaf 0 nest)
    ⟨0, [⟨0, 0, [.restore], some 2⟩]⟩ ⟨c', [⟨0, 0, [], some 2⟩]⟩ ∧
    c' = BitVec.ofNat 4 2 :=
  have ⟨c', h, eq⟩ := Step.lift (t := .leaf 0 nest) (w := 4)
    (Solver.Resource.Step.restore (t := .leaf 0 nest)
      (c := 0) (f := 0) (b := 0) (r := []) (v := 2) (k := [])) (by decide)
  ⟨c', h, eq rfl⟩

/-- A checked constant set is mirrored by a word set to that constant. -/
example : ∃ c' : BitVec 4, Word.Step (.leaf 0 nest)
    ⟨0, [⟨0, 0, [.set 5], none⟩]⟩ ⟨c', [⟨0, 0, [], none⟩]⟩ ∧
    c' = BitVec.ofNat 4 5 :=
  have ⟨c', h, eq⟩ := Step.lift (t := .leaf 0 nest) (w := 4)
    (Solver.Resource.Step.set (t := .leaf 0 nest)
      (c := 0) (f := 0) (b := 0) (n := 5) (r := []) (v := none) (k := [])) (by decide)
  ⟨c', h, eq rfl⟩

/-- A short release fails and still has a word move to the same stack. -/
example : ∃ c' : BitVec 4, Word.Step (.leaf 0 nest)
    ⟨0, [⟨0, 0, [.rel 3], none⟩]⟩ ⟨c', [⟨0, 0, [], none⟩]⟩ :=
  have ⟨c', h, _⟩ := Step.lift (t := .leaf 0 nest) (w := 4)
    (Solver.Resource.Step.relShort (t := .leaf 0 nest)
      (c := 0) (f := 0) (b := 0) (n := 3) (r := []) (v := none) (k := []) (by decide))
    (by decide)
  ⟨c', h⟩
