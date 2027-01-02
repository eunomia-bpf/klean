import Solver.Resource

/-! A handler that interrupts a function and itself, and the summaries that do
not qualify as handlers. -/

open Solver.Resource

def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

def work : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]
def irq : Fn := line ⟨0, 2, [0], []⟩ [.acq 2, .rel 2] [0]
def leak : Fn := line ⟨0, 1, [1], []⟩ [.acq 1] [0]
def drop : Fn := line ⟨1, 0, [-1], []⟩ [.rel 1] [0]

def graph : Tree := .fork 2 (.fork 1 (.leaf 0 work) (.leaf 1 irq))
  (.fork 3 (.leaf 2 leak) (.leaf 3 drop))

theorem graph_checked : check graph = true := by decide

example : Nested.balanced irq.sum = true := by decide
example : Nested.balanced leak.sum = false := by decide
example : Nested.balanced drop.sum = false := by decide

def entry (f : Fn) : Block := f.blocks.headD ⟨[], [], false, [], [], []⟩

/- A handler which may end at a constant is not balanced. -/
example : Nested.balanced ⟨0, 0, [0], [3]⟩ = false := rfl

theorem handles : Nested.Handler graph 1 irq (entry irq) := ⟨rfl, rfl, rfl⟩

/-- `work` acquires, is interrupted by `irq`, which acquires and is interrupted
by `irq` again. The counter reaches the sum of the active peaks. -/
theorem twice : Nested.Steps graph (· = 1) [initial 0 (entry work) 0]
    [⟨5, false, [⟨1, 0, [.rel 2], none⟩]⟩, ⟨3, false, [⟨1, 0, [.rel 2], none⟩]⟩,
      ⟨1, false, [⟨0, 0, [.rel 1], none⟩]⟩] := by
  have s0 : Nested.Steps graph (· = 1) [initial 0 (entry work) 0] _ := .refl _
  have s1 := s0.tail (.run .acq)
  have s2 := s1.tail (.interrupt rfl handles)
  have s3 := s2.tail (.run .acq)
  have s4 := s3.tail (.interrupt rfl handles)
  exact s4.tail (.run .acq)

example : Nested.Safe graph 0 work (entry work) 0
    [⟨5, false, [⟨1, 0, [.rel 2], none⟩]⟩, ⟨3, false, [⟨1, 0, [.rel 2], none⟩]⟩,
      ⟨1, false, [⟨0, 0, [.rel 1], none⟩]⟩] :=
  Nested.sound graph_checked rfl rfl (Nat.le_refl _) twice

/-- A handler that has returned leaves the interrupted activation as it was. -/
example : Nested.Steps graph (· = 1) [initial 0 (entry work) 0] [initial 0 (entry work) 0] := by
  have s0 : Nested.Steps graph (· = 1) [initial 0 (entry work) 0] _ := .refl _
  have s1 := s0.tail (.interrupt rfl handles)
  have s2 := s1.tail (.run .acq)
  have s3 := s2.tail (.run (.rel (by decide)))
  have s4 := s3.tail (.run (.ret (F := irq) (B := entry irq) rfl rfl rfl))
  exact s4.tail (.resume rfl)
