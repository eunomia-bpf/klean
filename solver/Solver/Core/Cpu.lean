import Solver.Core

namespace Solver.Core

/-- Lift one local CPU rule. Physical propagation, devices and controller
transitions are separate rules in the enclosing machine. -/
abbrev CpuRule (P : Platform) :=
  CpuId → CpuState P → Label → CpuState P → Prop

variable {P : Platform}

def replaceCpu (s : MachineState P) (i : CpuId) (c : CpuState P) : MachineState P :=
  { s with cpus := fun j => if j = i then c else s.cpus j }

theorem replaceCpu_self (s : MachineState P) (i : CpuId) : replaceCpu s i (s.cpus i) = s := by
  have he : (fun j => if j = i then s.cpus i else s.cpus j) = s.cpus := by
    funext j
    split <;> simp_all
  simp [replaceCpu, he]

def CpuRule.machine (R : CpuRule P) : MachineSemantics P where
  step s l t := ∃ i c, R i (s.cpus i) l c ∧ t = replaceCpu s i c

/-- A CPU can stutter while any other CPU retires an instruction. -/
def CpuRule.view (R : CpuRule P) (i : CpuId) : View (machine R) :=
  View.frameLift _ (fun s => s.cpus i) (R i) (by
    rintro s l _ ⟨j, c, h, rfl⟩
    by_cases he : i = j
    · subst j
      exact Or.inr (by simpa [replaceCpu] using h)
    · exact Or.inl (by simp [replaceCpu, he]))

/-- Local effect inclusion lifts with no event hiding, even for fences. -/
def CpuRule.refine {R S : CpuRule P}
    (h : ∀ i c l d, R i c l d → S i c l d) :
    ForwardSim (machine R) (machine S) some where
  rel := Eq
  sim := by
    rintro s l _ _ rfl ⟨i, c, step, rfl⟩
    exact ⟨_, Steps.single (M := machine S) (l := l) ⟨i, c, h _ _ _ _ step, rfl⟩, rfl⟩

theorem CpuRule.refine_steps {R S : CpuRule P}
    (h : ∀ i c l d, R i c l d → S i c l d)
    {s t : MachineState P} {tr : Trace}
    (hs : Steps (machine R) s tr t) : Steps (machine S) s tr t := by
  obtain ⟨_, ht, rfl⟩ := (refine h).sound_steps hs (s₂ := s) rfl
  have he : mapTrace some tr = tr := by
    clear hs ht
    induction tr <;> simp_all [mapTrace]
  exact he ▸ ht

end Solver.Core
