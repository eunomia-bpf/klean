import Solver.Isa.Family
import Solver.Machine.Arch.Debug

namespace Solver.Isa.Debug
open Solver.Core Solver.Machine.Arch.X86.Debug EnvSpec Retirement

variable {p : Platform}

def action (p : Platform) (tag : Reg → Nat) (policy : Policy) (i : CpuId)
    (op : Move) (v : X86.Val) : Action (Machine.Arch.X86.Debug.platform p) where
  label := .vis (op.event tag i v)
  effect a b := v = op.value a ∧ ∃ stored, accepted policy a op stored ∧ b = finish a op stored

/-- A successful transfer at an arbitrary site, with the actual operand on
the visible event. The compiler marker leaves the debug bank unchanged. -/
def Effect (op : Move) (encoding : List (BitVec 8)) : Prop :=
  op.bytes = encoding ∧ ∀ {base : Platform} (site : Asm.Site) (i : CpuId)
    (tag : Reg → Nat) (policy : Policy) (s : State (Machine.Arch.X86.Debug.platform base)) (stored : X86.Val),
    let a : Context := (s.cpus i).arch
    pending s i = false → accepted policy a op stored →
    ∃ t, Steps (family (fun _ => site) i (action base tag policy i op)) s
          (siteTrace site i (.vis (op.event tag i (op.value a)))) t ∧
      Result a (t.cpus i).arch op stored ∧ pending t i = false ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb ∧
      t.memory = s.memory ∧ t.memorySys = s.memorySys ∧
      ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem effect (op : Move) {encoding : List (BitVec 8)} (enc : op.bytes = encoding) :
    Effect op encoding := by
  refine ⟨enc, ?_⟩
  intro base site i tag policy s stored a start ok
  let ops := action base tag policy i op
  have run := complete site i (ops (op.value a)) s (finish a op stored) start trivial
    ⟨rfl, stored, ok, rfl⟩
  refine ⟨_, member_steps (fun _ => site) i ops (op.value a) run, ?_⟩
  simp only [put, replaceCpu, pending, ite_true]
  exact ⟨finish_result a op stored, trivial, trivial, trivial, trivial, trivial,
    fun j hj => by simp [hj]⟩

/-- Inversion at an instruction boundary rules out invented values or
successful transfers without a matching platform response. -/
theorem observed (site : Asm.Site) (i : CpuId) (tag : Reg → Nat) (policy : Policy)
    (op : Move) {s t : State (Machine.Arch.X86.Debug.platform p)} {l : Label}
    (start : pending s i = false)
    (h : (family (fun _ => site) i (action p tag policy i op)).step s l t) :
    let a : Context := (s.cpus i).arch
    l = .vis (op.event tag i (op.value a)) ∧
    ∃ stored, accepted policy a op stored ∧ Result a (t.cpus i).arch op stored ∧
      t = put s i (finish a op stored) (site.clobbers.contains "memory") := by
  obtain ⟨v, step⟩ := h
  simp only [machine, start, Bool.false_eq_true, ite_false] at step
  obtain ⟨_, rfl, _, ⟨rfl, stored, ok, rfl⟩, rfl⟩ := step
  refine ⟨rfl, stored, ok, ?_, rfl⟩
  simp only [put, replaceCpu, ite_true]
  exact finish_result _ op stored

theorem blocked (site : Asm.Site) (i : CpuId) (tag : Reg → Nat) (policy : Policy)
    (op : Move) (s : State (Machine.Arch.X86.Debug.platform p)) (start : pending s i = false)
    (gd : (((s.cpus i).arch : Context).bank .dr7)[13] = true) :
    ∀ l t, ¬(family (fun _ => site) i (action p tag policy i op)).step s l t := by
  intro l t h
  obtain ⟨_, stored, ok, _⟩ := observed site i tag policy op start h
  exact general_detect _ gd policy op stored ok

def writePolicy (actual spec : Policy) : Assumption where
  name := "Debug register write readback"
  kind := .archPrivilege
  proposition := ∀ r old v stored, actual r old v stored → spec r old v stored

/-- Either an operand-labelled privileged transfer or an ordinary ISA
instruction that leaves the debug bank untouched. -/
def mixed (p : Platform) (tag : Reg → Nat) (policy : Policy) (i : CpuId) (op : Move)
    (f : X86.Cpu → X86.Cpu) : Option X86.Val → Action (Machine.Arch.X86.Debug.platform p)
  | some v => action p tag policy i op v
  | none => { effect := fun a b =>
      (x86Action p f).effect a.cpu b.cpu ∧ b.bank = a.bank }

def mixedSim (p : Platform) (sites : Option X86.Val → Asm.Site) (i : CpuId)
    (tag : Reg → Nat) (actual spec : Policy) (op : Move) {instr : X86.Instr} {f}
    (checked : Klean.Isa.IsaDischarge.x86 [instr] f)
    (hold : AllAssumptionsHold [writePolicy actual spec]) :
    ForwardSim (family sites i (mixed p tag actual i op (X86.step instr)))
      (family sites i (mixed p tag spec i op f)) some :=
  familySim sites i (by intro k; cases k <;> rfl) (by intro k; cases k <;> exact fun _ => id) (by
    intro k a b h
    cases k with
    | none =>
      obtain ⟨⟨live, eq⟩, bank⟩ := h
      exact ⟨⟨live, eq.trans (congrArg (Machine.Arch.X86.retire a.cpu)
        (checked a.cpu.isa live).1)⟩, bank⟩
    | some v =>
      obtain ⟨hv, stored, ⟨kernel, live, gd, ok⟩, eq⟩ := h
      refine ⟨hv, stored, ⟨kernel, live, gd, ?_⟩, eq⟩
      cases op with
      | read => exact ok
      | write r =>
        by_cases special : r = .dr6 ∨ r = .dr7
        · simp only [special, ite_true] at ok ⊢
          exact ⟨ok.1, ok.2.1, hold.1 _ _ _ _ ok.2.2⟩
        · simpa only [special, ite_false] using ok)

end Solver.Isa.Debug
