import Solver.Isa.Serialization
import Solver.Machine.Arch.PlatformRegister

/-! One register instruction at a compiler site on the TSO byte queue.
SERIALIZE drains the issuer's FIFO before it retires. The other
instructions impose no ordering. Selecting and binding the executable
bytes and operands remain separate obligations. -/
namespace Solver.Isa.PlatformRegister
open Solver.Core Solver.Machine Solver.Machine.Arch.X86.PlatformRegister
open EnvSpec Retirement Solver.Isa.Serialization

variable {p : Platform}

def run (src : Source) (i : CpuId) (op : Op) (a b : Arch.X86.State) : Prop :=
  ∃ r, accepts src i op a r ∧ b = finish op a r

def action (p : Platform) (src : Source) (i : CpuId) (op : Op) : Action (tso p) :=
  if op = .serialize then fence i .hwFence (run src i op)
  else { effect := run src i op }

private theorem action_effect (src : Source) (i : CpuId) (op : Op) :
    (action p src i op).effect = run src i op := by
  unfold action fence; split <;> rfl

private theorem action_ready (src : Source) (i : CpuId) (op : Op) (q)
    (drained : op = .serialize → q.stores i = []) : (action p src i op).ready q := by
  unfold action
  split
  · next h => exact drained h
  · trivial

def sim (p : Platform) (site : Asm.Site) (i : CpuId) (op : Op) (actual spec : Source)
    (h : AllAssumptionsHold [responses actual spec]) :
    ForwardSim (machine site i (action p actual i op))
      (machine site i (action p spec i op)) some :=
  Retirement.refine site i (by unfold action; split <;> rfl)
    (fun q => by unfold action; split <;> exact id) (by
    intro a b eff
    rw [action_effect] at eff ⊢
    obtain ⟨r, ok, eq⟩ := eff
    exact ⟨r, accepts_mono h ok, eq⟩)

/-- Canonical bytes and one successful retirement. Memory, store buffers,
translations and other CPUs are unchanged. -/
def Effect (op : Op) (encoding : List (BitVec 8)) : Prop :=
  op.bytes = encoding ∧ ∀ {base : Platform} (site : Asm.Site) (i : CpuId) (src : Source)
    (s : State (tso base)) (r : Reply),
    let a : Arch.X86.State := (s.cpus i).arch
    pending s i = false → (op = .serialize → s.memorySys.stores i = []) →
    accepts src i op a r →
    ∃ t, Steps (machine site i (action base src i op)) s
        (siteTrace site i (action base src i op).label) t ∧
      Result op a (t.cpus i).arch r ∧ pending t i = false ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb ∧
      t.memory = s.memory ∧ t.memorySys = s.memorySys ∧
      ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem effect (op : Op) {encoding : List (BitVec 8)} (enc : op.bytes = encoding) :
    Effect op encoding := by
  refine ⟨enc, ?_⟩
  intro base site i src s r a start drained ok
  refine ⟨_, complete site i (action base src i op) s (finish op a r) start
    (action_ready src i op _ drained) (by rw [action_effect]; exact ⟨r, ok, rfl⟩), ?_⟩
  simp only [put, replaceCpu, pending, ite_true]
  exact ⟨finish_result op a r, trivial, trivial, trivial, trivial, trivial,
    fun j hj => by simp [hj]⟩

/-- An observed SERIALIZE fence had no marker due and an empty issuer FIFO. -/
theorem serialize_step (site : Asm.Site) (i : CpuId) (src : Source) (s t : State (tso p))
    (h : (machine site i (action p src i .serialize)).step s (.vis (.fence i .hwFence)) t) :
    pending s i = false ∧ s.memorySys.stores i = [] := by
  simp only [machine] at h
  split at h
  · obtain ⟨mem, he, _⟩ := h
    simp [marker, mem] at he
  · next free =>
    exact ⟨Bool.eq_false_iff.mpr free, h.1⟩

/-- A faulting precondition admits no issue step. -/
theorem faulting_blocks (site : Asm.Site) (i : CpuId) (src : Source) (op : Op)
    (s t : State (tso p)) (l : Label) (start : pending s i = false)
    (bad : ready op (s.cpus i).arch = false) :
    ¬ (machine site i (action p src i op)).step s l t := by
  intro h
  simp only [machine, start, Bool.false_eq_true, ite_false, action_effect] at h
  obtain ⟨_, _, _, ⟨_, ⟨ok, _⟩, _⟩, _⟩ := h
  rw [bad] at ok
  exact Bool.false_ne_true ok

end Solver.Isa.PlatformRegister
