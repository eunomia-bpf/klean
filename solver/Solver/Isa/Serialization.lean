import Solver.Isa.Retirement
import Solver.Machine.Arch.Cpuid
import Solver.Machine.Memory

/-! CPU-local ordering at the TSO byte queue. Hardware serialization
requires an empty issuer FIFO. The later compiler marker has no such
effect. Speculation, instruction fetch coherence and byte binding remain
outside the sequential register and store-buffer guarantees. -/
namespace Solver.Isa.Serialization
open Solver.Core Solver.Machine Solver.Machine.Arch.X86.Cpuid
open EnvSpec Retirement

abbrev tso (p : Platform) := Memory.platform (Arch.X86.platform p) .x86Tso

variable {p : Platform}

def fence (i : CpuId) (order : MemOrder)
    (effect : Arch.X86.State → Arch.X86.State → Prop) : Action (tso p) where
  effect := effect
  label := .vis (.fence i order)
  ready q := Memory.fenceReady q i order

/-- Both labels are real steps of the memory semantics. The projection
forgets CPU registers but preserves the physical bytes and every queue. -/
def memorySim (p : Platform) (site : Asm.Site) (i : CpuId) (order : MemOrder) (effect) :
    ForwardSim (machine site i (fence (p := p) i order effect))
      (Memory.semantics (Arch.X86.platform p) .x86Tso) some where
  rel s u := s.memory = u.memory ∧ s.memorySys = u.memorySys
  sim := by
    rintro s l t u ⟨ram, queues⟩ h
    simp only [machine] at h
    split at h
    · obtain ⟨mem, rfl, rfl⟩ := h
      rw [show marker site i = .vis (.fence i .compilerBarrier) by simp [marker, mem]]
      exact ⟨u, Steps.single (Memory.Step.fence u trivial trivial), ram, queues⟩
    · obtain ⟨ready, rfl, b, _, rfl⟩ := h
      change Memory.fenceReady s.memorySys i order at ready
      rw [queues] at ready
      exact ⟨u, Steps.single (Memory.Step.fence u trivial ready), ram, queues⟩

def cpuid (p : Platform) (src : Source) (i : CpuId) : Action (tso p) :=
  fence i .hwFence (Arch.X86.Cpuid.run src i)

def cpuidSim (p : Platform) (site : Asm.Site) (i : CpuId) (actual spec : Source)
    (h : AllAssumptionsHold [responses actual spec]) :
    ForwardSim (machine site i (cpuid p actual i)) (machine site i (cpuid p spec i)) some :=
  Retirement.refine site i rfl (fun _ => id) (by
    rintro a b ⟨live, r, ok, eq⟩
    exact ⟨live, r, h.1 i a r live ok, eq⟩)

/-- Every observed hardware fence has an accepted response for the
original leaf and subleaf. A pending marker or buffered store blocks it. -/
theorem cpuid_step (site : Asm.Site) (i : CpuId) (src : Source) (s t : State (tso p))
    (h : (machine site i (cpuid p src i)).step s (.vis (.fence i .hwFence)) t) :
    let a : Arch.X86.State := (s.cpus i).arch
    pending s i = false ∧ s.memorySys.stores i = [] ∧ a.isa.stopped = false ∧
    ∃ r, accepts src i a r ∧ Result a (t.cpus i).arch r ∧
      t = put s i (finish a r) (site.clobbers.contains "memory") := by
  simp only [machine] at h
  split at h
  · obtain ⟨mem, he, _⟩ := h
    simp [marker, mem] at he
  · next free =>
    obtain ⟨empty, _, _, ⟨live, r, response, rfl⟩, rfl⟩ := h
    refine ⟨Bool.eq_false_iff.mpr free, empty, live, r, response, ?_, rfl⟩
    simp only [put, replaceCpu, ite_true]
    exact finish_result _ r

def CpuidEffect (encoding : List (BitVec 8)) : Prop :=
  bytes = encoding ∧ ∀ {base : Platform} (site : Asm.Site) (i : CpuId) (src : Source)
    (s : State (tso base)) (r : Reply),
    let a : Arch.X86.State := (s.cpus i).arch
    pending s i = false → s.memorySys.stores i = [] → a.isa.stopped = false →
    accepts src i a r →
    ∃ t, Steps (machine site i (cpuid base src i)) s
        (siteTrace site i (.vis (.fence i .hwFence))) t ∧
      Result a (t.cpus i).arch r ∧ pending t i = false ∧
      (t.cpus i).control = (s.cpus i).control ∧ (t.cpus i).tlb = (s.cpus i).tlb ∧
      t.memory = s.memory ∧ t.memorySys = s.memorySys ∧
      ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem cpuid_effect {encoding : List (BitVec 8)} (enc : bytes = encoding) :
    CpuidEffect encoding := by
  refine ⟨enc, ?_⟩
  intro base site i src s r a start empty live response
  refine ⟨_, complete site i (cpuid base src i) s (finish a r) start empty
    ⟨live, r, response, rfl⟩, ?_⟩
  simp only [put, replaceCpu, pending, ite_true]
  exact ⟨finish_result a r, trivial, trivial, trivial, trivial, trivial, fun j hj => by simp [hj]⟩

def mfence (p : Platform) (i : CpuId) (f : X86.Cpu → X86.Cpu) : Action (tso p) :=
  fence i .mfence (x86Action p f).effect

def instr : X86.Instr := ⟨.hintop .mfence, 3⟩

theorem mfence_checked : Klean.Isa.IsaDischarge.x86 [instr] (fun cpu => cpu.advance 3) := by
  apply Klean.Isa.IsaDischarge.x86_one
  intro cpu live
  exact ⟨by simp [instr, X86.step, live, X86.Cpu.advance, X86.Cpu.setRip], live⟩

/-- The sequential ISA equation alone does not grant a fence. Both
sides also synchronize on the TSO readiness predicate. -/
def mfenceSim (p : Platform) (site : Asm.Site) (i : CpuId) :
    ForwardSim (machine site i (mfence p i (X86.step instr)))
      (machine site i (mfence p i (fun cpu => cpu.advance 3))) some :=
  Retirement.refine site i rfl (fun _ => id) (by
    rintro a _ ⟨live, rfl⟩
    exact ⟨live, congrArg (Arch.X86.retire a) (mfence_checked a.isa live).1⟩)

end Solver.Isa.Serialization
