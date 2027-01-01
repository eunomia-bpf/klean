import Solver.Isa.Refinement
import Solver.Machine.Arch.ProtectionKey

namespace Solver.Isa.ProtectionKey
open Solver.Core Solver.Machine.Arch.X86.ProtectionKey

/-- Canonical bytes and successful retirement. The register event is always
visible. A completed site adds the compiler marker only for a memory
clobber. Binding the bytes and register inputs to a program is separate. -/
def Effect (op : Instruction) (bytes : List (BitVec 8)) : Prop :=
  decode bytes = some op ∧
  ∀ {p : Platform} (tag : Nat) (site : EnvSpec.Asm.Site) (i : CpuId)
    (s : MachineState (keyed p)), ready op (s.cpus i).arch = true →
    let a : Context := (s.cpus i).arch
    let tr := siteTrace site i (.vis (event tag i a op))
    ∃ t, Steps (marked (CpuRule.machine (instruction tag bytes)) site i) s tr t ∧
      Steps (marked (CpuRule.machine (contract tag op)) site i) s tr t ∧
      Result op a (t.cpus i).arch ∧ (t.cpus i).control = (s.cpus i).control ∧
      ∀ j, j ≠ i → t.cpus j = s.cpus j

theorem effect (op : Instruction) {bytes : List (BitVec 8)}
    (enc : decode bytes = some op) : Effect op bytes := by
  refine ⟨enc, ?_⟩
  intro p tag site i s ok a tr
  let t := replaceCpu s i { s.cpus i with arch := finish a op }
  have path : Steps (marked (CpuRule.machine (instruction tag bytes)) site i) s tr t :=
    marked_steps site i ⟨i, _, ⟨op, enc, ok, rfl, rfl⟩, rfl⟩
  obtain ⟨_, spec, rfl⟩ :=
    (markedSim (simulation p tag enc) site i).sound_steps path (s₂ := s) rfl
  have same : mapTrace some tr = tr := by unfold tr siteTrace; split <;> rfl
  rw [same] at spec
  refine ⟨t, path, spec, ?_⟩
  simp only [t, replaceCpu, ite_true]
  exact ⟨finish_result op a, trivial, fun j h => ite_eq_right h⟩

/-- Lift a CPU instruction that leaves PKRU alone onto the same platform.
Memory permissions and the selection of such instructions must be justified
by the enclosing machine. In particular this frame excludes state restore. -/
def preserving {p : Platform} (R : CpuRule (Machine.Arch.X86.platform p)) :
    CpuRule (keyed p) :=
  fun i c l d =>
    let project := fun (x : CpuState (keyed p)) =>
      (⟨(x.arch : Context).toState, x.control, x.tlb, x.pending⟩ :
        CpuState (Machine.Arch.X86.platform p))
    (d.arch : Context).pkru = (c.arch : Context).pkru ∧ R i (project c) l (project d)

/-- Interleave a decoded PKRU operation with an ordinary checked instruction.
Both machines retain the same compiler markers and register events. -/
def mixedSim (p : Platform) (tag : Nat) (site keySite : EnvSpec.Asm.Site) (i : CpuId)
    {op : Instruction} {bytes : List (BitVec 8)} (enc : decode bytes = some op)
    {insn : X86.Instr} {f : X86.Cpu → X86.Cpu}
    (checked : Klean.Isa.IsaDischarge.x86 [insn] f) :
    let mix := fun (key : CpuRule (keyed p)) (step : X86.Cpu → X86.Cpu) =>
      marked (CpuRule.machine fun j c l d =>
        (j = i ∧ key j c l d) ∨ preserving (x86Rule site step) j c l d) keySite i
    ForwardSim (mix (instruction tag bytes) (X86.step insn))
      (mix (contract tag op) f) some := by
  intro mix
  apply markedSim
  apply CpuRule.refine
  rintro j c l d (⟨eq, h⟩ | ⟨frame, h⟩)
  · exact Or.inl ⟨eq, refine enc j c l d h⟩
  · exact Or.inr ⟨frame, (x86_effect site checked j _ l _ h).1⟩

end Solver.Isa.ProtectionKey
