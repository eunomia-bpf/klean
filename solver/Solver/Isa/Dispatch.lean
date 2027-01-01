import Solver.Isa.Refinement

/-! Instruction selection for multi-instruction sites. The same lookup
governs execution and specification. For x86, correspondence between this
lookup and linked code is a separate obligation. AArch64 also checks fetch.
Only the last instruction carries the site's compiler marker. -/
namespace Solver.Isa.Dispatch
open Solver.Core EnvSpec Klean.Isa.IsaDischarge

variable {p : Platform}

structure Entry (p : Platform) where
  actual : CpuRule p
  effect : CpuRule p
  sound : ∀ i c l d, actual i c l d → effect i c l d

abbrev Lookup (p : Platform) := CpuId → CpuState p → Option (Entry p)

def issue (lookup : Lookup p) (selectRule : Entry p → CpuRule p) : CpuRule p :=
  fun i c l d => ∃ e, lookup i c = some e ∧ selectRule e i c l d

theorem refine (lookup : Lookup p) (i : CpuId) (c : CpuState p) (l : Label) (d : CpuState p)
    (h : issue lookup Entry.actual i c l d) : issue lookup Entry.effect i c l d := by
  obtain ⟨e, found, step⟩ := h
  exact ⟨e, found, e.sound i c l d step⟩

def simulation (lookup : Lookup p) :
    ForwardSim (CpuRule.machine (issue lookup Entry.actual))
      (CpuRule.machine (issue lookup Entry.effect)) some :=
  CpuRule.refine (refine lookup)

def interior (site : Asm.Site) : Asm.Site := { site with clobbers := [] }

def x86Entry (site : Asm.Site) {op : X86.Instr} {f : X86.Cpu → X86.Cpu}
    (checked : x86 [op] f) : Entry (Machine.Arch.X86.platform p) where
  actual := x86Rule site (X86.step op)
  effect := x86Rule site f
  sound i c l d h := (x86_effect site checked i c l d h).1

def armEntry (site : Asm.Site) {word : BitVec 32} {f : ArmState → ArmState}
    (checked : arm64 word f) : Entry (Machine.Arch.Arm.platform p) where
  actual := armRule site word stepi
  effect := armRule site word f
  sound i c l d h := (arm_effect site checked i c l d h).1

/-- The selector is undefined outside the two PCs and on other CPUs. -/
def pair (pc : CpuState p → BitVec 64) (i : CpuId) (start next : BitVec 64)
    (first last : Entry p) : Lookup p :=
  fun j c => if j ≠ i then none else if pc c = start then some first
    else if pc c = next then some last else none

end Solver.Isa.Dispatch
