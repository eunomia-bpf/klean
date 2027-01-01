import Solver.Machine.Arch.X86

/-! Successful long-mode CPUID. The platform supplies responses for the
issuing processor and its current state, including dynamic feature bits.
Unsupported leaves, faulting and virtualization policies are external. -/
namespace Solver.Machine.Arch.X86.Cpuid
open Solver.Core _root_.X86

structure Reply where
  eax : BitVec 32
  ebx : BitVec 32
  ecx : BitVec 32
  edx : BitVec 32

abbrev Source := CpuId → State → BitVec 32 → BitVec 32 → Reply → Prop

def request (a : State) : BitVec 32 × BitVec 32 :=
  ((a.isa.regs.get .rax).setWidth 32, (a.isa.regs.get .rcx).setWidth 32)

def accepts (src : Source) (i : CpuId) (a : State) (r : Reply) : Prop :=
  src i a (request a).1 (request a).2 r

def bytes : List (BitVec 8) := [0x0f, 0xa2]

def finish (a : State) (r : Reply) : State :=
  let cpu := (a.isa.setReg .d .rax (r.eax.setWidth 64)).setReg .d .rbx (r.ebx.setWidth 64)
  let cpu := (cpu.setReg .d .rcx (r.ecx.setWidth 64)).setReg .d .rdx (r.edx.setWidth 64)
  retire a (cpu.advance bytes.length)

def Result (a b : State) (r : Reply) : Prop :=
  b.isa.regs.get .rax = r.eax.setWidth 64 ∧ b.isa.regs.get .rbx = r.ebx.setWidth 64 ∧
  b.isa.regs.get .rcx = r.ecx.setWidth 64 ∧ b.isa.regs.get .rdx = r.edx.setWidth 64 ∧
  b.isa.rip = a.isa.rip + 2 ∧ b.isa.mem = a.isa.mem ∧ flags b = flags a ∧
  irqEnabled b = irqEnabled a ∧ b.shadow = false ∧
  ∀ g, g ≠ .rax → g ≠ .rbx → g ≠ .rcx → g ≠ .rdx → b.isa.regs.get g = a.isa.regs.get g

private theorem dword (v : BitVec 32) : Value.trunc .d (v.setWidth 64) = v.setWidth 64 := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp [Size.bits]
  grind

theorem finish_result (a : State) (r : Reply) : Result a (finish a r) r := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  all_goals
    simp [finish, retire, Cpu.advance, Cpu.setReg, Value.writeView, dword,
      Regs.get_set_ne]
  intro g ha hb hc hd
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm hd), Regs.get_set_ne _ _ _ _ (Ne.symm hc),
      Regs.get_set_ne _ _ _ _ (Ne.symm hb), Regs.get_set_ne _ _ _ _ (Ne.symm ha)]

def run (src : Source) (i : CpuId) (a b : State) : Prop :=
  a.isa.stopped = false ∧ ∃ r, accepts src i a r ∧ b = finish a r

/-- Only responses at the actual input leaf and subleaf are required. -/
def responses (actual spec : Source) : Assumption where
  name := "CPUID responses"
  kind := .archPrivilege
  proposition := ∀ i a r, a.isa.stopped = false → accepts actual i a r → accepts spec i a r

end Solver.Machine.Arch.X86.Cpuid
