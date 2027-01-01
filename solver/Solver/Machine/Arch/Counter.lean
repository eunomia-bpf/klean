import Solver.Machine.Arch.X86

/-! Successful long-mode counter reads. The processor supplies the sample,
including the auxiliary value on RDTSCP. Feature support, valid selectors,
virtualization, counter evolution and fault delivery remain external. -/
namespace Solver.Machine.Arch.X86.Counter
open Solver.Core _root_.X86

inductive Op where
  | rdtsc | rdtscp | rdpmc
  deriving DecidableEq

def Op.bytes : Op → List (BitVec 8)
  | .rdtsc => [0x0f, 0x31]
  | .rdtscp => [0x0f, 0x01, 0xf9]
  | .rdpmc => [0x0f, 0x33]

/-- CR4.TSD restricts timestamp reads. CR4.PCE grants user access to PMCs. -/
def allowed (op : Op) (a : State) : Bool :=
  a.mode == .kernel || match op with
    | .rdpmc => (a.cr .cr4)[8]
    | _ => !(a.cr .cr4)[2]

def selector (op : Op) (a : State) : Option (BitVec 32) :=
  if op = .rdpmc then some ((a.isa.regs.get .rcx).setWidth 32) else none

structure Sample where
  value : Val
  aux : BitVec 32

abbrev Source := CpuId → State → Op → Option (BitVec 32) → Sample → Prop

def accepts (src : Source) (i : CpuId) (op : Op) (a : State) (r : Sample) : Prop :=
  a.isa.stopped = false ∧ allowed op a = true ∧ src i a op (selector op a) r

def responses (actual spec : Source) : Assumption where
  name := "Counter read responses"
  kind := .archPrivilege
  proposition := ∀ i op a r, accepts actual i op a r → accepts spec i op a r

def finish (op : Op) (a : State) (r : Sample) : State :=
  let cpu := (a.isa.setReg .d .rax r.value).setReg .d .rdx (r.value >>> 32)
  let cpu := if op = .rdtscp then cpu.setReg .d .rcx (r.aux.setWidth 64) else cpu
  retire a (cpu.advance op.bytes.length)

def Result (op : Op) (a b : State) (r : Sample) : Prop :=
  b.isa.regs.get .rax = (r.value &&& 0xffffffff) ∧
  b.isa.regs.get .rdx = r.value >>> 32 ∧
  b.isa.regs.get .rcx = (if op = .rdtscp then r.aux.setWidth 64 else a.isa.regs.get .rcx) ∧
  b.isa.rip = a.isa.rip + BitVec.ofNat 64 op.bytes.length ∧
  b.isa.mem = a.isa.mem ∧ flags b = flags a ∧ irqEnabled b = irqEnabled a ∧
  b.shadow = false ∧ b.mode = a.mode ∧ b.cr = a.cr ∧
  ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rcx → b.isa.regs.get g = a.isa.regs.get g

theorem finish_result (op : Op) (a : State) (r : Sample) : Result op a (finish op a r) r := by
  have lo : Value.trunc .d r.value = (r.value &&& 0xffffffff) := rfl
  have high : Value.trunc .d (r.value >>> 32) = r.value >>> 32 := by
    ext i hi
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
    simp [Size.bits]
    grind
  have aux : Value.trunc .d (r.aux.setWidth 64) = r.aux.setWidth 64 := by
    ext i hi
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
    simp [Size.bits]
    grind
  cases op <;>
    simp [Result, finish, retire, Cpu.advance, Cpu.setReg, Value.writeView,
      Regs.get_set_ne, lo, high, aux, flags, irqEnabled]
  all_goals
    intro g ha hd hc
    simp [Regs.get_set_ne, Ne.symm ha, Ne.symm hd, Ne.symm hc]

end Solver.Machine.Arch.X86.Counter
