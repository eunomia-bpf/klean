import Solver.Machine.Arch.X86

/-! Long-mode REP STOS on the local virtual byte view. The platform
supplies write checks against the current CPU and translation cache.
Physical coherence, other exception classes, interrupt arbitration
between iterations and gate validation remain external. -/
namespace Solver.Machine.Arch.X86.RepeatStore
open Solver.Core _root_.X86

def bytes : Size → List (BitVec 8)
  | .b => [0xf3, 0xaa]
  | .w => [0xf3, 0x66, 0xab]
  | .d => [0xf3, 0xab]
  | .q => [0xf3, 0x48, 0xab]

def count (a : State) := (a.isa.regs.get .rcx).toNat

def store (sz : Size) (c : Cpu) : Cpu :=
  let dst := c.regs.get .rdi
  let stride := BitVec.ofNat 64 sz.bytes
  let next := dst + (if c.flags.df then 0 - stride else stride)
  let out := c.writeMem sz dst (c.getReg sz .rax)
  (out.setReg .q .rdi next).setReg .q .rcx (c.regs.get .rcx - 1)

def iteration (sz : Size) (a : State) : State :=
  { a with isa := store sz a.isa }

theorem progress (sz : Size) (a : State) (h : 0 < count a) :
    count (iteration sz a) = count a - 1 ∧
    (iteration sz a).isa.rip = a.isa.rip ∧
    (iteration sz a).isa.flags = a.isa.flags ∧
    irqEnabled (iteration sz a) = irqEnabled a := by
  refine ⟨?_, rfl, rfl, rfl⟩
  have le : (1 : Val) ≤ a.isa.regs.get .rcx := BitVec.le_def.mpr h
  exact BitVec.toNat_sub_of_le le

/-- A denial supplies the page-fault error code. Check all bytes of
the element before changing any byte, including across a page boundary. -/
structure Policy where
  check : State → Tlb → VirtAddr → Option Val
  gate : State → Gate

def denied (pol : Policy) (sz : Size) (a : State) (tlb : Tlb) : Option (VirtAddr × Val) :=
  (List.range sz.bytes).findSome? fun offset =>
    let va := (a.isa.regs.get .rdi + BitVec.ofNat 64 offset).toNat.toUInt64
    (pol.check a tlb va).map fun code => (va, code)

/-- A successful prefix is restartable at the same instruction address. -/
def prefixState (sz : Size) : Nat → State → State
  | 0, a => a
  | n+1, a => prefixState sz n (iteration sz a)

def permitted (pol : Policy) (sz : Size) (tlb : Tlb) : Nat → State → Prop
  | 0, _ => True
  | n+1, a => denied pol sz a tlb = none ∧ permitted pol sz tlb n (iteration sz a)

theorem remaining (sz : Size) (n : Nat) (a : State) (h : n ≤ count a) :
    let b := prefixState sz n a
    count b = count a - n ∧ b.isa.rip = a.isa.rip ∧ b.isa.stopped = a.isa.stopped ∧
      irqEnabled b = irqEnabled a ∧ b.isa.flags = a.isa.flags ∧ b.mode = a.mode := by
  induction n generalizing a with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have step := (progress sz a (by omega)).1
    obtain ⟨eq, rest⟩ := ih (iteration sz a) (by omega)
    exact ⟨by rw [prefixState, eq, step]; omega, rest⟩

end Solver.Machine.Arch.X86.RepeatStore
