import Solver.Machine.Arch.X86

/-! Long-mode repeated string writes on the local virtual byte view.
Source checks precede destination checks for each element. The platform
supplies access policy, translation, coherence and gate validation. -/
namespace Solver.Machine.Arch.X86.Repeat
open Solver.Core _root_.X86

inductive Source where
  | accumulator | memory
  deriving DecidableEq

structure Code where
  src : Source
  size : Size
  deriving DecidableEq

def bytes (k : Code) : List (BitVec 8) :=
  let opcode : BitVec 8 := match k.src with
    | .memory => 0xa4
    | .accumulator => 0xaa
  match k.size with
  | .b => [0xf3, opcode]
  | .w => [0xf3, 0x66, opcode + 1]
  | .d => [0xf3, opcode + 1]
  | .q => [0xf3, 0x48, opcode + 1]

def count (a : State) := (a.isa.regs.get .rcx).toNat

def value (k : Code) (c : Cpu) : Val :=
  match k.src with
  | .accumulator => c.getReg k.size .rax
  | .memory => c.readMem k.size (c.regs.get .rsi)

/-- Read from the current state, including earlier writes to an overlapping range. -/
def store (k : Code) (c : Cpu) : Cpu :=
  let dst := c.regs.get .rdi
  let stride := BitVec.ofNat 64 k.size.bytes
  let delta := if c.flags.df then 0 - stride else stride
  let out := c.writeMem k.size dst (value k c)
  let changed := match k.src with
    | .accumulator => out
    | .memory => out.setReg .q .rsi (c.regs.get .rsi + delta)
  (changed.setReg .q .rdi (dst + delta)).setReg .q .rcx (c.regs.get .rcx - 1)

def iteration (k : Code) (a : State) : State :=
  { a with isa := store k a.isa }

theorem progress (k : Code) (a : State) (h : 0 < count a) :
    count (iteration k a) = count a - 1 ∧
    (iteration k a).isa.rip = a.isa.rip ∧
    (iteration k a).isa.flags = a.isa.flags ∧
    irqEnabled (iteration k a) = irqEnabled a := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · have le : (1 : Val) ≤ a.isa.regs.get .rcx := BitVec.le_def.mpr h
    exact BitVec.toNat_sub_of_le le
  all_goals cases k with | mk src size => cases src <;> rfl

abbrev Check := State → Tlb → VirtAddr → Option Val

structure Policy where
  read : Check
  write : Check
  gate : State → Gate

def checkBytes (check : Check) (sz : Size) (a : State) (tlb : Tlb) (base : Val) :
    Option (VirtAddr × Val) :=
  (List.range sz.bytes).findSome? fun offset =>
    let va := (base + BitVec.ofNat 64 offset).toNat.toUInt64
    (check a tlb va).map fun code => (va, code)

/-- No partial write, even when the source or destination straddles pages. -/
def denied (pol : Policy) (k : Code) (a : State) (tlb : Tlb) : Option (VirtAddr × Val) :=
  let dst := fun _ : Unit => checkBytes pol.write k.size a tlb (a.isa.regs.get .rdi)
  match k.src with
  | .accumulator => dst ()
  | .memory => checkBytes pol.read k.size a tlb (a.isa.regs.get .rsi) <|> dst ()

/-- A successful prefix is restartable at the same instruction address. -/
def prefixState (k : Code) : Nat → State → State
  | 0, a => a
  | n+1, a => prefixState k n (iteration k a)

def permitted (pol : Policy) (k : Code) (tlb : Tlb) : Nat → State → Prop
  | 0, _ => True
  | n+1, a => denied pol k a tlb = none ∧ permitted pol k tlb n (iteration k a)

theorem remaining (k : Code) (n : Nat) (a : State) (h : n ≤ count a) :
    let b := prefixState k n a
    count b = count a - n ∧ b.isa.rip = a.isa.rip ∧ b.isa.stopped = a.isa.stopped ∧
      irqEnabled b = irqEnabled a ∧ b.isa.flags = a.isa.flags ∧ b.mode = a.mode := by
  induction n generalizing a with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have step := (progress k a (by omega)).1
    obtain ⟨eq, rest⟩ := ih (iteration k a) (by omega)
    refine ⟨by rw [prefixState, eq, step]; omega, ?_⟩
    cases k with | mk src size => cases src <;> exact rest

end Solver.Machine.Arch.X86.Repeat

namespace Solver.Machine.Arch.X86.RepeatStore
open Solver.Core _root_.X86

/-- Original write-only interface. STOS never consults the source policy. -/
structure Policy where
  check : State → Tlb → VirtAddr → Option Val
  gate : State → Gate

def Policy.extend (pol : Policy) : Repeat.Policy := ⟨pol.check, pol.check, pol.gate⟩

abbrev code (sz : Size) : Repeat.Code := ⟨.accumulator, sz⟩
abbrev bytes (sz : Size) := Repeat.bytes (code sz)
abbrev count := Repeat.count
abbrev store (sz : Size) := Repeat.store (code sz)
abbrev iteration (sz : Size) := Repeat.iteration (code sz)
abbrev denied (pol : Policy) (sz : Size) := Repeat.denied pol.extend (code sz)
abbrev prefixState (sz : Size) := Repeat.prefixState (code sz)
abbrev permitted (pol : Policy) (sz : Size) := Repeat.permitted pol.extend (code sz)

theorem progress (sz : Size) (a : State) (h : 0 < count a) :
    count (iteration sz a) = count a - 1 ∧
    (iteration sz a).isa.rip = a.isa.rip ∧
    (iteration sz a).isa.flags = a.isa.flags ∧
    irqEnabled (iteration sz a) = irqEnabled a := Repeat.progress (code sz) a h

theorem remaining (sz : Size) (n : Nat) (a : State) (h : n ≤ count a) :
    let b := prefixState sz n a
    count b = count a - n ∧ b.isa.rip = a.isa.rip ∧ b.isa.stopped = a.isa.stopped ∧
      irqEnabled b = irqEnabled a ∧ b.isa.flags = a.isa.flags ∧ b.mode = a.mode := Repeat.remaining (code sz) n a h

end Solver.Machine.Arch.X86.RepeatStore
