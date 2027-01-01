import Solver.Machine.Arch.X86

/-! Long-mode table registers. Successful transfers use the local virtual byte
view. Address validity, permissions, translation and faults remain external. -/
namespace Solver.Machine.Arch.X86.Descriptor
open Solver.Core _root_.X86

inductive Table where
  | gdt | idt
  deriving DecidableEq

structure Register where
  limit : BitVec 16
  base : Val
  deriving DecidableEq

structure File where
  core : State
  tables : Table → Register

def platform (p : Platform) : Platform :=
  { X86.platform p with ArchState := File }

def read (m : Mem) (x : Val) : Register :=
  ⟨(m.readSize .w x).setWidth 16, m.readSize .q (x + 2)⟩

def write (m : Mem) (x : Val) (r : Register) : Mem :=
  (m.writeSize .w x (r.limit.setWidth 64)).writeSize .q (x + 2) r.base

theorem roundtrip (m : Mem) (x : Val) (r : Register) :
    read (write m x r) x = r := by
  unfold read write
  rw [readBack]
  congr 1
  simp [Mem.writeSize, Mem.readSize, Size.bytes, Mem.writeN, Mem.readN, BitVec.add_assoc]
  ext i hi
  simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  rw [← BitVec.getLsbD_eq_getElem]
  grind

inductive Transfer where
  | load (table : Table)
  | store (table : Table)

/-- Canonical ModRM addressing through RSI. -/
def Transfer.bytes (op : Transfer) : List (BitVec 8) :=
  [0x0f, 0x01, match op with
    | .load .gdt => 0x16
    | .load .idt => 0x1e
    | .store .gdt => 0x06
    | .store .idt => 0x0e]

def File.address (a : File) : Val := a.core.isa.regs.get .rsi

/-- CR4.UMIP guards user-mode stores of the table registers. -/
def Transfer.enabled (op : Transfer) (a : File) : Prop :=
  a.core.isa.stopped = false ∧
    match op with
    | .load _ => a.core.mode = .kernel
    | .store _ => a.core.mode = .kernel ∨ (a.core.cr .cr4)[11] = false

def Transfer.finish (op : Transfer) (a : File) : File :=
  let cpu := a.core.isa.advance 3
  match op with
  | .load k =>
    ⟨retire a.core cpu, fun j => if j = k then read cpu.mem a.address else a.tables j⟩
  | .store k =>
    ⟨retire a.core { cpu with mem := write cpu.mem a.address (a.tables k) }, a.tables⟩

def Transfer.result (op : Transfer) (a b : File) : Prop :=
  b.core.isa.rip = a.core.isa.rip + 3 ∧ b.core.isa.regs = a.core.isa.regs ∧
  b.core.shadow = false ∧ flags b.core = flags a.core ∧ irqEnabled b.core = irqEnabled a.core ∧
  match op with
  | .load k =>
    b.tables k = read a.core.isa.mem a.address ∧ b.core.isa.mem = a.core.isa.mem ∧
    ∀ j, j ≠ k → b.tables j = a.tables j
  | .store k =>
    b.tables = a.tables ∧ read b.core.isa.mem a.address = a.tables k ∧
    b.core.isa.mem = write a.core.isa.mem a.address (a.tables k)

theorem Transfer.correct (op : Transfer) (a : File) : op.result a (op.finish a) := by
  cases op with
  | load k =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, ite_eq_left rfl, rfl, fun j h => ite_eq_right h⟩
  | store k => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, roundtrip _ _ _, rfl⟩

/-- The limit is inclusive. The complete 16-byte gate must fit. -/
def Register.covers (r : Register) (v : Nat) : Prop :=
  v < 256 ∧ 16 * v + 15 ≤ r.limit.toNat

def Register.slot (r : Register) (v : Nat) : Val := r.base + BitVec.ofNat 64 (16 * v)

end Solver.Machine.Arch.X86.Descriptor
