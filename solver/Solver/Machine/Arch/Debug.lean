import Solver.Machine.Arch.X86

/-! Successful long-mode MOV DR transfers. DR4/5 aliases, fault delivery,
breakpoint matching, virtualization and serialization are separate obligations. -/
namespace Solver.Machine.Arch.X86.Debug
open Solver.Core _root_.X86

inductive Reg where
  | dr0 | dr1 | dr2 | dr3 | dr6 | dr7
  deriving DecidableEq

def Reg.index : Reg → Nat
  | .dr0 => 0 | .dr1 => 1 | .dr2 => 2 | .dr3 => 3 | .dr6 => 6 | .dr7 => 7

abbrev Bank := Reg → Val

structure Context where
  cpu : State
  bank : Bank

def platform (p : Platform) : Platform :=
  { X86.platform p with ArchState := Context }

inductive Move where
  | read (r : Reg)
  | write (r : Reg)

/-- Canonical RCX allocation, with a register-direct ModR/M byte. -/
def Move.bytes : Move → List (BitVec 8)
  | .read r => [0x0f, 0x21, BitVec.ofNat 8 (0xc1 + 8 * r.index)]
  | .write r => [0x0f, 0x23, BitVec.ofNat 8 (0xc1 + 8 * r.index)]

def Move.value (a : Context) : Move → Val
  | .read r => a.bank r
  | .write _ => a.cpu.isa.regs.get .rcx

def Move.event (tag : Reg → Nat) (i : CpuId) (v : Val) : Move → Event
  | .read r => .readSysReg i (tag r) v.toNat.toUInt64
  | .write r => .writeSysReg i (tag r) v.toNat.toUInt64

/-- The platform relates a DR6/DR7 write to its readback value, including
reserved and fixed bits. The event always records the original operand. -/
abbrev Policy := Reg → Val → Val → Val → Prop

def accepted (policy : Policy) (a : Context) (op : Move) (stored : Val) : Prop :=
  a.cpu.mode = .kernel ∧ a.cpu.isa.stopped = false ∧ (a.bank .dr7)[13] = false ∧
  match op with
  | .read r => stored = a.bank r
  | .write r =>
    let v := op.value a
    if r = .dr6 ∨ r = .dr7 then
      v >>> 32 = 0 ∧ stored >>> 32 = 0 ∧ policy r (a.bank r) v stored
    else stored = v

/-- Arithmetic status is undefined. Consume six fresh bits while retaining DF. -/
def advance (s : Cpu) : Cpu :=
  let (v, t) := s.undefVal 6
  (t.setFlags ⟨v[0], v[1], v[2], v[3], v[4], v[5], s.flags.df⟩).advance 3

def finish (a : Context) (op : Move) (stored : Val) : Context :=
  match op with
  | .read r => ⟨retire a.cpu (advance (a.cpu.isa.setReg .q .rcx (a.bank r))), a.bank⟩
  | .write r => ⟨retire a.cpu (advance a.cpu.isa), fun k => if k = r then stored else a.bank k⟩

def Result (a b : Context) (op : Move) (stored : Val) : Prop :=
  b.cpu.isa.rip = a.cpu.isa.rip + 3 ∧ b.cpu.isa.mem = a.cpu.isa.mem ∧
  b.cpu.isa.flags.df = a.cpu.isa.flags.df ∧ irqEnabled b.cpu = irqEnabled a.cpu ∧
  b.cpu.shadow = false ∧ b.cpu.cr = a.cpu.cr ∧ b.cpu.msrFile = a.cpu.msrFile ∧
  match op with
  | .read r => b.bank = a.bank ∧ b.cpu.isa.regs.get .rcx = a.bank r ∧
      ∀ g, g ≠ .rcx → b.cpu.isa.regs.get g = a.cpu.isa.regs.get g
  | .write r => b.cpu.isa.regs = a.cpu.isa.regs ∧ b.bank r = stored ∧
      ∀ k, k ≠ r → b.bank k = a.bank k

theorem finish_result (a : Context) (op : Move) (stored : Val) :
    Result a (finish a op stored) op stored := by
  cases op <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine ⟨rfl, ?_, fun g ne => ?_⟩
    · simp [finish, retire, advance, Cpu.undefVal, Cpu.setReg, Value.writeView]
    · exact Regs.get_set_ne _ _ _ _ (Ne.symm ne)
  · exact ⟨rfl, ite_eq_left rfl, fun _ ne => ite_eq_right ne⟩

theorem general_detect (a : Context) (gd : (a.bank .dr7)[13] = true)
    (policy : Policy) (op : Move) (stored : Val) : ¬accepted policy a op stored := by
  simp [accepted, gd]

end Solver.Machine.Arch.X86.Debug
