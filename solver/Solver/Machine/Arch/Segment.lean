import Solver.Machine.Arch.X86

/-! Register-direct segment transfers in long mode. Selectors are distinct
from the cached bases used by the ISA. Descriptor loads and transitions
which refresh selectors require their own rules. -/
namespace Solver.Machine.Arch.X86.Segment
open Solver.Core _root_.X86

inductive Selector where
  | es | cs | ss | ds | fs | gs
  deriving DecidableEq

def Selector.field : Selector → Nat
  | .es => 0 | .cs => 1 | .ss => 2 | .ds => 3 | .fs => 4 | .gs => 5

structure Context where
  cpu : State
  selectors : Selector → BitVec 16

def platform (p : Platform) : Platform := { X86.platform p with ArchState := Context }

inductive Transfer where
  | selector (s : Selector)
  | read (s : Seg) (wide : Bool)
  | write (s : Seg) (wide : Bool)
  deriving DecidableEq

structure Code where
  op : Transfer
  reg : GPR
  deriving DecidableEq

def base : Seg → MSR
  | .fs => .fsBase | .gs => .gsBase

def view (wide : Bool) (v : Val) : Val := if wide then v else Value.trunc .d v

def Code.value (k : Code) (a : Context) : Val :=
  match k.op with
  | .selector s => (a.selectors s).setWidth 64
  | .read s w => view w (a.cpu.read (base s))
  | .write _ w => view w (a.cpu.isa.regs.get k.reg)

structure Features where
  fsgsbase : Bool
  canonicalBase : Val → Bool

/-- Only successful transfers. Feature absence or CR4.FSGSBASE clear
requires #UD, and a noncanonical base write requires #GP. -/
def Code.allowed (k : Code) (cfg : Features) (a : Context) : Prop :=
  a.cpu.isa.stopped = false ∧
    match k.op with
    | .selector _ => True
    | .read .. => cfg.fsgsbase = true ∧ (a.cpu.cr .cr4)[16] = true
    | .write .. => cfg.fsgsbase = true ∧ (a.cpu.cr .cr4)[16] = true ∧
        cfg.canonicalBase (k.value a) = true

private def rex (r : GPR) (wide : Bool) : List (BitVec 8) :=
  let b := r.index.val / 8
  if wide then [BitVec.ofNat 8 (0x48 + b)]
  else if b = 0 then [] else [0x41]

private def modRM (r : GPR) (field : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (0xc0 + 8 * field + r.index.val % 8)

def Code.bytes (k : Code) : List (BitVec 8) :=
  let r := k.reg
  match k.op with
  | .selector s => rex r false ++ [0x8c, modRM r s.field]
  | .read s w => 0xf3 :: (rex r w ++ [0x0f, 0xae, modRM r (if s = .fs then 0 else 1)])
  | .write s w => 0xf3 :: (rex r w ++ [0x0f, 0xae, modRM r (if s = .fs then 2 else 3)])

def Code.finish (k : Code) (a : Context) : Context :=
  let cpu := a.cpu.isa.advance k.bytes.length
  let b := match k.op with
    | .write s _ => (retire a.cpu cpu).write (base s) (k.value a)
    | _ => retire a.cpu (cpu.setReg .q k.reg (k.value a))
  { a with cpu := b }

def Code.destination (k : Code) : Option GPR :=
  match k.op with
  | .write .. => none
  | _ => some k.reg

def Result (k : Code) (a b : Context) : Prop :=
  b.selectors = a.selectors ∧ b.cpu.mode = a.cpu.mode ∧ b.cpu.frames = a.cpu.frames ∧
  b.cpu.cr = a.cpu.cr ∧ b.cpu.msrFile = a.cpu.msrFile ∧
  b.cpu.systemFlags = a.cpu.systemFlags ∧ b.cpu.isa.flags = a.cpu.isa.flags ∧
  b.cpu.isa.stopped = a.cpu.isa.stopped ∧ b.cpu.shadow = false ∧ b.cpu.isa.mem = a.cpu.isa.mem ∧
  b.cpu.isa.rip = a.cpu.isa.rip + BitVec.ofNat 64 k.bytes.length ∧
  (∀ r, k.destination ≠ some r → b.cpu.isa.regs.get r = a.cpu.isa.regs.get r) ∧
  match k.op with
  | .write s _ => b.cpu.read (base s) = k.value a ∧
      ∀ m, m ≠ base s → b.cpu.read m = a.cpu.read m
  | _ => b.cpu.isa.regs.get k.reg = k.value a ∧ b.cpu.read = a.cpu.read

theorem Code.result (k : Code) (a : Context) : Result k a (k.finish a) := by
  obtain ⟨op, r⟩ := k
  cases op with
  | write s w =>
    cases s <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, rfl, ?_⟩ <;> intro m ne <;> cases m <;> first | rfl | exact absurd rfl ne
  | selector s | read s _ =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro j ne
      exact Regs.get_set_ne _ _ _ _ (fun eq => ne (congrArg some eq))
    · simp [finish, retire, Cpu.setReg, Value.writeView]
    · funext m
      cases m <;> rfl

/-- The next segmented operand sees the written base, even if the
address expression also reads the source register. -/
theorem write_address (s : Seg) (w : Bool) (r : GPR) (a : Context) (ea : Ea) (next : Val) :
    let k : Code := ⟨.write s w, r⟩
    let b := k.finish a
    Ea.addr { ea with seg := some s } b.cpu.isa next =
      k.value a + ea.offset a.cpu.isa next := by
  cases s <;> rfl

theorem write_swapgs (w : Bool) (r : GPR) (a : Context) :
    let k : Code := ⟨.write .gs w, r⟩
    let b := swapgs (k.finish a).cpu
    b.read .kernelGsBase = k.value a ∧ b.read .gsBase = a.cpu.read .kernelGsBase :=
  ⟨rfl, rfl⟩

end Solver.Machine.Arch.X86.Segment
