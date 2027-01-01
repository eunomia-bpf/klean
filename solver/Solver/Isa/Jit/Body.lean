import Solver.Isa.Jit.Calls

/-! Scalar call bodies. The x86 forms use the register-destination direction,
accumulator immediates, stack slots with a signed byte offset, and short
branches. The frame tracks individual bytes including address wraparound. -/
namespace Solver.Isa.Jit.Continuation.X64
open Solver.Core Solver.Machine.Arch.X86 _root_.X86 EnvSpec

inductive Arithmetic where
  | add | adc | sub | sbb

def Arithmetic.kind : Arithmetic → BinKind
  | .add => .add | .adc => .adc | .sub => .sub | .sbb => .sbb

def Arithmetic.base : Arithmetic → Nat
  | .add => 0 | .adc => 16 | .sub => 40 | .sbb => 24

inductive Input where
  | pair (dst src : GPR)
  | accumulator (imm : BitVec 32)

def Input.dst : Input → GPR
  | .pair r _ => r
  | .accumulator _ => .rax

def Input.src : Input → Operand
  | .pair _ r => .reg r
  | .accumulator v => .imm (v.signExtend 64)

inductive Code where
  | alu (wide : Bool) (fn : Arithmetic) (args : Input)
  | slot (load wide : Bool) (reg : GPR) (off : BitVec 8)
  | branch (cond : Option Cc) (off : BitVec 8)

namespace Code

private def rex (wide : Bool) (reg base : Nat) : Bytes :=
  let v := 64 + (if wide then 8 else 0) + 4 * (reg / 8) + base / 8
  if v = 64 then [] else [BitVec.ofNat 8 v]

private def short : Cc → BitVec 8
  | .o => 0x70 | .no => 0x71 | .b => 0x72 | .ae => 0x73
  | .e => 0x74 | .ne => 0x75 | .be => 0x76 | .a => 0x77
  | .s => 0x78 | .ns => 0x79 | .p => 0x7a | .np => 0x7b
  | .l => 0x7c | .ge => 0x7d | .le => 0x7e | .g => 0x7f

def encode : Code → Bytes
  | .alu w fn (.pair dst src) =>
    let d := dst.index.val
    let r := src.index.val
    rex w d r ++ [BitVec.ofNat 8 (fn.base + 3), BitVec.ofNat 8 (192 + d % 8 * 8 + r % 8)]
  | .alu w fn (.accumulator v) =>
    rex w 0 0 ++ [BitVec.ofNat 8 (fn.base + 5)] ++ Klean.Isa.bytesOfWith (v.setWidth 64) 4
  | .slot load w r d =>
    rex w r.index.val 4 ++ [if load then 0x8b else 0x89,
      BitVec.ofNat 8 (68 + r.index.val % 8 * 8), 0x24, d]
  | .branch cc d => [cc.elim 0xeb short, d]

def size (wide : Bool) : Size := if wide then .q else .d

def op : Code → X86.Op
  | .alu w fn args => .bin fn.kind (size w) (.reg args.dst) args.src
  | .slot load w r d =>
    let m := Operand.mem { base := some .rsp, disp := d.signExtend 64 }
    if load then .mov (size w) (.reg r) m else .mov (size w) m (.reg r)
  | .branch none d => .jmp (.rel (d.signExtend 64))
  | .branch (some cc) d => .jcc cc (d.signExtend 64)

def decode (c : Code) (bs : Bytes) : Option Instr :=
  if bs = c.encode then some ⟨c.op, bs.length⟩ else none

def addr (s : Cpu) (d : BitVec 8) := s.regs.get .rsp + d.signExtend 64

def update (c : Code) (s : Cpu) : Cpu :=
  let next := s.rip + BitVec.ofNat 64 c.encode.length
  match c with
  | .alu w fn args =>
    let z := size w
    let a := s.getReg z args.dst
    let b := s.readOperand z next args.src
    let result := match fn with
      | .add => (Flags.add z a b s.flags, Flags.addResult z a b)
      | .adc => (Flags.adc z a b s.flags.cf s.flags, Flags.adcResult z a b s.flags.cf)
      | .sub => (Flags.sub z a b s.flags, Flags.subResult z a b)
      | .sbb => (Flags.sbb z a b s.flags.cf s.flags, Flags.sbbResult z a b s.flags.cf)
    ((s.setFlags result.1).setReg z args.dst result.2).setRip next
  | .slot load w r d =>
    let a := addr s d
    let z := size w
    if load then (s.setReg z r (s.readMem z a)).setRip next
    else (s.writeMem z a (s.getReg z r)).setRip next
  | .branch cc d =>
    if cc.elim true (fun k => k.eval s.flags) then s.setRipChecked (next + d.signExtend 64)
    else s.setRip next

theorem checked (c : Code) (s : Cpu) (live : s.stopped = false) :
    X86.step ⟨c.op, c.encode.length⟩ s = c.update s := by
  cases c with
  | alu w fn args => cases fn <;> cases args <;> simp only [op, X86.step, live] <;> rfl
  | slot load w r d =>
    cases load <;> simp [op, X86.step, live, update, Cpu.readOperand, Cpu.writeOperand,
      wellFormed2, Operand.isMem, Ea.addr, Ea.offset, addr]
  | branch cc d => cases cc <;> simp only [op, X86.step, live] <;> rfl

theorem decoded {c : Code} {bs : Bytes} {instr : Instr} (h : c.decode bs = some instr)
    (s : Cpu) (live : s.stopped = false) :
    bs = c.encode ∧ X86.step instr s = c.update s := by
  unfold decode at h
  split at h
  · next eq =>
    cases h
    subst bs
    exact ⟨rfl, c.checked s live⟩
  · contradiction

/-- A stopped target stays outside successful dispatch. -/
def bind (p : Platform) (c : Code) (site : Asm.Site) : Row (platform p) :=
  row p c.encode c.op (fun s => (c.update s).stopped = false) c.update (marker site)
    (fun s live _ => (decoded (c := c) (bs := c.encode) (by simp [decode]) s live).2)

def dst : Code → Option GPR
  | .alu _ _ a => some a.dst
  | .slot true _ r _ => some r
  | _ => none

def writes (s : Cpu) : Code → List Word
  | .slot false w _ d => Mem.span (size w) (addr s d)
  | _ => []

private theorem outside (m : Mem) (a v x : Word) (n : Nat)
    (safe : x ∉ (List.range n).map (fun j => a + BitVec.ofNat 64 j)) :
    (m.writeN a v n).read x = m.read x := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map] at safe
    simp only [List.mem_cons, not_or, Function.comp_def, BitVec.add_zero] at safe
    rw [Mem.writeN, ih, Mem.read_write_ne _ _ _ _ safe.1]
    simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.ofNat_one,
      BitVec.add_assoc, BitVec.add_comm 1] using! safe.2

theorem preserved (c : Code) (s : Cpu) (r : GPR) (x : Word)
    (reg : c.dst ≠ some r) (mem : x ∉ writes s c) :
    (c.update s).regs.get r = s.regs.get r ∧ (c.update s).mem.read x = s.mem.read x := by
  cases c with
  | alu w fn a =>
    exact ⟨Regs.get_set_ne _ _ _ _ (fun eq => reg (congrArg some eq)), rfl⟩
  | slot load w g d =>
    cases load
    · exact ⟨rfl, outside _ _ _ _ _ mem⟩
    · exact ⟨Regs.get_set_ne _ _ _ _ (fun eq => reg (congrArg some eq)), rfl⟩
  | branch cc d =>
    simp only [update]
    split
    · unfold Cpu.setRipChecked
      cases h : s.ms <;> split <;> simp [Cpu.halt, h]
    · exact ⟨rfl, rfl⟩

end Code
end Solver.Isa.Jit.Continuation.X64

namespace Solver.Isa.Jit.Continuation.A64
open Solver.Core Solver.Machine.Arch.Arm EnvSpec

/-- Lift a discharged instruction into a call body. The instruction
store must still supply the certified word at this particular PC. -/
def certified (p : Platform) (site : Asm.Site) (word : BitVec 32)
    (f : ArmState → ArmState) (h : Klean.Isa.IsaDischarge.arm64 word f) :
    Row (platform p) where
  ready a := read_err a.isa = .None ∧ fetch_inst (read_pc a.isa) a.isa = some word
  label i _ := marker site i
  run a := { a with isa := stepi a.isa }
  update a := { a with isa := f a.isa }
  correct := by
    intro a ok
    rw [(Klean.Isa.IsaDischarge.arm64_step h a.isa ok.1 ok.2).1]

def branch (p : Platform) (site : Asm.Site) (word : BitVec 32) (inst : Cond_branch_imm_cls) :
    Row (platform p) :=
  row p word (.BR (.Cond_branch_imm inst))
    (fun s => if BR.Cond_branch_imm_inst.condition_holds inst s then
      write_pc (read_pc s + (inst.imm19 ++ 0#2).signExtend 64) s
      else write_pc (read_pc s + 4) s) (marker site) (by intros; rfl)

end Solver.Isa.Jit.Continuation.A64

namespace Solver.Isa.Jit.Continuation
open Solver.Core

/-- Separate the callee's frame obligation from the two hardware updates.
The saved return slot is a real write even after a successful RET. -/
def Framed {p : Platform} {α : Type} (k : Link p) (observe : p.ArchState → α)
    (a : p.ArchState) : Prop :=
  observe (k.call.update a) = observe a ∧ ∀ b, observe (k.exit.update b) = observe b

theorem Framed.restore {p : Platform} {α : Type} {k : Link p} {observe : p.ArchState → α}
    {a b : p.ArchState} (h : Framed k observe a)
    (body : observe b = observe (k.call.update a)) :
    observe (k.exit.update b) = observe a :=
  (h.2 b).trans (body.trans h.1)

namespace X64
open Solver.Machine.Arch.X86 _root_.X86

theorem direct_frame (p : Platform) (d : BitVec 32) (a : State) (r : GPR) (x : Word)
    (hr : r ≠ .rsp) (hx : x ∉ Mem.span .q (a.isa.regs.get .rsp - 8)) :
    Framed (direct p d) (fun s => (s.isa.regs.get r, s.isa.mem.read x)) a := by
  constructor
  · exact Prod.ext (Regs.get_set_ne _ _ _ _ hr.symm) (Code.outside _ _ _ _ _ hx)
  · intro b
    exact Prod.ext (Regs.get_set_ne _ _ _ _ hr.symm) rfl

end X64

namespace A64
open Solver.Machine.Arch.Arm

theorem direct_frame (p : Platform) (d : BitVec 26) (bl ret : BitVec 32)
    (a : State) (r : BitVec 5) (x : Word) (hr : r ≠ 30#5) :
    Framed (direct p d bl ret) (fun s => (read_gpr 64 r s.isa, read_mem x s.isa)) a := by
  simp [Framed, direct, row, state_simp_rules, read_mem_of_w, hr]

end A64
end Solver.Isa.Jit.Continuation
