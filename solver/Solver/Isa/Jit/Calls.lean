import Solver.Isa.Jit.Continuation
import Solver.Isa.Bytes

/-! Successful direct calls. Virtual byte access, canonicality in the
upstream ISA and fetched code are local checks. Stack permissions, address
translation and correspondence to a linked executable remain external. -/
namespace Solver.Isa.Jit.Continuation
open Solver.Core EnvSpec

namespace X64
open Solver.Machine.Arch.X86 _root_.X86

abbrev Bytes := List (BitVec 8)

def fetch (a : State) (bs : Bytes) : Prop :=
  ∀ j : Fin bs.length, a.isa.mem.read (a.isa.rip + BitVec.ofNat 64 j.val) = bs[j]

/-- The encoding witness and the decoded length refer to the same bytes. -/
def row (p : Platform) (bs : Bytes) (op : X86.Op) (valid : Cpu → Prop)
    (f : Cpu → Cpu) (label : CpuId → Label)
    (checked : ∀ s, s.stopped = false → valid s → X86.step ⟨op, bs.length⟩ s = f s) :
    Row (platform p) where
  ready a := a.isa.stopped = false ∧ fetch a bs ∧ valid a.isa
  label i _ := label i
  run a := retire a (X86.step ⟨op, bs.length⟩ a.isa)
  update a := retire a (f a.isa)
  correct a h := congrArg (retire a) (checked _ h.1 h.2.2)

def nearReturn (p : Platform) : Row (platform p) :=
  row p [0xc3] .ret (fun s => canonical (s.readMem .q (s.regs.get .rsp)))
    (fun s => (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.readMem .q (s.regs.get .rsp)))
    (fun _ => .tau) (by
      intro s live valid
      simp [X86.step, live, valid, Cpu.setRip])

def direct (p : Platform) (d : BitVec 32) : Link (platform p) where
  pc a := a.isa.rip
  call := row p (0xe8 :: Klean.Isa.bytesOfWith (d.setWidth 64) 4)
    (.call (.rel (d.signExtend 64))) (fun s => canonical (s.rip + 5 + d.signExtend 64))
    (fun s => (s.push .q (s.rip + 5)).setRip (s.rip + 5 + d.signExtend 64))
    (fun _ => .tau) (by
      intro s live valid
      change X86.step ⟨.call (.rel (d.signExtend 64)), 5⟩ s = _
      simp [X86.step, live]; intro h; cases valid.symm.trans h)
  exit := nearReturn p
  next a := a.isa.rip + 5
  saved a := a.isa.readMem .q (a.isa.regs.get .rsp)
  save := by
    intro a _
    simp [row, retire, Cpu.push, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.setReg,
      Value.writeView, readBack]
  resume _ _ := rfl

end X64

namespace A64
open Solver.Machine.Arch.Arm

/-- Every selected word passes the upstream decoder at the instruction PC. -/
def row (p : Platform) (word : BitVec 32) (instr : ArmInst)
    (f : ArmState → ArmState) (label : CpuId → Label)
    (checked : ∀ s, read_err s = .None → exec_inst instr s = f s) : Row (platform p) where
  ready a := read_err a.isa = .None ∧ fetch_inst (read_pc a.isa) a.isa = some word ∧
    decode_raw_inst word = some instr
  label i _ := label i
  run a := { a with isa := stepi a.isa }
  update a := { a with isa := f a.isa }
  correct := by
    intro a h
    rw [Klean.Isa.Arm.stepi_decode h.1 h.2.1 h.2.2, checked _ h.1]

def direct (p : Platform) (d : BitVec 26) (bl ret : BitVec 32) : Link (platform p) where
  pc a := read_pc a.isa
  call := row p bl (.BR (.Uncond_branch_imm { op := 1, imm26 := d }))
    (fun s => write_pc (read_pc s + (d ++ 0#2).signExtend 64)
      (write_gpr 64 30 (read_pc s + 4) s)) (fun _ => .tau) (by intros; rfl)
  exit := row p ret (.BR (.Uncond_branch_reg { opc := 2, op2 := 31, op3 := 0, Rn := 30, op4 := 0 }))
    (fun s => write_pc (read_gpr 64 30 s) s) (fun _ => .tau) (by intros; rfl)
  next a := read_pc a.isa + 4
  saved a := read_gpr 64 30 a.isa
  save := by intro a _; simp [row, state_simp_rules]
  resume := by intro a _; simp [row, state_simp_rules]

end A64
end Solver.Isa.Jit.Continuation
