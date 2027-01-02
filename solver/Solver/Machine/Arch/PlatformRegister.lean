import Solver.Machine.Arch.X86

/-! Successful long-mode instructions whose only effects are on one CPU's
registers: SERIALIZE, XGETBV, RDRAND, RDSEED, the FS and GS base transfers,
STR and reads of the data segment selectors. Values chosen by the processor,
including selectors held outside this state, arrive through an explicit
response source. Feature support (#UD), virtualization and fault delivery remain
external. Register operands use the canonical 64-bit encodings with RCX. -/
namespace Solver.Machine.Arch.X86.PlatformRegister
open Solver.Core _root_.X86

inductive DataSegment where
  | es | ds | fs | gs
  deriving DecidableEq

inductive Op where
  | serialize | xgetbv | rdrand | rdseed
  | rdfsbase | rdgsbase | wrfsbase | wrgsbase | str
  | readSegment (segment : DataSegment)
  deriving DecidableEq

def Op.bytes : Op → List (BitVec 8)
  | .serialize => [0x0f, 0x01, 0xe8]
  | .xgetbv => [0x0f, 0x01, 0xd0]
  | .rdrand => [0x48, 0x0f, 0xc7, 0xf1]
  | .rdseed => [0x48, 0x0f, 0xc7, 0xf9]
  | .rdfsbase => [0xf3, 0x48, 0x0f, 0xae, 0xc1]
  | .rdgsbase => [0xf3, 0x48, 0x0f, 0xae, 0xc9]
  | .wrfsbase => [0xf3, 0x48, 0x0f, 0xae, 0xd1]
  | .wrgsbase => [0xf3, 0x48, 0x0f, 0xae, 0xd9]
  | .str => [0x48, 0x0f, 0x00, 0xc9]
  | .readSegment .es => [0x8c, 0xc1]
  | .readSegment .ds => [0x8c, 0xd9]
  | .readSegment .fs => [0x8c, 0xe1]
  | .readSegment .gs => [0x8c, 0xe9]

/-- The bits from the top implemented address bit upward agree.
CR4.LA57 selects 57-bit addresses. -/
def canonical (a : State) (v : Val) : Bool :=
  let low := if (a.cr .cr4)[12] then 56 else 47
  (v.sshiftRight low == 0) || (v.sshiftRight low == BitVec.allOnes 64)

/-- Architectural conditions under which retirement does not fault.
CR4 bit 11 is UMIP, bit 16 is FSGSBASE and bit 18 is OSXSAVE. -/
def ready (op : Op) (a : State) : Bool :=
  !a.isa.stopped && match op with
    | .serialize | .rdrand | .rdseed | .readSegment _ => true
    | .xgetbv => (a.cr .cr4)[18]
    | .rdfsbase | .rdgsbase => (a.cr .cr4)[16]
    | .wrfsbase | .wrgsbase => (a.cr .cr4)[16] && canonical a (a.isa.regs.get .rcx)
    | .str => a.mode == .kernel || !(a.cr .cr4)[11]

/-- `none` is the only reply of a deterministic instruction and the failure
reply of RDRAND and RDSEED. -/
abbrev Reply := Option Val

abbrev Source := CpuId → State → Op → Reply → Prop

def accepts (src : Source) (i : CpuId) (op : Op) (a : State) (r : Reply) : Prop :=
  ready op a = true ∧ match op with
    | .rdrand | .rdseed => src i a op r
    | .xgetbv | .str | .readSegment _ => r.isSome = true ∧ src i a op r
    | _ => r = none

def responses (actual spec : Source) : Assumption where
  name := "Register instruction responses"
  kind := .archPrivilege
  proposition := ∀ i op a r, ready op a = true → actual i a op r → spec i a op r

theorem accepts_mono {actual spec : Source}
    (h : AllAssumptionsHold [responses actual spec]) {i op a r}
    (ok : accepts actual i op a r) : accepts spec i op a r := by
  obtain ⟨live, rest⟩ := ok
  refine ⟨live, ?_⟩
  cases op <;> dsimp only at rest ⊢ <;>
    first
      | exact h.1 _ _ _ _ live rest
      | exact ⟨rest.1, h.1 _ _ _ _ live rest.2⟩
      | exact rest

private def selector (v : Val) : Val := (v.setWidth 16).setWidth 64

private def randomFlags (a : State) (ok : Bool) : Flags :=
  { a.isa.flags with cf := ok, pf := false, af := false, zf := false, sf := false, of := false }

private def update (op : Op) (a : State) (r : Reply) : Cpu :=
  let v := r.getD 0
  match op with
  | .serialize => a.isa
  | .xgetbv => (a.isa.setReg .d .rax v).setReg .d .rdx (v >>> 32)
  | .rdrand | .rdseed => (a.isa.setReg .q .rcx v).setFlags (randomFlags a r.isSome)
  | .rdfsbase => a.isa.setReg .q .rcx a.isa.fsBase
  | .rdgsbase => a.isa.setReg .q .rcx a.isa.gsBase
  | .wrfsbase => { a.isa with fsBase := a.isa.regs.get .rcx }
  | .wrgsbase => { a.isa with gsBase := a.isa.regs.get .rcx }
  | .str | .readSegment _ => a.isa.setReg .q .rcx (selector v)

def finish (op : Op) (a : State) (r : Reply) : State :=
  retire a ((update op a r).advance op.bytes.length)

/-- Registers, arithmetic flags and segment bases after each instruction. -/
def Registers (op : Op) (a b : State) (r : Reply) : Prop :=
  let v := r.getD 0
  let regs := a.isa.regs
  match op with
  | .serialize => b.isa.regs = regs
  | .xgetbv => b.isa.regs = (regs.set .rax (v &&& 0xffffffff)).set .rdx (v >>> 32)
  | .rdrand | .rdseed => b.isa.regs = regs.set .rcx v ∧ b.isa.flags.cf = r.isSome ∧
      b.isa.flags.zf = false ∧ b.isa.flags.sf = false ∧ b.isa.flags.of = false ∧
      b.isa.flags.pf = false ∧ b.isa.flags.af = false
  | .rdfsbase => b.isa.regs = regs.set .rcx a.isa.fsBase
  | .rdgsbase => b.isa.regs = regs.set .rcx a.isa.gsBase
  | .wrfsbase => b.isa.regs = regs ∧ b.isa.fsBase = regs.get .rcx
  | .wrgsbase => b.isa.regs = regs ∧ b.isa.gsBase = regs.get .rcx
  | .str | .readSegment _ => b.isa.regs = regs.set .rcx (selector v)

def Result (op : Op) (a b : State) (r : Reply) : Prop :=
  b.isa.rip = a.isa.rip + BitVec.ofNat 64 op.bytes.length ∧
  b.isa.mem = a.isa.mem ∧ b.isa.stopped = a.isa.stopped ∧
  b.mode = a.mode ∧ b.cr = a.cr ∧ b.systemFlags = a.systemFlags ∧
  b.shadow = false ∧ Registers op a b r

theorem finish_result (op : Op) (a : State) (r : Reply) : Result op a (finish op a r) r := by
  have high : Value.trunc .d (r.getD 0 >>> 32) = r.getD 0 >>> 32 := by
    ext i hi
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
    simp [Size.bits]
    grind
  have low : Value.trunc .d (r.getD 0) = (r.getD 0 &&& 0xffffffff) := rfl
  cases op <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;>
    first
      | rfl
      | exact ⟨rfl, rfl⟩
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | (simp only [Registers, finish, update, retire, Cpu.advance, Cpu.setReg,
          Value.writeView, high, low, Bool.false_eq_true, ite_false])

end Solver.Machine.Arch.X86.PlatformRegister
