import Solver.Binary.BlockLift

/-! A leaf stub enters a trap with a computed register file. The return
continuation starts from the state supplied by the handler. No assumption
about its result, errno convention or preservation of arguments is implicit. -/
namespace Solver.Binary.Stub
open Solver.Core Solver.Machine.Arch.X86 _root_.X86

inductive Action where
  | reg (r : GPR)
  | imm (v : Val)
  | load (addr : Ea)
  | store (addr : Ea)
  deriving Repr

structure Move where
  size : Size
  reg : GPR
  action : Action
  len : Nat
  deriving Repr

def Move.insn (m : Move) : GraphInsn :=
  let r := Operand.reg m.reg
  let op := match m.action with
    | .reg s => X86.Op.mov m.size r (.reg s)
    | .imm v => .mov m.size r (.imm v)
    | .load ea => .mov m.size r (.mem { ea with lock := false })
    | .store ea => .mov m.size (.mem { ea with lock := false }) r
  .user ⟨op, m.len⟩

def Move.apply (m : Move) (a : State) : State :=
  let c := a.isa
  let nextPC := c.rip + BitVec.ofNat 64 m.len
  let out := match m.action with
    | .reg s => c.setReg m.size m.reg (c.getReg m.size s)
    | .imm v => c.setReg m.size m.reg (Value.trunc m.size v)
    | .load ea => c.setReg m.size m.reg (c.readMem m.size (ea.addr c nextPC))
    | .store ea => c.writeMem m.size (ea.addr c nextPC) (c.getReg m.size m.reg)
  retire a (out.advance m.len)

theorem Move.correct (m : Move) (i : CpuId) (a : State) (live : a.isa.stopped = false) :
    effect m.insn i a = (.tau, m.apply a) := by
  rcases m with ⟨sz, dst, src, len⟩
  cases src <;> simp [effect, insn, apply, step, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.advance] <;> rfl

def shuffle (ms : List Move) (a : State) := ms.foldl (fun s m => m.apply s) a

def entry (ms : List Move) : List GraphInsn := ms.map Move.insn ++ [.trap]

def trace (ms : List Move) (i : CpuId) (a : State) : Trace :=
  List.replicate ms.length .tau ++ [.vis (.syscallEnter i ((shuffle ms a).isa.regs.get .rax).toNat)]

/-- The actual event, argument registers, saved return address, flags and
handler target are determined by the decoded moves and architectural SYSCALL. -/
theorem enters {g : Graph} (ms : List Move) (i : CpuId) (a : State)
    (atPC : chain a.isa.rip (entry ms) ⊆ g)
    (live : a.isa.stopped = false) (enabled : (a.read .efer)[0] = true) :
    Path g i a (trace ms i a) (syscall (shuffle ms a)) := by
  induction ms generalizing a with
  | nil =>
    exact .next (op := .trap) (atPC (by simp [entry, chain])) ⟨live, fun _ => enabled⟩ rfl (.done _)
  | cons m ms ih =>
    rw [trace, List.length_cons, List.replicate_succ, List.cons_append]
    refine .next (op := m.insn) (atPC (by simp [entry, chain])) ⟨live, by simp [Move.insn]⟩
      (m.correct i a live) (ih (m.apply a) ?_ ?_ enabled)
    · unfold Move.apply; cases m.action <;> exact fun _ h => atPC (List.mem_cons_of_mem _ h)
    · unfold Move.apply; cases m.action <;> exact live

theorem trap_frame (ms : List Move) (a : State) :
    let b := Stub.shuffle ms a
    let z := syscall b
    z.isa.rip = b.read .lstar ∧ z.isa.regs.get .rcx = b.isa.rip + 2 ∧
    z.isa.regs.get .r11 = flags b &&& ~~~(0x10000 : Val) ∧
    ∀ r, r ≠ GPR.rcx → r ≠ GPR.r11 → z.isa.regs.get r = b.isa.regs.get r := by
  obtain ⟨_, pc, _, _, cx, saved, _, _, _, _, frame⟩ := Solver.Isa.Syscall.entry_frame (shuffle ms a)
  exact ⟨pc, cx, saved, frame⟩

structure Branch where
  size : Size
  threshold : Val
  cond : Cc
  disp : Val
  cmpLen : Nat
  jumpLen : Nat
  deriving Repr

def Branch.ops (br : Branch) : List GraphInsn :=
  [.user ⟨.bin .cmp br.size (.reg .rax) (.imm br.threshold), br.cmpLen⟩,
   .user ⟨.jcc br.cond br.disp, br.jumpLen⟩]

def Branch.compare (br : Branch) (a : State) : State :=
  let flags := Flags.sub br.size (a.isa.getReg br.size .rax)
    (Value.trunc br.size br.threshold) a.isa.flags
  retire a ((a.isa.setFlags flags).advance br.cmpLen)

def Branch.resume (br : Branch) (a : State) : State :=
  let c := (br.compare a).isa
  let fall := c.rip + BitVec.ofNat 64 br.jumpLen
  retire a (if br.cond.eval c.flags then c.setRipChecked (fall + br.disp) else c.setRip fall)

/-- Exact error test, including signed displacement and noncanonical targets. -/
theorem returns {g : Graph} (br : Branch) (i : CpuId) (a : State)
    (atPC : chain a.isa.rip br.ops ⊆ g) (live : a.isa.stopped = false) :
    Path g i a [.tau, .tau] (br.resume a) := by
  refine .next (op := .user ⟨.bin .cmp br.size (.reg .rax) (.imm br.threshold), br.cmpLen⟩)
    (atPC (by simp [chain, Branch.ops])) ⟨live, by simp⟩ (b := br.compare a) ?_ ?_
  · simp [effect, step, live, wellFormed2, Operand.isMem, Cpu.readOperand, Branch.compare,
      Cpu.advance, Cpu.setRip]
  refine .next (op := .user ⟨.jcc br.cond br.disp, br.jumpLen⟩)
    (atPC (List.mem_cons_of_mem _ (.head _))) ⟨live, by simp⟩ ?_ (.done _)
  have h : (br.compare a).isa.stopped = false := live
  simp [effect, step, h, Branch.resume]
  rfl

def popReturn (a : State) : State :=
  let sp := a.isa.regs.get .rsp
  retire a ((a.isa.setReg .q .rsp (sp + 8)).setRip (a.isa.readMem .q sp))

theorem leafReturn {g : Graph} (i : CpuId) (a : State)
    (atPC : (a.isa.rip.toNat, .user ⟨.ret, 1⟩) ∈ g) (live : a.isa.stopped = false)
    (valid : canonical (a.isa.readMem .q (a.isa.regs.get .rsp)) = true) :
    Path g i a [.tau] (popReturn a) := by
  refine .next atPC ⟨live, by simp⟩ ?_ (.done _)
  simp [effect, step, live, valid, popReturn, Cpu.setRip]

end Solver.Binary.Stub
