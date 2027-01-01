import Solver.Binary.Backward
import Solver.Binary.SyscallStub

/-! A descending byte copy selected by an unsigned distance test. The
fall-through path includes the argument shuffle and the final near return. -/
namespace Solver.Binary.Transfer.GuardedCopy
open Solver.Core Solver.Machine.Arch.X86 _root_.X86 Backward

def dst (a : State) := a.isa.regs.get .rdi
def src (a : State) := a.isa.regs.get .rsi
def count (a : State) := (a.isa.regs.get .rdx).toNat
def saved (a : State) := a.isa.readMem .q (a.isa.regs.get .rsp)

structure Inputs (a : State) : Prop where
  order : (src a).toNat ≤ (dst a).toNat
  overlap : (dst a).toNat < (src a).toNat + count a
  bound : (dst a).toNat + count a ≤ 2^64
  slot : ∀ j < 8,
    let q := a.isa.regs.get .rsp + BitVec.ofNat 64 j
    q.toNat < (dst a).toNat ∨ (dst a).toNat + count a ≤ q.toNat
  target : canonical (saved a) = true

structure Result (a z : State) : Prop where
  copied : Copied (dst a) (src a) (count a) a.isa.mem z.isa.mem
  live : z.isa.stopped = false
  pc : z.isa.rip = saved a
  sp : z.isa.regs.get .rsp = a.isa.regs.get .rsp + 8
  value : z.isa.regs.get .rax = dst a
  clear : z.isa.flags.df = false
  empty : z.isa.regs.get .rcx = 0
  di : z.isa.regs.get .rdi = dst a - 1
  si : z.isa.regs.get .rsi = src a - 1
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → r ≠ .rsp →
    z.isa.regs.get r = a.isa.regs.get r

private def lastOp (r : GPR) : Instr :=
  ⟨.lea .q r {base := some r, index := some .rdx, disp := -1}, 5⟩

private def finish : List Insn :=
  [.user ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩, .user ⟨.ret, 1⟩]

def ops (disp : Val) (jumpLen repLen : Nat) : List Insn :=
  [.user ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
   .user ⟨.bin .sub .q (.reg .rax) (.reg .rsi), 3⟩,
   .user ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩,
   .user ⟨.jcc .ae disp, jumpLen⟩,
   .user ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩, .user (lastOp .rdi), .user (lastOp .rsi)] ++
  Backward.ops repLen ++ finish

/-- The subtraction cannot borrow, so the comparison does. The encoded
branch displacement is immaterial on this path. -/
theorem fallthrough (a : State) (h : Inputs a) (f : Flags) :
    Cc.ae.eval (Flags.sub .q (dst a - src a) (a.isa.regs.get .rdx) f) = false := by
  have lt : (dst a - src a).toNat < count a := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h.order)]
    have := h.overlap
    have := h.order
    omega
  simpa [Cc.eval, Flags.sub, Flags.subCF, Value.uval, count] using lt

private theorem advance {g : Graph} {a : State} {op : Instr} {rest : List Insn}
    (hit : chain a.isa.rip (.user op :: rest) ⊆ g) (i : CpuId) (live : a.isa.stopped = false)
    (b : State) (eq : step op a.isa = b.isa) (retired : retire a b.isa = b)
    (pc : b.isa.rip = a.isa.rip + BitVec.ofNat 64 op.len) :
    Path g i a [.tau] b ∧ chain b.isa.rip rest ⊆ g := by
  refine ⟨.next (op := .user op) (hit (.head _)) ⟨live, by simp⟩ ?_ (.done _), ?_⟩
  · simp only [effect, eq, retired]
  · rw [pc]
    exact fun _ h => hit (.tail _ h)

private def write (a : State) (r : GPR) (v : Val) (len : Nat) :=
  retire a ((a.isa.setReg .q r v).advance len)

private theorem last_step (a : State) (r : GPR) (live : a.isa.stopped = false) :
    step (lastOp r) a.isa = (write a r (lastByte (a.isa.regs.get r) (count a)) 5).isa := by
  simp [lastOp, step, live, Ea.offset, Scale.toVal, write, lastByte, count, retire,
    Cpu.setRip, Cpu.advance, BitVec.sub_eq_add_neg]

private theorem prepare {g : Graph} {disp : Val} {jumpLen repLen : Nat}
    (i : CpuId) (a : State) (hit : chain a.isa.rip (ops disp jumpLen repLen) ⊆ g)
    (live : a.isa.stopped = false) (h : Inputs a) :
    ∃ b, Path g i a (List.replicate 7 .tau) b ∧
      chain b.isa.rip (Backward.ops repLen ++ finish) ⊆ g ∧
      b.isa.stopped = false ∧ Backward.Inputs b (dst a) (src a) (count a) ∧
      b.isa.mem = a.isa.mem ∧
      ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → b.isa.regs.get r = a.isa.regs.get r := by
  let n := a.isa.regs.get .rdx
  let b := write a .rax (dst a) 3
  obtain ⟨p₁, h₁⟩ := advance hit i live b (by
    simp [step, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
    rfl) rfl rfl
  let c := retire b (((b.isa.setFlags (Flags.sub .q (dst a) (src a) b.isa.flags)).setReg
    .q .rax (dst a - src a)).advance 3)
  have lb : b.isa.stopped = false := live
  obtain ⟨p₂, h₂⟩ := advance h₁ i lb c (by
    simp [step, lb, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Flags.subResult]
    rfl) rfl rfl
  let d := retire c ((c.isa.setFlags (Flags.sub .q (dst a - src a) n c.isa.flags)).advance 3)
  have lc : c.isa.stopped = false := live
  obtain ⟨p₃, h₃⟩ := advance h₂ i lc d (by
    simp [step, lc, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg]
    rfl) rfl rfl
  let e := retire d (d.isa.advance jumpLen)
  have ld : d.isa.stopped = false := live
  have skip : Cc.ae.eval d.isa.flags = false := fallthrough a h _
  obtain ⟨p₄, h₄⟩ := advance h₃ i ld e (by simp [step, ld, skip]; rfl) rfl rfl
  let f := write e .rcx n 3
  have le : e.isa.stopped = false := live
  obtain ⟨p₅, h₅⟩ := advance h₄ i le f (by
    simp [step, le, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
    rfl) rfl rfl
  let u := write f .rdi (lastByte (dst a) (count a)) 5
  have lf : f.isa.stopped = false := live
  obtain ⟨p₆, h₆⟩ := advance h₅ i lf u (last_step f .rdi lf) rfl rfl
  let v := write u .rsi (lastByte (src a) (count a)) 5
  have lu : u.isa.stopped = false := live
  obtain ⟨p₇, h₇⟩ := advance h₆ i lu v (last_step u .rsi lu) rfl rfl
  refine ⟨v, (((((p₁.append p₂).append p₃).append p₄).append p₅).append p₆).append p₇,
    h₇, live, ⟨rfl, rfl, rfl, h.order, h.bound⟩, rfl, ?_⟩
  intro r ra rc rd rs
  cases r <;> first | rfl | contradiction

/-- All eight bytes of the return word are taken from the entry memory.
Check addresses modulo 2^64, as for the near return itself. -/
theorem saved_eq {a z : State} (h : Inputs a)
    (mem : Copied (dst a) (src a) (count a) a.isa.mem z.isa.mem)
    (sp : z.isa.regs.get .rsp = a.isa.regs.get .rsp) : saved z = saved a := by
  unfold saved
  rw [sp]
  exact Mem.readN_congr _ _ _ 8 (fun j hj => mem.2 _ (h.slot j hj))

theorem execute {g : Graph} {disp : Val} {jumpLen repLen : Nat}
    (i : CpuId) (a : State) (hit : chain a.isa.rip (ops disp jumpLen repLen) ⊆ g)
    (live : a.isa.stopped = false) (h : Inputs a) :
    ∃ z, Path g i a (List.replicate (count a + 12) .tau) z ∧ Result a z := by
  obtain ⟨b, setup, tail, active, input, mem, frame⟩ := prepare i a hit live h
  have mid : chain b.isa.rip (Backward.ops repLen) ⊆ g := by
    intro x hx
    apply tail
    simp only [Backward.ops, chain, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    exact hx.imp_right (Or.imp_right Or.inl)
  obtain ⟨c, body, out⟩ := Backward.execute repLen i b mid active _ _ _ input
  have last : chain c.isa.rip finish ⊆ g := by
    rw [out.pc]
    exact fun _ hx => tail (.tail _ (.tail _ (.tail _ hx)))
  let d := write c .rax (dst a) 4
  obtain ⟨value, ret⟩ := advance last i out.live d (by
    simp [step, out.live, Ea.offset, out.di, BitVec.sub_add_cancel]
    rfl) rfl rfl
  have copied : Copied (dst a) (src a) (count a) a.isa.mem d.isa.mem := mem ▸ out.copied
  have sp : d.isa.regs.get .rsp = a.isa.regs.get .rsp :=
    (out.regs .rsp (by decide) (by decide) (by decide)).trans
      (frame .rsp (by decide) (by decide) (by decide) (by decide))
  have target := saved_eq h copied sp
  have valid : canonical (saved d) = true := by rw [target]; exact h.target
  have done := Stub.leafReturn i d (ret (.head _)) out.live valid
  refine ⟨Stub.popReturn d, ?_, copied, out.live, target, congrArg (· + 8) sp, rfl,
    out.clear, out.empty, out.di, out.si, ?_⟩
  · have path := ((setup.append body).append value).append done
    rw [List.replicate_append_replicate, Nat.add_comm 7, ← List.replicate_succ',
      ← List.replicate_succ'] at path
    exact path
  · intro r ra rc rd rs sp'
    have eq := (out.regs r rc rd rs).trans (frame r ra rc rd rs)
    cases r <;> first | exact eq | contradiction

open Solver.Machine.Image Artifact

def Linked (f : File) (pc : Nat) (xs : Control.Body) (disp : Val) (jumpLen repLen : Nat) : Prop :=
  lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) (ops disp jumpLen repLen)) ∧
  ∃ img, parse f.bytes false = some img ∧
    (∀ before, Bound (layout pc xs) (load img before)) ∧
    ∀ (before : PhysicalMemory) (p : Platform) (s : MachineState (platform p)),
      s.memory = load img before → ∀ (i : CpuId),
      let a : State := (s.cpus i).arch
      a.isa.rip.toNat = pc → a.isa.stopped = false → Inputs a →
      ∃ t, Steps (machine p (fromBytes (layout pc xs))) s (List.replicate (count a + 12) .tau) t ∧
        Result a (t.cpus i).arch

theorem linked {f : File} {img : Image} {r : Mapping} {pc jumpLen repLen : Nat}
    {xs : Control.Body} {disp : Val}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten)
    (decoded : lift (layout pc xs) = some (chain (BitVec.ofNat 64 pc) (ops disp jumpLen repLen))) :
    Linked f pc xs disp jumpLen repLen := by
  obtain ⟨im, parseEq, bound⟩ := installed parsed valid mem extent raw rfl
  refine ⟨decoded, im, parseEq, bound, ?_⟩
  intro before p s loadEq i a start live h
  have pcEq : a.isa.rip = BitVec.ofNat 64 pc := by simp [← start]
  obtain ⟨z, path, result⟩ := execute (disp := disp) (jumpLen := jumpLen) (repLen := repLen)
    (g := chain (BitVec.ofNat 64 pc) (ops disp jumpLen repLen)) i a
    (by rw [pcEq]; exact List.Subset.refl _) live h
  obtain ⟨t, run, exitEq⟩ := path.steps decoded s (loadEq.symm ▸ bound before) rfl
  exact ⟨t, run, exitEq.symm ▸ result⟩

end Solver.Binary.Transfer.GuardedCopy
