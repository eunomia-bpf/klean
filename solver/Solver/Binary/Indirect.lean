import Solver.Binary.Artifact
import Solver.Certificate.LinkedStep

/-! Straight-line fragments ending at an indirect near call or jump. The
target is read from the fragment's entry state, using the end of the
fragment for RIP-relative addressing. The setup may change other registers
(including RSP) but cannot write data or change an address dependency. -/
namespace Solver.Binary.Indirect
open Solver.Core Solver.Machine.Arch.X86 _root_.X86
open Solver.Certificate.LinkedFlow (Action classify scalar_frame_at)

def inputs : Operand → List GPR
  | .reg r _ => [r]
  | .mem ea => ea.base.toList ++ ea.index.toList
  | .imm _ => []

private def preserves (o : Operand) (d : GPR) : Bool :=
  (inputs o).all fun r => decide (d ≠ r)

private theorem unchanged {o : Operand} {a b : Cpu} (mem : b.mem = a.mem)
    (regs : ∀ r ∈ inputs o, b.regs.get r = a.regs.get r)
    (plain : ∀ ea, o = .mem ea → ea.seg = none) (nr : Val) :
    b.readOperand .q nr o = a.readOperand .q nr o := by
  cases o with
  | imm => rfl
  | reg r h => simp only [Cpu.readOperand, Cpu.getReg, regs r (by simp [inputs])]
  | mem ea =>
    simp only [Cpu.readOperand, Cpu.readMem, mem, Ea.addr_of_no_seg _ _ _ (plain ea rfl),
      Ea.offset]
    cases h : ea.base <;> cases k : ea.index <;>
      simp [inputs, h, k] at regs ⊢ <;> simp_all

private def safe (o : Operand) : Action → Bool
  | .plain d i => i.valid && preserves o d
  | .pop d => preserves o d && preserves o .rsp
  | _ => false

def setup (o : Operand) : Insn → Bool
  | .trap => false
  | .user u =>
    (classify u.op).any fun k =>
      decide (k.op = u.op) && !k.op.lockIllegal && safe o k

private theorem advance {o : Operand} {u : Instr} (ok : setup o (.user u) = true)
    (a : Cpu) (live : a.stopped = false) :
    let b := X86.step u a
    b.mem = a.mem ∧ b.rip = a.rip + BitVec.ofNat 64 u.len ∧ b.stopped = false ∧
      ∀ r ∈ inputs o, b.regs.get r = a.regs.get r := by
  obtain ⟨op, n⟩ := u
  simp only [setup, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  obtain ⟨k, found, ⟨rfl, legal⟩, h⟩ := ok
  clear found
  cases k <;> simp only [safe, Bool.and_eq_true, preserves, List.all_eq_true, decide_eq_true_eq] at h
  case plain d i =>
    obtain ⟨mem, rip, run, _⟩ := scalar_frame_at d d i n a live legal h.1
    exact ⟨mem, rip, run, fun r hr => (scalar_frame_at r d i n a live legal h.1).2.2.2
      (h.2 r hr)⟩
  case pop d =>
    simp only [Action.op, X86.step, live, Bool.false_eq_true, ite_false]
    refine ⟨rfl, rfl, live, fun r hr => ?_⟩
    have hd : d ≠ r := h.1 r hr
    have hs : GPR.rsp ≠ r := h.2 r hr
    simp [Cpu.popValue, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get_set_ne _ _ _ _ hd,
      Regs.get_set_ne _ _ _ _ hs]
  all_goals contradiction

structure Transfer where
  call : Bool
  src : Operand
  len : Nat
  deriving DecidableEq, Repr

def Transfer.op (t : Transfer) : X86.Op :=
  if t.call then .call (.indirect t.src) else .jmp (.indirect t.src)

def Transfer.insn (t : Transfer) : Insn := .user ⟨t.op, t.len⟩

/-- On a noncanonical target the model stops before any stack write.
On success the call saves the continuation at the new stack top. -/
def Result (call : Bool) (dst nr : Val) (b z : Cpu) : Prop :=
  if canonical dst then
    z.stopped = false ∧ z.rip = dst ∧
      if call then z = (b.push .q nr).setRip dst ∧ z.readMem .q (z.regs.get .rsp) = nr
      else z = b.setRip dst
  else z.stopped = true ∧ z.mem = b.mem ∧ z.regs = b.regs

theorem transfer (t : Transfer) (b : Cpu) (live : b.stopped = false)
    (legal : t.op.lockIllegal = false) :
    let nr := b.rip + BitVec.ofNat 64 t.len
    Result t.call (b.readOperand .q nr t.src) nr b (X86.step ⟨t.op, t.len⟩ b) := by
  obtain ⟨c, src, n⟩ := t
  cases c <;> simp only [Transfer.op, Bool.false_eq_true, ite_false, ite_true] at legal ⊢
  all_goals
    simp only [X86.step, live, legal, Bool.false_eq_true, ite_false,
      Cpu.setRipChecked, Result]
    split
    · first | exact ⟨live, rfl, rfl⟩
            | exact ⟨live, rfl, rfl, by simp [Cpu.setRip, Cpu.push, Cpu.setReg,
                Cpu.readMem, Cpu.writeMem, Value.writeView, readBack]⟩
    · cases h : b.ms <;> simp [Cpu.halt, Cpu.stopped, h]

def endPC (pc : Val) (ops : List Insn) : Val :=
  ops.foldl (fun v op => v + BitVec.ofNat 64 op.length) pc

/-- Every step up to the transfer preserves memory and the registers
used to read the target. The last step can alias its own target slot. -/
theorem path {g : Graph} (i : CpuId) (t : Transfer) (ops : List Insn)
    (legal : t.op.lockIllegal = false) (plain : ∀ ea, t.src = .mem ea → ea.seg = none)
    (ok : ops.all (setup t.src) = true)
    (a : State) (live : a.isa.stopped = false)
    (hit : chain a.isa.rip (ops ++ [t.insn]) ⊆ g) :
    let nr := endPC a.isa.rip (ops ++ [t.insn])
    ∃ b z : State, Path g i a (List.replicate ops.length .tau) b ∧
      Path g i b [.tau] z ∧ b.isa.mem = a.isa.mem ∧ b.isa.rip + BitVec.ofNat 64 t.len = nr ∧
      Result t.call (a.isa.readOperand .q nr t.src) nr b.isa z.isa := by
  induction ops generalizing a with
  | nil =>
    refine ⟨a, (effect t.insn i a).2, .done _, .next (op := t.insn) (hit (.head _))
      ⟨live, by simp [Transfer.insn]⟩ rfl (.done _), rfl, rfl, ?_⟩
    exact transfer t a.isa live legal
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    cases op with
    | trap => simp [setup] at ok
    | user u =>
      let b := retire a (X86.step u a.isa)
      obtain ⟨mem, rip, run, regs⟩ := advance ok.1 a.isa live
      have nextPC : b.isa.rip = a.isa.rip + BitVec.ofNat 64 u.len := rip
      have rest : chain b.isa.rip (ops ++ [t.insn]) ⊆ g := by
        rw [nextPC]; exact fun _ h => hit (List.mem_cons_of_mem _ h)
      obtain ⟨c, z, tail, last, same, pc, result⟩ := ih ok.2 b run rest
      dsimp only
      rw [List.length_cons, List.replicate_succ]
      refine ⟨c, z, .next (op := .user u) (hit (.head _)) ⟨live, by simp⟩ rfl tail,
        last, same.trans mem, ?_, ?_⟩
      · rw [nextPC] at pc; exact pc
      · rw [unchanged (b := b.isa) mem regs plain, nextPC] at result
        exact result

def Transfer.valid (t : Transfer) : Bool :=
  !t.op.lockIllegal && match t.src with
  | .reg _ false => true
  | .mem ea => ea.seg.isNone
  | _ => false

def accept (pc size : Nat) (xs : Control.Body) (t : Transfer) : Bool :=
  (lift (layout pc xs)).any fun g =>
    let ops := (g.map Prod.snd).dropLast
    let all := ops ++ [t.insn]
    let start := BitVec.ofNat 64 pc
    t.valid && ops.all (setup t.src) && xs.flatten.length == size &&
      ops.length + 1 == xs.length && endPC start all == BitVec.ofNat 64 (pc + size) &&
      decide (g = chain start all)

open Artifact Solver.Machine.Image

/-- Bind the operand and the exact number of setup steps to executable
bytes. Both paths execute on the same CPU, without interference. -/
def Linked (f : File) (pc size : Nat) (xs : Control.Body) (t : Transfer) : Prop :=
  Installed f pc xs ∧ xs.flatten.length = size ∧
  ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
    let a : State := (s.cpus i).arch
    Bound (layout pc xs) s.memory → a.isa.stopped = false → a.isa.rip.toNat = pc →
    let m := machine p (fromBytes (layout pc xs))
    let nr := BitVec.ofNat 64 (pc + size)
    ∃ b z, Steps m s (List.replicate (xs.length - 1) .tau) b ∧ Steps m b [.tau] z ∧
      let before : State := (b.cpus i).arch
      let after : State := (z.cpus i).arch
      before.isa.mem = a.isa.mem ∧ before.isa.rip + BitVec.ofNat 64 t.len = nr ∧
      Result t.call (a.isa.readOperand .q nr t.src) nr before.isa after.isa

theorem linked {f : File} {img : Image} {r : Mapping} {pc size : Nat}
    {xs : Control.Body} {t : Transfer}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments)
    (extent : r.base ≤ pc ∧ pc + size ≤ r.base + r.len)
    (raw : f.slice (r.off + (pc-r.base)) size = xs.flatten)
    (ok : accept pc size xs t = true) : Linked f pc size xs t := by
  simp only [accept, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Transfer.valid, Bool.not_eq_true'] at ok
  obtain ⟨g, liftOk, ⟨⟨⟨⟨⟨⟨legal, seg⟩, safeOps⟩, len⟩, count⟩, nextPC⟩, eq⟩⟩ := ok
  refine ⟨installed parsed valid mem extent raw len, len, ?_⟩
  intro p s i a bound live start m nr
  have plain : ∀ ea, t.src = .mem ea → ea.seg = none := by
    intro ea h
    simpa [h] using seg
  have rip : a.isa.rip = BitVec.ofNat 64 pc := by rw [← start]; simp
  obtain ⟨u, v, first, last, same, addr, res⟩ := path i t _ legal plain safeOps a live
    (g := g) (by rw [rip, ← eq]; exact List.Subset.refl _)
  obtain ⟨b, steps, atB⟩ := first.steps liftOk s bound rfl
  have frame : b.memory = s.memory := by
    suffices ∀ {x y : MachineState (platform p)} {tr}, Steps m x tr y → y.memory = x.memory from
      this steps
    intro x y tr run
    induction run with
    | refl => rfl
    | step edge _ ih => exact ih.trans (text_preserved edge)
  obtain ⟨z, step, atZ⟩ := last.steps liftOk b (by rw [frame]; exact bound) atB
  rw [rip, nextPC] at addr res
  refine ⟨b, z, ?_, step, ?_⟩
  · rw [← count, Nat.add_sub_cancel]; exact steps
  · dsimp only; rw [atB, atZ]; exact ⟨same, addr, res⟩

end Solver.Binary.Indirect
