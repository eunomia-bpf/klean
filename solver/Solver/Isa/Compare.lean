import Solver.Isa.Dispatch

/-! Register comparisons followed by a conditional move or a borrow mask.
The comparison and the result may have different widths. Register assignment,
immediate materialization and relocations still require compiler evidence. -/
namespace Solver.Isa.Compare
open Solver.Core EnvSpec Klean.Isa.IsaDischarge X86

inductive Consumer where
  | move (cc : Cc) (src : GPR)
  | mask

structure Code where
  width : Size
  left : GPR
  right : GPR
  dst : GPR
  useFlags : Consumer
  firstLen : Nat
  lastLen : Nat

namespace Code

def first (k : Code) : Instr :=
  ⟨.bin .cmp k.width (.reg k.left) (.reg k.right), k.firstLen⟩

def last (k : Code) : Instr :=
  match k.useFlags with
  | .move cc src => ⟨.cmov cc .q k.dst (.reg src), k.lastLen⟩
  | .mask => ⟨.bin .sbb .q (.reg k.dst) (.reg k.dst), k.lastLen⟩

def compareFlags (k : Code) (s : Cpu) : Flags :=
  Flags.sub k.width (s.getReg k.width k.left) (s.getReg k.width k.right) s.flags

def compared (k : Code) (s : Cpu) : Cpu :=
  (s.setFlags (k.compareFlags s)).advance k.firstLen

def consume (k : Code) (s : Cpu) : Cpu :=
  let v := s.getReg .q k.dst
  let t := match k.useFlags with
    | .move cc src => s.setReg .q k.dst (if cc.eval s.flags then s.getReg .q src else v)
    | .mask => (s.setFlags (Flags.sbb .q v v s.flags.cf s.flags)).setReg .q k.dst
        (if s.flags.cf then 0xffffffffffffffff else 0)
  t.advance k.lastLen

theorem cmp_checked (k : Code) : x86 [k.first] k.compared := by
  apply x86_one
  intro s live
  refine ⟨?_, live⟩
  simp only [first, step, live, Bool.false_eq_true, ite_false]
  rfl

private theorem mask_value (v : Val) (b : Bool) :
    Flags.sbbResult .q v v b = if b then 0xffffffffffffffff else 0 := by
  unfold Flags.sbbResult
  rw [BitVec.sub_self]
  cases b <;> rfl

theorem consumer_checked (k : Code) : x86 [k.last] k.consume := by
  apply x86_one
  intro s live
  cases h : k.useFlags <;> simp only [last, consume, h, step, live, Bool.false_eq_true, ite_false]
  · exact ⟨rfl, live⟩
  · refine ⟨?_, live⟩
    simp only [Cpu.readOperand, Cpu.writeOperand, mask_value]
    rfl

theorem checked (k : Code) : x86 [k.first, k.last] (k.consume ∘ k.compared) :=
  x86_append k.cmp_checked k.consumer_checked

def result (k : Code) (s : Cpu) : Val :=
  match k.useFlags with
  | .move cc src => if cc.eval (k.compareFlags s) then s.getReg .q src else s.getReg .q k.dst
  | .mask => if Value.uval k.width (s.getReg k.width k.left) <
      Value.uval k.width (s.getReg k.width k.right) then 0xffffffffffffffff else 0

theorem output (k : Code) (s : Cpu) :
    (k.consume (k.compared s)).regs.get k.dst = k.result s := by
  cases h : k.useFlags <;>
    simp [consume, compared, result, h, Cpu.advance, Cpu.setReg, Cpu.setFlags, Cpu.getReg,
      Value.writeView, compareFlags, Flags.sub, Flags.subCF]

private theorem zero_difference (x y : Val) : x - y = 0#64 ↔ x = y := by
  constructor
  · intro eq
    simpa [eq] using (BitVec.sub_add_cancel x y).symm
  · rintro rfl
    exact BitVec.sub_self _

/-- Recover the unsigned comparison directly on 64-bit source values. -/
theorem move_result (k : Code) (s : Cpu) (cc : Cc) (src : GPR)
    (width : k.width = .q) (move : k.useFlags = .move cc src)
    (cond : cc = .e ∨ cc = .a) :
    let x := (s.regs.get k.left).toNat
    let y := (s.regs.get k.right).toNat
    k.result s = if (if cc = .e then x = y else x > y) then s.regs.get src else s.regs.get k.dst := by
  have trunc (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
  rcases cond with rfl | rfl <;>
    simp [result, move, compareFlags, width, Cpu.getReg, Cc.eval, Flags.sub, Flags.subCF,
      Flags.fromResult, Flags.subResult, Value.uval, Value.isZero, trunc]
  · simp only [zero_difference, BitVec.toNat_inj]
  · simp only [zero_difference]
    grind

open Machine.Arch.X86 Dispatch
variable {p : Platform}

def lookup (k : Code) (site : Asm.Site) (i : CpuId) (start : Val) : Lookup (platform p) :=
  pair (fun c => (c.arch : State).isa.rip) i start (start + BitVec.ofNat 64 k.firstLen)
    (x86Entry (interior site) k.cmp_checked) (x86Entry site k.consumer_checked)

def machine (k : Code) (site : Asm.Site) (i : CpuId) (start : Val) :
    MachineSemantics (platform p) :=
  CpuRule.machine (issue (k.lookup site i start) Entry.actual)

def middle (k : Code) (s : MachineState (platform p)) (i : CpuId) : MachineState (platform p) :=
  let a : State := (s.cpus i).arch
  replaceCpu s i { s.cpus i with arch := retire a (k.compared a.isa) }

theorem first_step (k : Code) (site : Asm.Site) (i : CpuId) (s : MachineState (platform p))
    (live : ((s.cpus i).arch : State).isa.stopped = false) :
    let a : State := (s.cpus i).arch
    let t := k.middle s i
    (k.machine site i a.isa.rip).step s .tau t ∧
      ((t.cpus i).arch : State).isa = k.compared a.isa ∧
      deliverable (t.cpus i).arch = irqEnabled a ∧ (t.cpus i).control = (s.cpus i).control := by
  intro a t
  have eq : step k.first a.isa = k.compared a.isa := (k.cmp_checked a.isa live).1
  refine ⟨⟨i, _, ⟨x86Entry (interior site) k.cmp_checked, ?_, ?_⟩, rfl⟩, ?_⟩
  · simp [lookup, pair, a]
  · change _ ∧ _ ∧ _ = { s.cpus i with arch := retire a (step k.first a.isa) }
    rw [eq]
    exact ⟨live, rfl, rfl⟩
  · simp [t, middle, replaceCpu, deliverable, retire, irqEnabled, a]

/-- Any intervening computation must restore the ISA inputs to the second
instruction. The CPU's software control and interrupt mask are independent. -/
theorem last_step (k : Code) (site : Asm.Site) (i : CpuId) (s : MachineState (platform p))
    (u : Cpu) (live : u.stopped = false)
    (separate : u.rip + BitVec.ofNat 64 k.firstLen ≠ u.rip)
    (resume : ((s.cpus i).arch : State).isa = k.compared u) :
    ∃ t, (k.machine site i u.rip).step s (marker site i) t ∧
      ((t.cpus i).arch : State).isa = k.consume (k.compared u) ∧
      ((t.cpus i).arch : State).isa.regs.get k.dst = k.result u := by
  let a : State := (s.cpus i).arch
  let c := { s.cpus i with arch := retire a (step k.last a.isa) }
  have running : a.isa.stopped = false := by
    rw [show a.isa = k.compared u from resume]
    exact live
  refine ⟨replaceCpu s i c, ⟨i, c, ⟨x86Entry site k.consumer_checked, ?_, running, rfl, rfl⟩, rfl⟩, ?_⟩
  · simp [lookup, pair, resume, compared, Cpu.advance, Cpu.setFlags, separate]
  · have eq : step k.last a.isa = k.consume a.isa := (k.consumer_checked a.isa running).1
    simp only [replaceCpu, ite_true, c, retire, eq]
    rw [show a.isa = k.compared u from resume]
    exact ⟨rfl, k.output u⟩

/-- Neither an early compiler fence nor a different successor can be
chosen by the local instruction machine at a fixed PC. -/
theorem unique (k : Code) (site : Asm.Site) (i : CpuId) (start : Val)
    {s t u : MachineState (platform p)} {l m : Label}
    (a : (k.machine site i start).step s l t)
    (b : (k.machine site i start).step s m u) : l = m ∧ t = u := by
  obtain ⟨j, d, ⟨e, found, one⟩, rfl⟩ := a
  obtain ⟨j', d', ⟨e', found', two⟩, rfl⟩ := b
  have cpu : ∀ j e, k.lookup (p := p) site i start j (s.cpus j) = some e → j = i := by
    intro j e h
    by_cases ne : j = i
    · exact ne
    simp [lookup, pair, ne] at h
  have hj := cpu _ _ found
  have hj' := cpu _ _ found'
  subst j j'
  rw [found] at found'
  cases found'
  simp only [lookup, pair, ne_eq, not_true_eq_false, ite_false] at found
  split at found
  · cases found
    exact ⟨one.2.1.trans two.2.1.symm, congrArg (replaceCpu s i) (one.2.2.trans two.2.2.symm)⟩
  · split at found <;> cases found
    exact ⟨one.2.1.trans two.2.1.symm, congrArg (replaceCpu s i) (one.2.2.trans two.2.2.symm)⟩

def Effect (k : Code) : Prop :=
  x86 [k.first, k.last] (k.consume ∘ k.compared) ∧
  ∀ {base : Platform} (site : Asm.Site) (i : CpuId) (s : MachineState (platform base)),
    let u := ((s.cpus i).arch : State).isa
    u.stopped = false →
    let M := k.machine (p := base) site i u.rip
    ∃ t, Steps M s [.tau, marker site i] t ∧
      (∀ l m v, Steps M s [l, m] v → l = .tau ∧ m = marker site i ∧ v = t) ∧
      ((t.cpus i).arch : State).isa.regs.get k.dst = k.result u

theorem effect (k : Code) (len : BitVec.ofNat 64 k.firstLen ≠ 0) : k.Effect := by
  refine ⟨k.checked, ?_⟩
  intro base site i s u live
  have separate : u.rip + BitVec.ofNat 64 k.firstLen ≠ u.rip := by simpa using len
  obtain ⟨first, eq, _⟩ := k.first_step site i s live
  obtain ⟨t, last, _, out⟩ := k.last_step site i (k.middle s i) u live separate eq
  refine ⟨t, Steps.step first (Steps.single last), ?_, out⟩
  intro l m v path
  cases path with
  | step a tail =>
    obtain ⟨rfl, rfl⟩ := k.unique site i u.rip first a
    cases tail with
    | step b done =>
      cases done
      exact ⟨rfl, k.unique site i u.rip b last⟩

/-- A controller-selected interrupt between the two retirements can
return immediately without losing CF or ZF. This is a concrete execution,
not a guarantee that an arbitrary handler preserves registers or returns. -/
theorem interrupted (k : Code) (site : Asm.Site) (i dev v count : Nat)
    (gate : Nat → State → Gate) (badReturn : Nat → State → State)
    (s : MachineState (Machine.Interrupt.platform (platform p)))
    (live : ((s.cpus i).arch : State).isa.stopped = false)
    (len : BitVec.ofNat 64 k.firstLen ≠ 0)
    (selected : Machine.Interrupt.Deliverable (irqPorts count gate badReturn)
      (k.middle (p := Machine.Interrupt.platform p) s i) i dev v) :
    let u := ((s.cpus i).arch : State).isa
    let ports := irqPorts (p := p) count gate badReturn
    let code := k.machine (p := Machine.Interrupt.platform p) site i u.rip
    let M : MachineSemantics (Machine.Interrupt.platform (platform p)) :=
      ⟨fun a l b => code.step a l b ∨ Machine.Interrupt.Step ports a l b⟩
    ∃ t, Steps M s [.tau, .vis (.irqDeliver i v), .vis (.irqReturn i v), marker site i] t ∧
      ((t.cpus i).arch : State).isa.regs.get k.dst = k.result u := by
  intro u ports code M
  let m := k.middle (p := Machine.Interrupt.platform p) s i
  let h := Machine.Interrupt.deliver ports m i dev v
  let r := Machine.Interrupt.switch h i (ports.resume v (h.cpus i)) (m.irq.inService i)
  obtain ⟨first, eq, _⟩ := k.first_step (p := Machine.Interrupt.platform p) site i s live
  have top : h.irq.inService i = v :: m.irq.inService i := by
    simp [h, Machine.Interrupt.deliver, Machine.Interrupt.switch]
  have back : ((r.cpus i).arch : State).isa = k.compared u := by
    refine Eq.trans ?_ eq
    simp only [r, h, Machine.Interrupt.deliver, Machine.Interrupt.switch, ite_true]
    let a : State := (m.cpus i).arch
    have same := iretq_enter_isa a (gate v a) v
    cases mask : (gate v a).mask <;>
      simp [ports, irqPorts, enter, cli, a, show (gate v (m.cpus i).arch).mask = _ from mask] at same ⊢ <;>
      exact same
  have separate : u.rip + BitVec.ofNat 64 k.firstLen ≠ u.rip := by simpa using len
  obtain ⟨t, last, _, out⟩ := k.last_step (p := Machine.Interrupt.platform p) site i r
    u live separate back
  exact ⟨t, Steps.step (s₂ := m) (Or.inl first)
    (Steps.step (s₂ := h) (Or.inr (.deliverIRQ selected))
      (Steps.step (s₂ := r) (Or.inr (.returnIRQ h i v _ selected.1 top))
        (Steps.single (Or.inl last)))), out⟩

end Code
end Solver.Isa.Compare
