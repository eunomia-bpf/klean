import Solver.Machine.Memory.Leaf

/-! One invocation on predecoded, immutable text. A request can become
pending between any retirements. The masked case includes controller
delivery and return. Faults, external writes and caller steps are out of scope. -/
namespace Solver.Machine.Memory.Leaf
open Solver.Core Solver.Machine Solver.Machine.Arch.X86 Solver.Isa.Jit _root_.X86

abbrev Target (p : Platform) (m : MemoryModel) :=
  Interrupt.platform (Arch.X86.platform { Memory.platform p m with ControlState := Option (List Row) })

variable {p : Platform} {m : MemoryModel}
abbrev Local (p : Platform) (m : MemoryModel) := CpuState (Target p m)
abbrev SystemState (p : Platform) (m : MemoryModel) := MachineState (Target p m)

def arch (c : Local p m) : Arch.X86.State := c.arch
def remaining (c : Local p m) : Option (List Row) := c.control

def advance (c : Local p m) (rows : List Row) : Local p m :=
  let a := arch c
  let (op, next) := match rows with
    | [] => (X64.instr .exit, none)
    | r :: rs => (r.instr, some rs)
  { c with arch := retire a (X86.step op a.isa), control := next }

def cpuStep (c : Local p m) (l : Label) (d : Local p m) : Prop :=
  ∃ rs, remaining c = some rs ∧ l = .tau ∧ d = advance c rs

def machine (i : CpuId) : MachineSemantics (Target p m) where
  step s l t :=
    (∃ d, cpuStep (s.cpus i) l d ∧ t = replaceCpu s i d) ∨
    (∃ dev v, l = .vis (.irqRaise dev v) ∧
      t = { s with irq := Interrupt.Controller.raise s.irq dev v })

def link (s : Cpu) := s.readMem .q (s.regs.get .rsp)

def invariant (finish : Val) (a : Arch.X86.State) (c : Local p m) : Prop :=
  let b := arch c
  b.isa.stopped = false ∧ b.isa.mem = a.isa.mem ∧ irqEnabled b = irqEnabled a ∧
    match remaining c with
    | some rs => rs.all (·.action.safe) = true ∧ b.isa.regs.get .rsp = a.isa.regs.get .rsp ∧
      b.isa.rip + BitVec.ofNat 64 (bytesLeft rs) = finish
    | none => b.isa.rip = link a.isa ∧ b.isa.regs.get .rsp = a.isa.regs.get .rsp + 8

theorem preservation (finish : Val) (a : Arch.X86.State) (valid : canonical (link a.isa))
    (c : Local p m) (l : Label) (d : Local p m) (inv : invariant finish a c)
    (h : cpuStep c l d) : invariant finish a d := by
  obtain ⟨rs, eq, rfl, rfl⟩ := h
  unfold invariant at inv
  rw [eq] at inv
  obtain ⟨live, mem, irq, safe, sp, cursor⟩ := inv
  cases rs with
  | cons r tail =>
    obtain ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨run, same, stack, pc⟩ := linear r ok _ live
    refine ⟨run, same.trans mem, irq, rest, stack.trans sp, ?_⟩
    change (X86.step r.instr (arch c).isa).rip + BitVec.ofNat 64 (bytesLeft tail) = finish
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cursor
  | nil =>
    change (X86.step (X64.instr .exit) (arch c).isa).stopped = false ∧
      (X86.step (X64.instr .exit) (arch c).isa).mem = a.isa.mem ∧ irqEnabled (arch c) = _ ∧
      (X86.step (X64.instr .exit) (arch c).isa).rip = link a.isa ∧
      (X86.step (X64.instr .exit) (arch c).isa).regs.get .rsp = _
    unfold link Cpu.readMem at valid
    simp [X64.instr, X64.operation, X86.step, live, link, Cpu.readMem, valid, Cpu.setReg,
      Value.writeView, mem, irq, sp]
    exact live

def budget (c : Local p m) : Nat :=
  match remaining c with
  | none => 0
  | some rs => rs.length + 1

/-- Only retirements are silent. Controller transitions do not spend
an instruction from the selected invocation. -/
def cost (l : Label) : Nat := if l = .tau then 1 else 0

def Counts (i : CpuId) (M : MachineSemantics (Target p m)) : Prop :=
  ∀ s l t, M.step s l t → cost l + budget (t.cpus i) = budget (s.cpus i)

theorem counts (i : CpuId) : Counts (p := p) (m := m) i (machine i) := by
  rintro s l t (⟨_, ⟨rs, eq, rfl, rfl⟩, rfl⟩ | ⟨_, _, rfl, rfl⟩)
  · unfold budget
    rw [eq]
    cases rs <;> simp [cost, replaceCpu, remaining, advance, Nat.add_comm]
  · simp [cost]

theorem trace_bound {i : CpuId} {M : MachineSemantics (Target p m)} (h : Counts i M)
    {s t : SystemState p m} {tr : Trace} (path : Steps M s tr t) :
    (tr.map cost).sum ≤ budget (s.cpus i) := by
  induction path with
  | refl => simp
  | step first _ ih =>
    rw [← h _ _ _ first, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left ih _

def contract (finish : Val) (i : CpuId) (init : SystemState p m) : Contract (Target p m) where
  pre s := s = init
  rely _ _ := True
  guarantee s t := t.memory = s.memory ∧ t.memorySys = s.memorySys ∧
    t.irq.inService i = s.irq.inService i ∧ (arch (t.cpus i)).isa.mem = (arch (s.cpus i)).isa.mem
  post s := invariant finish (arch (init.cpus i)) (s.cpus i)
  traceSafe tr := (tr.map cost).sum ≤ budget (init.cpus i)

theorem satisfied (finish : Val) (i : CpuId) (init : SystemState p m)
    (start : invariant finish (arch (init.cpus i)) (init.cpus i))
    (valid : canonical (link (arch (init.cpus i)).isa)) :
    ContractSatisfied (machine i) init (contract finish i init) := by
  have all : ∀ s, Reachable (machine i) init s → invariant finish (arch (init.cpus i)) (s.cpus i) := by
    refine View.frameLift_sound (M := machine i) (fun s => s.cpus i) cpuStep ?_ start
      (preservation _ _ valid)
    rintro s l t (⟨d, h, rfl⟩ | ⟨_, _, _, rfl⟩)
    · exact Or.inr (by simpa [replaceCpu] using h)
    · exact Or.inl rfl
  refine ⟨rfl, ?_, all, fun _ _ path => trace_bound (counts i) path⟩
  intro s l t reach h
  have eq := (all t (reach.step h)).2.1.trans (all s reach).2.1.symm
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, eq⟩

/-- A concrete uninterrupted path to the return, independent of scheduling. -/
theorem completes (i : CpuId) (s : SystemState p m) (rs : List Row)
    (start : remaining (s.cpus i) = some rs) :
    ∃ t, Steps (machine i) s (List.replicate (rs.length+1) .tau) t ∧
      remaining (t.cpus i) = none := by
  induction rs generalizing s with
  | nil =>
    refine ⟨_, Steps.single (.inl ⟨_, ⟨[], start, rfl, rfl⟩, rfl⟩), ?_⟩
    simp [replaceCpu, remaining, advance]
  | cons r rs ih =>
    let u := replaceCpu s i (advance (s.cpus i) (r :: rs))
    obtain ⟨t, path, done⟩ := ih u (by simp [u, replaceCpu, remaining, advance])
    rw [List.length_cons, List.replicate_succ]
    exact ⟨t, .step (.inl ⟨_, ⟨_, start, rfl, rfl⟩, rfl⟩) path, done⟩

structure Handlers where
  count : Nat
  gate : Nat → Arch.X86.State → Gate
  badReturn : Nat → Arch.X86.State → Arch.X86.State

def ports (p : Platform) (m : MemoryModel) (h : Handlers) :=
  irqPorts (p := { Memory.platform p m with ControlState := Option (List Row) })
    h.count h.gate h.badReturn

/-- Enable the full controller, including competing deliveries and returns
on any processor. The selected CPU is not excluded by the step rule. -/
def withController (i : CpuId) (h : Handlers) : MachineSemantics (Target p m) where
  step s l t := (machine i).step s l t ∨ Interrupt.Step (ports p m h) s l t

theorem controller_counts (i : CpuId) (h : Handlers) :
    Counts (p := p) (m := m) i (withController i h) := by
  rintro s l t (cpu | irq)
  · exact counts i s l t cpu
  cases irq with
  | raise => simp [cost]
  | @deliverIRQ j _ _ _ | returnIRQ j _ _ _ _ =>
    by_cases eq : i = j <;>
      simp [cost, budget, remaining, Interrupt.deliver, Interrupt.switch, eq, ports, irqPorts]
    all_goals split <;> simp

def maskedContract (finish : Val) (i : CpuId) (h : Handlers) (init : SystemState p m) :=
  { contract finish i init with
    post := fun s => invariant finish (arch (init.cpus i)) (s.cpus i) ∧
      s.irq.inService i = [] ∧ ∀ d v, ¬Interrupt.Deliverable (ports p m h) s i d v }

theorem masked (finish : Val) (i : CpuId) (h : Handlers) (init : SystemState p m)
    (start : invariant finish (arch (init.cpus i)) (init.cpus i))
    (valid : canonical (link (arch (init.cpus i)).isa))
    (off : irqEnabled (arch (init.cpus i)) = false) (normal : init.irq.inService i = []) :
    ContractSatisfied (withController i h) init (maskedContract finish i h init) := by
  let good := fun s : SystemState p m =>
    invariant finish (arch (init.cpus i)) (s.cpus i) ∧ s.irq.inService i = []
  have blocked : ∀ s, good s → ∀ d v, ¬Interrupt.Deliverable (ports p m h) s i d v := by
    intro s g d v ready
    exact Bool.noConfusion ((g.1.2.2.1.trans off).symm.trans ready.2.1)
  have keep : ∀ s l t, good s → (withController i h).step s l t →
      good t ∧ t.memory = s.memory ∧ t.memorySys = s.memorySys := by
    rintro s l t g ((⟨d, cpu, rfl⟩ | ⟨_, _, _, rfl⟩) | irq)
    · have localInv := preservation finish _ valid _ _ _ g.1 cpu
      exact ⟨⟨by simpa [replaceCpu] using localInv, g.2⟩, rfl, rfl⟩
    · exact ⟨g, rfl, rfl⟩
    · refine ⟨?_, Interrupt.memory_frame irq⟩
      cases irq with
      | raise => exact g
      | @deliverIRQ j d v ready =>
        have ne : i ≠ j := by rintro rfl; exact blocked _ g d v ready
        simpa [good, Interrupt.deliver, Interrupt.switch, ne] using g
      | returnIRQ j _ _ _ top =>
        have ne : i ≠ j := by
          rintro rfl
          cases g.2.symm.trans top
        simpa [good, Interrupt.switch, ne] using g
  have all : ∀ s, Reachable (withController i h) init s → good s :=
    Reachable.invariant_induction ⟨start, normal⟩ fun s l t g step => (keep s l t g step).1
  refine ⟨rfl, ?_, fun s r => ⟨(all s r).1, (all s r).2, blocked s (all s r)⟩,
    fun _ _ path => trace_bound (controller_counts i h) path⟩
  intro s l t reach step
  have g := all s reach
  obtain ⟨next, mem, sys⟩ := keep _ _ _ g step
  exact ⟨mem, sys, next.2.trans g.2.symm, next.1.2.1.trans g.1.2.1.symm⟩

abbrev Span := Nat × List UInt8

def accepts (f : Linked.File) (xs : List Span) : Bool :=
  match f.layout 62 with
  | none => false
  | some gs => xs.all fun x => Linked.backed gs x.1 x.2.length &&
    (Image.fetch (Linked.load f gs) x.1 x.2.length == x.2 && check x.2)

def enter (ram : PhysicalMemory) (pc : Nat) (rs : List Row) (i : CpuId)
    (s : SystemState p m) : SystemState p m :=
  let c := s.cpus i
  let a := arch c
  replaceCpu { s with memory := ram } i
    { c with control := some rs, arch := { a with isa := a.isa.setRip (BitVec.ofNat 64 pc) } }

/-- No binding hypothesis. The executable header, segment selection and
predecoded instruction stream are all derived from the same file. -/
def Closed (f : Linked.File) (xs : List Span) : Prop :=
  ∃ gs, f.layout 62 = some gs ∧ ∀ x ∈ xs,
    Linked.backed gs x.1 x.2.length = true ∧
    let ram := Linked.load f gs
    let bs := Image.fetch ram x.1 x.2.length
    bs = x.2 ∧ ∃ rs, body bs.length bs = some rs ∧
      ∀ (q : Platform) (order : MemoryModel) (i : CpuId) (s : SystemState q order),
      (arch (s.cpus i)).isa.stopped = false → canonical (link (arch (s.cpus i)).isa) →
      let finish := BitVec.ofNat 64 x.1 + BitVec.ofNat 64 x.2.length
      let init := enter ram x.1 rs i s
      ContractSatisfied (machine i) init (contract finish i init) ∧
      (∀ h, irqEnabled (arch (init.cpus i)) = false → init.irq.inService i = [] →
        ContractSatisfied (withController i h) init (maskedContract finish i h init)) ∧
      ∃ t, Steps (machine i) init (List.replicate (rs.length+1) .tau) t ∧
        remaining (t.cpus i) = none

private theorem fetched_length (ram : PhysicalMemory) (pc n : Nat) :
    (Image.fetch ram pc n).length = n := by
  induction n generalizing pc <;> simp_all [Image.fetch]

theorem verified (f : Linked.File) (xs : List Span) (ok : accepts f xs = true) :
    Closed f xs := by
  unfold accepts at ok
  split at ok
  · contradiction
  next gs layout =>
    refine ⟨gs, layout, ?_⟩
    intro x mem
    obtain ⟨back, accepted⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok x mem)
    obtain ⟨same, accepted⟩ := Bool.and_eq_true_iff.mp accepted
    have eq := beq_iff_eq.mp same
    refine ⟨back, eq, ?_⟩
    rw [← eq] at accepted
    unfold check at accepted
    split at accepted
    · contradiction
    next rs decoded =>
      refine ⟨rs, decoded, ?_⟩
      intro q order i s live valid finish init
      let a := arch (s.cpus i)
      let b := { a with isa := a.isa.setRip (BitVec.ofNat 64 x.1) }
      have cpu : init.cpus i = { s.cpus i with control := some rs, arch := b } := by
        simp [init, enter, replaceCpu, a, b]
      have start : invariant finish (arch (init.cpus i)) (init.cpus i) := by
        rw [cpu]
        obtain ⟨safe, size⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1
        refine ⟨live, rfl, rfl, safe, rfl, ?_⟩
        rw [beq_iff_eq.mp size, fetched_length]
        rfl
      have target : canonical (link (arch (init.cpus i)).isa) := by
        rw [cpu]
        exact valid
      exact ⟨satisfied finish i init start target, fun h => masked finish i h init start target,
        completes i init rs (by rw [cpu]; rfl)⟩

end Solver.Machine.Memory.Leaf
