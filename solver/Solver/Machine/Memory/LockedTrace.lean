import Solver.Machine.Memory.Locked
import Solver.Machine.Memory.Linked
import Solver.ThirdParty.EDSL.Concurrency.TSOWord
import Solver.EndToEnd.Instruction

/-! Fixed executable text with shared, byte-addressed ISA data. CPUs read
the same RAM on dispatch. Interrupts can intervene between retirements.
The word projection describes one access at its actual width. The byte
effect retains overlaps across accesses. -/
namespace Solver.Machine.Memory.Locked
open Solver.Core Solver.Machine _root_.X86
open EDSL.Concurrency.TSOWord (Path lockedWrite_path setMemory)

structure Data where
  ram : Mem
  buffers : CpuId → List (Val × Val)

abbrev base (p : Platform) := Arch.X86.platform { p with
  MemoryState := Data, memoryModel := .x86Tso }

abbrev System (p : Platform) := Interrupt.platform (base p)
abbrev World (p : Platform) := MachineState (System p)
abbrev Ports (p : Platform) := Interrupt.Ports (base p)
abbrev Span := Nat × List UInt8
variable {p : Platform}

def cpu (s : World p) (i : CpuId) : Cpu :=
  let a : Arch.X86.State := (s.cpus i).arch
  { a.isa with mem := (s.memorySys : Data).ram }

def retire (s : World p) (i : CpuId) (t : Cpu) : World p :=
  let a : Arch.X86.State := (s.cpus i).arch
  let d : Data := s.memorySys
  replaceCpu { s with memorySys := { d with ram := t.mem } } i
    { s.cpus i with arch := Arch.X86.retire a t }

def label (c : Code) (i : CpuId) (u : Cpu) (ram : Mem) : Label :=
  .vis (.atomicRMW i (c.addr u).toNat.toUInt64 c.access.bytes (c.old u).toNat.toUInt64
    (ram.readSize c.access (c.addr u)).toNat.toUInt64 .locked)

def ready (s : World p) (i : CpuId) (pc : Nat) : Prop :=
  (cpu s i).rip.toNat = pc ∧ (cpu s i).stopped = false ∧
    (s.memorySys : Data).buffers i = []

/-- The proposal supplies only the start and length. Operands and operation
are read anew at the instruction pointer. -/
def machine (ports : Ports p) (xs : List Span) : MachineSemantics (System p) where
  step s l t := Interrupt.Step ports s l t ∨
    ∃ x ∈ xs, ∃ i c, i < ports.cpuCount ∧ ready s i x.1 ∧
      decode (Image.fetch s.memory x.1 x.2.length) = some c ∧ c.safe (cpu s i) = true ∧
      let u := cpu s i
      let v := X86.step c.instr u
      l = label c i u v.mem ∧ t = retire s i v

def focus (d : Data) (sz : Size) (a : Val) : EDSL.Concurrency.TSOWord.State Val :=
  ⟨fun x => if x = a then some (d.ram.readSize sz a) else none, d.buffers, none⟩

def Atomic (c : Code) (i : CpuId) (s t : World p) : Prop :=
  let u := cpu s i
  let a := c.addr u
  let v := (t.memorySys : Data).ram.readSize c.access a
  Path (focus s.memorySys c.access a)
    [.lock i, .read i a (c.old u), .write i a v, .tau, .unlock i]
    (focus t.memorySys c.access a)

theorem atomic (s : World p) (i : CpuId) (c : Code) (v : Cpu)
    (drain : (s.memorySys : Data).buffers i = []) : Atomic c i s (retire s i v) := by
  let a := c.addr (cpu s i)
  let w := v.mem.readSize c.access a
  let d := focus s.memorySys c.access a
  have eq : focus (retire s i v).memorySys c.access a =
      { d with memory := setMemory d.memory a w } := by
    simp only [d, focus, retire, replaceCpu, w]
    congr 1
    funext x
    by_cases h : x = a <;> simp [setMemory, h]
  unfold Atomic
  dsimp only
  rw [eq]
  exact lockedWrite_path d i a _ w rfl drain (by simp [d, focus, a, Code.old, cpu, Cpu.readMem])

/-- Graph edges specify memory, control and interrupt effects. Failed comparisons keep all bytes and still order the access. -/
def graph (ports : Ports p) (xs : List Span) : MachineSemantics (System p) where
  step s l t := Interrupt.Step ports s l t ∨
    ∃ x ∈ xs, ∃ i c, i < ports.cpuCount ∧ ready s i x.1 ∧ decode x.2 = some c ∧ c.safe (cpu s i) = true ∧
      let u := cpu s i
      let d : Data := t.memorySys
      l = label c i u (c.updated u) ∧ d.ram = c.updated u ∧
      d.ram.read = Solver.Isa.Jit.patch u.mem.read (c.writes u) ∧
      (cpu t i).rip = c.next u ∧ (cpu t i).stopped = false ∧
      (∀ a, a ∉ (c.writes u).map Prod.fst → d.ram.read a = u.mem.read a) ∧
      ((t.cpus i).arch : Arch.X86.State).shadow = false ∧
      Arch.X86.irqEnabled (t.cpus i).arch = Arch.X86.irqEnabled (s.cpus i).arch ∧
      (∀ j, j ≠ i → t.cpus j = s.cpus j) ∧ d.buffers = (s.memorySys : Data).buffers ∧
      t.irq = s.irq ∧ Atomic c i s t

def Checked (mem : PhysicalMemory) (xs : List Span) : Prop :=
  ∀ x ∈ xs, Image.fetch mem x.1 x.2.length = x.2 ∧
    ∃ c, decode x.2 = some c ∧ c.valid = true ∧ c.len = x.2.length

theorem lift_step {ports : Ports p} {xs : List Span} {s t : World p} {l : Label}
    (ok : Checked s.memory xs) (h : (machine ports xs).step s l t) :
    (graph ports xs).step s l t ∧ t.memory = s.memory := by
  rcases h with irq | ⟨x, hx, i, c, onCpu, start, dec, safe, rfl, rfl⟩
  · exact ⟨Or.inl irq, (Interrupt.memory_frame irq).1⟩
  obtain ⟨eq, op, hop, valid, _⟩ := ok x hx
  rw [eq, hop] at dec
  cases dec
  obtain ⟨live, pc, mem⟩ := effect c valid (cpu s i) start.2.1 safe
  refine ⟨Or.inr ⟨x, hx, i, c, onCpu, start, hop, safe, ?_, mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
    atomic s i c _ start.2.2⟩, rfl⟩
  · rw [mem]
  · exact (congrArg Mem.read mem).trans (patch c _)
  · simpa only [cpu, retire, replaceCpu, Arch.X86.retire, ite_true] using pc
  · simpa only [cpu, retire, replaceCpu, Arch.X86.retire, ite_true, Cpu.stopped] using live
  · intro a outside
    exact (congrFun ((congrArg Mem.read mem).trans (patch c _)) a).trans
      (Solver.Isa.Jit.patch_frame _ _ _ outside)
  · simp [retire, replaceCpu, Arch.X86.retire]
  · simp [retire, replaceCpu, Arch.X86.retire, Arch.X86.irqEnabled]
  · intro j other
    simp [retire, replaceCpu, other]

def simulation (ports : Ports p) (xs : List Span) :
    ForwardSim (machine ports xs) (graph ports xs) some where
  rel s t := s = t ∧ Checked s.memory xs
  sim := by
    rintro s l t _ ⟨rfl, ok⟩ h
    obtain ⟨edge, same⟩ := lift_step ok h
    exact ⟨t, Steps.single edge, rfl, same.symm ▸ ok⟩

def contract (ports : Ports p) (xs : List Span) (init : World p) : Contract (System p) where
  pre s := Checked s.memory xs
  post s := Checked s.memory xs ∧ Reachable (graph ports xs) init s
  rely _ _ := True
  guarantee s t := ∀ l, (machine ports xs).step s l t → (graph ports xs).step s l t
  traceSafe tr := ∃ t, Steps (graph ports xs) init tr t

theorem satisfied (ports : Ports p) (xs : List Span) (s : World p) (ok : Checked s.memory xs) :
    ContractSatisfied (machine ports xs) s (contract ports xs s) := by
  have transfer : ∀ {tr t}, Steps (machine ports xs) s tr t →
      Checked t.memory xs ∧ Steps (graph ports xs) s tr t := by
    intro tr t pathIn
    obtain ⟨_, path, rfl, bound⟩ := (simulation ports xs).sound_steps pathIn (s₂ := s) ⟨rfl, ok⟩
    have eq : mapTrace some tr = tr := by clear path pathIn; induction tr <;> simp_all [mapTrace]
    exact ⟨bound, eq ▸ path⟩
  exact ⟨ok, fun _ _ _ ⟨_, pathIn⟩ _ _ h => (lift_step (transfer pathIn).1 h).1,
    fun _ ⟨tr, pathIn⟩ => ⟨(transfer pathIn).1, tr, (transfer pathIn).2⟩,
    fun _ t pathIn => ⟨t, (transfer pathIn).2⟩⟩

def check (bs : List UInt8) : Bool :=
  match decode bs with
  | some c => c.valid && c.len == bs.length
  | none => false

def accepts (f : Linked.File) (xs : List Span) : Bool :=
  match f.layout 62 with
  | none => false
  | some gs => xs.all fun x => Linked.backed gs x.1 x.2.length &&
    (Image.fetch (Linked.load f gs) x.1 x.2.length == x.2 && check x.2)

def Enabled (ports : Ports p) (xs : List Span) (s : World p) : Prop :=
  ∀ x ∈ xs, ∀ i c, i < ports.cpuCount → ready s i x.1 →
    decode x.2 = some c → c.safe (cpu s i) = true →
    ∃ a n old new t, (machine ports xs).step s (.vis (.atomicRMW i a n old new .locked)) t ∧
      (cpu t i).rip = (cpu s i).rip + BitVec.ofNat 64 x.2.length

theorem enabled (ports : Ports p) {xs : List Span} {s : World p}
    (ok : Checked s.memory xs) : Enabled ports xs s := by
  intro x hx i c onCpu start dec safe
  obtain ⟨same, code, dc, valid, len⟩ := ok x hx
  rw [dec] at dc
  cases dc
  obtain ⟨_, pc, _⟩ := effect c valid (cpu s i) start.2.1 safe
  refine ⟨_, _, _, _, retire s i (X86.step c.instr (cpu s i)),
    Or.inr ⟨x, hx, i, c, onCpu, start, same.symm ▸ dec, safe, rfl, rfl⟩, ?_⟩
  unfold Code.next at pc
  rw [len] at pc
  simpa only [cpu, retire, replaceCpu, Arch.X86.retire, ite_true] using pc

/-- Register results come directly from the ISA. The other observations
are supplied by the independent memory and control effect. -/
def entry (c : Code) : Solver.EndToEnd.Instruction.Entry :=
  ⟨c.instr, fun s => if c.safe s then ((X86.step c.instr s).regs, c.updated s, c.next s, false)
    else (s.regs, s.mem, s.rip, true)⟩

theorem local_effect (c : Code) (h : c.valid = true) :
    Solver.EndToEnd.Instruction.Checked (entry c) := by
  intro s
  let u := {s with ms := none}
  change Solver.EndToEnd.Instruction.observe (X86.step c.instr u) = (entry c).effect u
  simp only [Solver.EndToEnd.Instruction.observe, entry]
  cases hsafe : c.safe u with
  | true =>
    obtain ⟨live, pc, ram⟩ := effect c h u rfl hsafe
    rw [live, pc, ram]
    rfl
  | false =>
    obtain ⟨regs, ram, pc, stopped⟩ := fault c u rfl hsafe
    rw [regs, ram, pc, stopped]
    rfl

def Closed (f : Linked.File) (xs : List Span) : Prop :=
  ∃ gs, f.layout 62 = some gs ∧
    (∀ x ∈ xs, Linked.backed gs x.1 x.2.length = true ∧
      ∃ c, decode x.2 = some c ∧ Solver.EndToEnd.Instruction.Checked (entry c)) ∧
    Checked (Linked.load f gs) xs ∧
    ∀ (q : Platform) (ports : Ports q) (s : World q),
      let init := { s with memory := Linked.load f gs }
      ContractSatisfied (machine ports xs) init (contract ports xs init) ∧ Enabled ports xs init

theorem verified (f : Linked.File) (xs : List Span) (ok : accepts f xs = true) :
    Closed f xs := by
  unfold accepts at ok
  split at ok
  · contradiction
  next gs layout =>
    have bound : Checked (Linked.load f gs) xs := by
      intro x hx
      have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok x hx)).2
      obtain ⟨same, valid⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨beq_iff_eq.mp same, ?_⟩
      unfold check at valid
      split at valid
      next c dec =>
        obtain ⟨good, len⟩ := Bool.and_eq_true_iff.mp valid
        exact ⟨c, dec, good, beq_iff_eq.mp len⟩
      · contradiction
    refine ⟨gs, layout, ?_, bound, fun q ports s => ⟨satisfied ports xs _ bound, enabled ports bound⟩⟩
    intro x hx
    obtain ⟨_, c, dec, valid, _⟩ := bound x hx
    exact ⟨(Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok x hx)).1, c, dec, local_effect c valid⟩

end Solver.Machine.Memory.Locked
