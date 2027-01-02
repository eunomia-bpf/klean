import Solver.Binary.Artifact
import Solver.Machine.Arch.Halt
import Solver.Machine.Memory

/-! Interrupt admission between an IF update and the next instruction.
Physical fetches use the linked image. ISA data is local, as in BlockLift.
The controller and memory system can run at every intervening boundary. -/
namespace Solver.Machine.Interrupt.Shadow
open Solver.Core Solver.Binary Solver.Binary.Artifact
open Solver.Machine.Arch.X86 (irqEnabled irqPorts)

structure Context where
  cfg : Arch.X86.Config
  count : Nat
  gate : Nat → Arch.X86.State → Arch.X86.Gate
  bad : Nat → Arch.X86.State → Arch.X86.State
  order : Memory.MemoryModel

abbrev base (p : Platform) (k : Context) := Memory.platform p k.order
abbrev world (p : Platform) (k : Context) := platform (Arch.X86.platform (base p k))
abbrev System (p : Platform) (k : Context) := MachineState (world p k)

variable {p : Platform} {k : Context} {i : CpuId} {s t : System p k}

def ports (p : Platform) (k : Context) :=
  irqPorts (p := base p k) k.count k.gate k.bad

def environment (p : Platform) (k : Context) (x : Slice) : MachineSemantics (world p k) where
  step s l t := Step (ports p k) s l t ∨
    (Memory.Step (platform (Arch.X86.platform p)) k.order s l t ∧ Bound [x] t.memory)

def excluded (i : CpuId) (l : Label) : Prop :=
  ∀ v, l ≠ .vis (.irqDeliver i v) ∧ l ≠ .vis (.irqReturn i v)

/-- A request routed only to this CPU cannot be claimed elsewhere.
Shared routes intentionally carry no such guarantee. -/
def retained (i : CpuId) (s t : System p k) : Prop :=
  ∀ d v, (∀ j, s.irq.routing d v j = true → j = i) →
    s.irq.pending d v = true → t.irq.pending d v = true

def Waiting (x : Slice) (i : CpuId) (c : CpuState (world p k)) (s : System p k) : Prop :=
  s.cpus i = c ∧ s.irq.inService i = [] ∧ Bound [x] s.memory

private theorem memory_frame {q : Platform} {m : Memory.MemoryModel}
    {a b : Memory.State q m} {l : Label} (h : Memory.Step q m a l b) (i : CpuId) :
    b.cpus = a.cpus ∧ excluded i l := by
  constructor
  · cases h <;> try rfl
    split
    · rfl
    · unfold Memory.issue
      split <;> rfl
  · intro v
    constructor <;> rintro rfl <;> cases h

theorem interval_step {x : Slice} {l : Label} {c : CpuState (world p k)}
    (off : Arch.X86.deliverable c.arch = false)
    (inv : Waiting x i c s) (h : (environment p k x).step s l t) :
    Waiting x i c t ∧ excluded i l ∧ retained i s t := by
  obtain ⟨cpu, empty, fixed⟩ := inv
  rcases h with irq | ⟨mem, bound⟩
  · cases irq with
    | raise =>
      refine ⟨⟨cpu, empty, fixed⟩, fun _ => ⟨by simp, by simp⟩, ?_⟩
      intro d v _ pend
      simp [Controller.raise, pend]
    | @deliverIRQ j dev vec hd =>
      have ne : i ≠ j := by
        rintro rfl
        obtain ⟨_, on, clear, _⟩ := hd
        change irqEnabled (s.cpus i).arch = true at on
        change ((s.cpus i).arch : Arch.X86.State).shadow = false at clear
        rw [cpu] at on clear
        simp [Arch.X86.deliverable, on, clear] at off
      refine ⟨by simpa [Waiting, deliver, switch, ne] using
        (show Waiting x i c s from ⟨cpu, empty, fixed⟩),
        fun _ => ⟨by simp [Ne.symm ne], by simp⟩, ?_⟩
      intro d v only pend
      have diff : ¬ (d = dev ∧ v = vec) := by
        rintro ⟨rfl, rfl⟩
        exact ne (only j hd.2.2.2.1.2.1).symm
      change (if d = dev ∧ v = vec then false else s.irq.pending d v) = true
      split
      · exact (diff (by assumption)).elim
      · exact pend
    | returnIRQ j _ _ _ top =>
      have ne : i ≠ j := by
        rintro rfl
        simp [empty] at top
      exact ⟨by simpa [Waiting, switch, ne] using
        (show Waiting x i c s from ⟨cpu, empty, fixed⟩),
        fun _ => ⟨by simp, by simp [Ne.symm ne]⟩, fun _ _ _ h => h⟩
  · obtain ⟨same, skip⟩ := memory_frame mem i
    have eq := Memory.irq_frame mem
    refine ⟨⟨by rw [same, cpu], by rw [eq, empty], bound⟩, skip, ?_⟩
    intro d v _ pend
    rw [eq, pend]

def admission (i : CpuId) (s : System p k) (on : Bool) : Prop :=
  ∀ d v, Deliverable (ports p k) s i d v ↔
    i < k.count ∧ on = true ∧ Arch.X86.Halt.selected s.irq i d v

theorem admission_iff (i : CpuId) (s : System p k) :
    admission i s (Arch.X86.deliverable (s.cpus i).arch) := by
  intro d v
  simp only [Deliverable, ports, irqPorts, Arch.X86.deliverable, Bool.and_eq_true,
    Bool.not_eq_true', Arch.X86.Halt.selected, and_assoc]

/-- A decoded successor is available after every finite environment prefix.
The post-step test refers to interrupt admission, not to progress or
successful completion of a possibly faulting instruction. -/
def Next (x : Slice) (i : CpuId) (on : Bool) (s : System p k) : Prop :=
  ∃ u t, decode x.bytes = some (.user u) ∧
    (∀ op, fromBytes [x] s.memory x.pc op ↔ op = .user u) ∧
    (Binary.machine (platform (base p k)) (fromBytes [x])).step s .tau t ∧
    (t.cpus i).arch = Arch.X86.retire (s.cpus i).arch
      (X86.step u ((s.cpus i).arch : Arch.X86.State).isa) ∧
    t.irq = s.irq ∧ admission i t on

theorem successor {x : Slice} {u : X86.Instr}
    (dec : decode x.bytes = some (.user u)) (bound : Bound [x] s.memory)
    (pc : ((s.cpus i).arch : Arch.X86.State).isa.rip.toNat = x.pc)
    (live : ((s.cpus i).arch : Arch.X86.State).isa.stopped = false) :
    Next x i (irqEnabled (s.cpus i).arch) s := by
  let a : Arch.X86.State := (s.cpus i).arch
  let b := Arch.X86.retire a (X86.step u a.isa)
  let z := replaceCpu s i { s.cpus i with arch := b }
  have atCPU : (z.cpus i).arch = b := by simp [z, replaceCpu]; rfl
  refine ⟨u, z, dec, ?_, ⟨i, .user u, ⟨x, .head _, pc.symm, ?_⟩,
    ⟨live, by simp⟩, rfl, rfl⟩, atCPU, rfl, ?_⟩
  · intro op
    simp [fromBytes, bound x (.head _), dec, eq_comm]
  · rw [bound x (.head _), dec]
  · have h := admission_iff i z
    rw [atCPU] at h
    simpa [Arch.X86.deliverable, b, Arch.X86.retire, a, irqEnabled] using h

def contract (x : Slice) (i : CpuId) (c : CpuState (world p k)) : Contract (world p k) where
  pre := Waiting x i c
  post s := Waiting x i c s ∧ admission i s false ∧ Next x i (irqEnabled c.arch) s
  rely _ _ := True
  guarantee := retained i
  traceSafe tr := ∀ l ∈ tr, excluded i l

theorem satisfied {x : Slice} {c : CpuState (world p k)} {u : X86.Instr}
    (dec : decode x.bytes = some (.user u)) (start : Waiting x i c s)
    (off : Arch.X86.deliverable c.arch = false)
    (pc : (c.arch : Arch.X86.State).isa.rip.toNat = x.pc)
    (live : (c.arch : Arch.X86.State).isa.stopped = false) :
    ContractSatisfied (environment p k x) s (contract x i c) := by
  have safe := Reachable.invariant_induction (M := environment p k x) start
    (fun _ _ _ inv h => (interval_step off inv h).1)
  refine ⟨start, fun a _ _ r h => (interval_step off (safe a r) h).2.2, ?_, ?_⟩
  · intro a r
    have inv := safe a r
    obtain ⟨eq, _, fixed⟩ := inv
    refine ⟨safe a r, ?_, ?_⟩
    · simpa only [eq, off] using admission_iff i a
    · rw [← eq]
      exact successor dec fixed (by rw [eq, pc]) (by rw [eq, live])
  · intro tr t path
    change ∀ l ∈ tr, excluded i l
    clear safe
    induction path with
    | refl => simp
    | step h _ ih =>
      obtain ⟨inv, skip, _⟩ := interval_step off start h
      exact List.forall_mem_cons.mpr ⟨skip, ih inv⟩

def flag (on : Bool) : Arch.X86.Op := if on then .sti else .cli
def byte (on : Bool) : UInt8 := if on then 0xfb else 0xfa

def issue (p : Platform) (k : Context) : MachineSemantics (world p k) where
  step s l t := (CpuRule.machine (Arch.X86.rule (p := platform (base p k)) k.cfg fun _ c op =>
    let a : Arch.X86.State := c.arch
    a.isa.stopped = false ∧ ∃ on, op = flag on ∧
      s.memory (UInt64.ofNat a.isa.rip.toNat) = byte on)).step s l t

def Outcome (x : Slice) (on : Bool) (i : CpuId) (s : System p k) : Prop :=
  let old := irqEnabled (s.cpus i).arch
  ∃ t, (issue p k).step s .tau t ∧
    t.cpus i = (Arch.X86.execute (p := platform (base p k)) k.cfg i (s.cpus i) (flag on)).2 ∧
    t.irq = s.irq ∧ t.memorySys = s.memorySys ∧
    irqEnabled (t.cpus i).arch = on ∧
    ((t.cpus i).arch : Arch.X86.State).shadow = (on && !old) ∧
    admission i t (on && old) ∧ Next x i on t ∧
    ((on && old) = false → ContractSatisfied (environment p k x) t (contract x i (t.cpus i)))

theorem transition {pc : Nat} {on : Bool} {x : Slice} {u : X86.Instr}
    (dec : decode x.bytes = some (.user u)) (addr : x.pc = pc + 1) (fits : pc + 1 < 2^64)
    (first : s.memory (UInt64.ofNat pc) = byte on) (bound : Bound [x] s.memory)
    (rip : ((s.cpus i).arch : Arch.X86.State).isa.rip.toNat = pc)
    (live : ((s.cpus i).arch : Arch.X86.State).isa.stopped = false)
    (mode : ((s.cpus i).arch : Arch.X86.State).mode = .kernel)
    (normal : s.irq.inService i = []) : Outcome x on i s := by
  let c := (Arch.X86.execute (p := platform (base p k)) k.cfg i (s.cpus i) (flag on)).2
  let z := replaceCpu s i c
  have atCPU : z.cpus i = c := by simp [z, replaceCpu]; rfl
  have nextPC : ((z.cpus i).arch : Arch.X86.State).isa.rip.toNat = x.pc := by
    rw [atCPU, addr]
    cases on <;> change (((s.cpus i).arch : Arch.X86.State).isa.rip + 1).toNat = _
    all_goals simp [BitVec.toNat_add, rip, Nat.mod_eq_of_lt fits]
  have running : ((z.cpus i).arch : Arch.X86.State).isa.stopped = false := by
    rw [atCPU]
    cases on <;> exact live
  have enabled : irqEnabled (z.cpus i).arch = on := by
    rw [atCPU]
    cases on <;> simp [c, flag, Arch.X86.execute, Arch.X86.cli, Arch.X86.sti, irqEnabled]
  have shadow : ((z.cpus i).arch : Arch.X86.State).shadow =
      (on && !irqEnabled (s.cpus i).arch) := by
    rw [atCPU]
    cases on <;> rfl
  have accepts : Arch.X86.deliverable (z.cpus i).arch =
      (on && irqEnabled (s.cpus i).arch) := by
    unfold Arch.X86.deliverable
    rw [enabled, shadow]
    cases on <;> simp
  refine ⟨z, ⟨i, c, ⟨flag on, ⟨live, on, rfl, ?_⟩, ?_, ?_⟩, rfl⟩,
    atCPU, rfl, rfl, enabled, shadow, ?_, ?_, ?_⟩
  · change s.memory (UInt64.ofNat ((s.cpus i).arch : Arch.X86.State).isa.rip.toNat) = _
    rw [rip, first]
  · cases on <;> exact mode
  · cases on <;> rfl
  · rw [← accepts]
    exact admission_iff i z
  · rw [← enabled]
    exact successor dec bound nextPC running
  · intro blocked
    exact satisfied dec ⟨rfl, normal, bound⟩ (accepts.trans blocked) nextPC running

/-- Use only ordinary single-step successors. A string restart, halt or
system transition needs its own retirement and wake-up semantics. -/
def ordinary (bs : List UInt8) : Bool :=
  match decode bs with
  | some (.user ⟨.repstrop .., _⟩) | some (.user ⟨.hlt, _⟩) => false
  | some (.user _) => true
  | _ => false

def check (f : File) (r : Artifact.Mapping) (pc : Nat) (on : Bool) (bs : List UInt8) : Bool :=
  decide (r.base ≤ pc ∧ pc + (bs.length + 1) ≤ r.base + r.len ∧
    pc + 1 < 2^64 ∧ pc + (bs.length + 1) ≤ 2^64) &&
  (f.slice (r.off + (pc - r.base)) (bs.length + 1) == byte on :: bs) && ordinary bs

def executable (f : File) : Bool :=
  f.field 16 2 == some 2 && f.field 18 2 == some 62 && f.field 20 4 == some 1

def Closed (f : File) (pc : Nat) (on : Bool) (bs : List UInt8) : Prop :=
  let x : Slice := ⟨pc + 1, bs⟩
  executable f = true ∧ ∃ img g, Image.parse f.bytes false = some img ∧
    (∃ r : Artifact.Mapping, r.ok f ∧ r.segment f ∈ img.segments ∧
      r.base ≤ pc ∧ pc + (bs.length + 1) ≤ r.base + r.len) ∧
    (∀ before, Image.fetch (Image.load img before) pc (bs.length + 1) = byte on :: bs) ∧
    lift [x] = some g ∧
    (∀ q, Nonempty (ForwardSim (Binary.machine q (fromBytes [x]))
      (Binary.machine q (fromGraph g)) some)) ∧
    ∀ (q : Platform) (cfg : Context) (a : System q cfg) (j : CpuId),
      let cpu : Arch.X86.State := (a.cpus j).arch
      cpu.isa.rip.toNat = pc → cpu.isa.stopped = false → cpu.mode = .kernel →
      a.irq.inService j = [] →
      Outcome x on j { a with memory := Image.load img a.memory }

theorem verified {f : File} {r : Artifact.Mapping} {pc : Nat} {on : Bool} {bs : List UInt8}
    {img : Image.Image} (parsed : Image.parse f.bytes false = some img)
    (arch : executable f = true) (valid : r.ok f) (member : r.segment f ∈ img.segments)
    (ok : check f r pc on bs = true) : Closed f pc on bs := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨lo, hi, fits, last⟩, bytes⟩, ord⟩ := ok
  have decoded : ∃ u, decode bs = some (.user u) := by
    unfold ordinary at ord
    split at ord
    all_goals first | contradiction | exact ⟨_, by assumption⟩
  obtain ⟨u, dec⟩ := decoded
  let x : Slice := ⟨pc + 1, bs⟩
  have lifted : lift [x] = some [(pc+1, .user u)] := by
    have bound : pc + 1 + bs.length ≤ 2^64 := by omega
    simp [lift, x, bound, dec, guard]
  have loaded : ∀ before, Image.fetch (Image.load img before) pc (bs.length + 1) = byte on :: bs :=
    fun before => (fetch_slice valid member
      (Image.load_loaded (Image.parse_check parsed) before) lo hi).trans bytes
  refine ⟨arch, img, _, parsed, ⟨r, valid, member, lo, hi⟩, loaded, lifted,
    fun q => ⟨Binary.simulation q lifted⟩, ?_⟩
  intro q cfg a j cpu rip live mode empty
  have raw := loaded a.memory
  rw [Image.fetch, List.cons.injEq] at raw
  refine transition (x := x) dec rfl fits raw.1 ?_ rip live mode empty
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact raw.2

/-- STI immediately followed by HLT, outside the ordinary successors. -/
def haltCheck (f : File) (r : Artifact.Mapping) (pc : Nat) : Bool :=
  decide (r.base ≤ pc ∧ pc + 2 ≤ r.base + r.len ∧ pc + 1 < 2^64) &&
  (f.slice (r.off + (pc - r.base)) 2 == [0xfb, 0xf4])

/-- Starting with IF clear in normal context, controller activity after STI
cannot reach this CPU, and a winning request wakes it after HLT. -/
def HaltClosed (f : File) (pc : Nat) : Prop :=
  executable f = true ∧ ∃ img, Image.parse f.bytes false = some img ∧
    (∃ r : Artifact.Mapping, r.ok f ∧ r.segment f ∈ img.segments ∧
      r.base ≤ pc ∧ pc + 2 ≤ r.base + r.len) ∧
    (∀ before, Image.fetch (Image.load img before) pc 2 = [0xfb, 0xf4]) ∧
    ∀ (q : Platform) (cfg : Arch.X86.Config) (n : Nat)
      (gate : Nat → Arch.X86.State → Arch.X86.Gate)
      (bad : Nat → Arch.X86.State → Arch.X86.State)
      (a : MachineState (Arch.X86.Halt.system q)) (j : CpuId) (dev : DeviceId) (v : Nat),
      let cpu : Arch.X86.State := (a.cpus j).arch
      let s := { a with memory := Image.load img a.memory }
      let ports := Arch.X86.Halt.ports (p := q) n gate bad
      cpu.isa.rip.toNat = pc → Arch.X86.Halt.ready (a.cpus j) → irqEnabled (a.cpus j).arch = false →
      j < n → a.irq.inService j = [] →
      Arch.X86.Halt.selected (Controller.raise a.irq dev v) j dev v →
      Arch.X86.Halt.Wake (Arch.X86.Halt.fetched cfg ports) s j dev v ∧
      ∀ tr u, Steps (Arch.X86.Halt.controller ports)
          (replaceCpu s j (Arch.X86.Halt.enable cfg j (s.cpus j))) tr u →
        u.cpus j = Arch.X86.Halt.enable cfg j (s.cpus j) ∧
        ∀ d w, (∀ k, a.irq.routing d w k = true → k = j) →
          a.irq.pending d w = true → u.irq.pending d w = true

theorem halt_verified {f : File} {r : Artifact.Mapping} {pc : Nat} {img : Image.Image}
    (parsed : Image.parse f.bytes false = some img) (arch : executable f = true)
    (valid : r.ok f) (member : r.segment f ∈ img.segments)
    (ok : haltCheck f r pc = true) : HaltClosed f pc := by
  simp only [haltCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨lo, hi, fits⟩, bytes⟩ := ok
  have loaded : ∀ before, Image.fetch (Image.load img before) pc 2 = [0xfb, 0xf4] :=
    fun before => (fetch_slice valid member
      (Image.load_loaded (Image.parse_check parsed) before) lo hi).trans bytes
  refine ⟨arch, img, parsed, ⟨r, valid, member, lo, hi⟩, loaded, ?_⟩
  intro q cfg n gate bad a j dev v cpu s ports rip ready off online idle wins
  have raw := loaded a.memory
  simp only [Image.fetch, List.cons.injEq, and_true] at raw
  refine ⟨Arch.X86.Halt.fetched_wake cfg n gate bad s j dev v fits rip raw.1 raw.2
    ready off online wins, ?_⟩
  intro tr u run
  have cpuAt : (replaceCpu s j (Arch.X86.Halt.enable cfg j (s.cpus j))).cpus j =
      Arch.X86.Halt.enable cfg j (s.cpus j) := by simp [replaceCpu]
  have blocked : ports.shadow ((replaceCpu s j
      (Arch.X86.Halt.enable cfg j (s.cpus j))).cpus j) = true := by
    rw [cpuAt]
    exact congrArg Bool.not off
  obtain ⟨same, keep⟩ := Arch.X86.Halt.shadowed_run blocked idle run
  exact ⟨same.trans cpuAt, keep⟩

end Solver.Machine.Interrupt.Shadow
