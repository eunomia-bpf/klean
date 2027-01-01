import Solver.Binary.BlockLift
import Solver.Machine.Memory.Linked
import Solver.Machine.Memory

/-! Maskable interrupt exclusion across linked instruction graphs. A region
is a contiguous partition of a proposed executable range. The union admits
cross-region branches, calls and returns at checked instruction boundaries.
As in Binary.BlockLift, ISA data is local and physical text stays fixed. -/
namespace Solver.Machine.Interrupt.Linked
open Solver.Core Solver.Binary Solver.Machine.Memory.Linked
open Solver.Machine.Arch.X86 (irqEnabled irqPorts)

abbrev Region := Nat × List (List UInt8)

def slices (rs : List Region) := rs.flatMap fun r => layout r.1 r.2

def ordinary (bs : List UInt8) : Bool :=
  match decode bs with
  | some (.user _) => true
  | _ => false

def check (f : File) (rs : List Region) : Bool :=
  match f.layout 62 with
  | none => false
  | some gs =>
    let mem := load f gs
    rs.all fun r => !r.2.isEmpty && (layout r.1 r.2).all fun x =>
      backed gs x.pc x.bytes.length && decide (x.pc + x.bytes.length ≤ 2^64) &&
      (Image.fetch mem x.pc x.bytes.length == x.bytes && ordinary x.bytes)

/-- Reduce bounded batches, then certify their union so that calls,
branches and returns may cross any batch boundary. -/
theorem check_append (f : File) (xs ys : List Region)
    (a : check f xs = true) (b : check f ys = true) : check f (xs ++ ys) = true := by
  unfold check at *
  cases h : f.layout 62 <;> simp only [h] at a b
  · contradiction
  · simp only [List.all_append, a, b, Bool.and_self]

def Decoded (code : List Slice) : Prop :=
  ∀ x ∈ code, x.pc + x.bytes.length ≤ 2^64 ∧ ∃ u, decode x.bytes = some (.user u)

/-- No hidden missing node, including on an untaken branch. -/
theorem graph_exists {code : List Slice} (ok : Decoded code) :
    ∃ g, lift code = some g := by
  unfold lift
  induction code with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨bound, u, dec⟩ := ok x (by simp)
    obtain ⟨g, eq⟩ := ih fun y hy => ok y (by simp [hy])
    refine ⟨(x.pc, .user u) :: g, ?_⟩
    rw [List.mapM_cons, eq]
    simp [bound, dec, guard]

structure Config where
  count : Nat
  gate : Nat → Arch.X86.State → Arch.X86.Gate
  badReturn : Nat → Arch.X86.State → Arch.X86.State
  ordering : Memory.MemoryModel

abbrev base (p : Platform) (k : Config) := Memory.platform p k.ordering
abbrev world (p : Platform) (k : Config) := platform (Arch.X86.platform (base p k))
abbrev System (p : Platform) (k : Config) := MachineState (world p k)

variable {p : Platform} {k : Config} {code : List Slice}

def ports (p : Platform) (k : Config) :=
  irqPorts (p := base p k) k.count k.gate k.badReturn

/-- Interleave the existing instruction semantics with the full controller
and independent memory events. Only memory events keeping text intact
participate. There is no identification of ISA stores with bus traffic. -/
def system (p : Platform) (k : Config) (code : List Slice) (sel : Select) :
    MachineSemantics (world p k) where
  step s l t :=
    (machine (platform (base p k)) sel).step s l t ∨
    Step (ports p k) s l t ∨
    (Memory.Step (platform (Arch.X86.platform p)) k.ordering s l t ∧ Bound code t.memory)

def simulation (p : Platform) (k : Config) {g : Graph} (ok : lift code = some g) :
    ForwardSim (system p k code (fromBytes code)) (system p k code (fromGraph g)) some where
  rel s t := s = t ∧ Bound code s.memory
  sim := by
    rintro s l t _ ⟨rfl, bound⟩ (cpu | irq | ⟨mem, next⟩)
    · exact ⟨t, Steps.single (.inl ((step_iff ok bound).mp cpu)), rfl,
        (text_preserved cpu).symm ▸ bound⟩
    · exact ⟨t, Steps.single (.inr (.inl irq)), rfl, (memory_frame irq).1.symm ▸ bound⟩
    · exact ⟨t, Steps.single (.inr (.inr ⟨mem, next⟩)), rfl, next⟩

def Masked (i : CpuId) (s : System p k) : Prop :=
  irqEnabled (s.cpus i).arch = false ∧ s.irq.inService i = []

def excluded (i : CpuId) (l : Label) : Prop :=
  ∀ v, l ≠ .vis (.irqDeliver i v) ∧ l ≠ .vis (.irqReturn i v)

private theorem memory_step {q : Platform} {m : Memory.MemoryModel}
    {s t : Memory.State q m} {l : Label} (mem : Memory.Step q m s l t) (i : CpuId) :
    t.cpus = s.cpus ∧ t.irq = s.irq ∧ excluded i l := by
  refine ⟨?_, Memory.irq_frame mem, ?_⟩
  · cases mem <;> try rfl
    split
    · rfl
    · unfold Memory.issue
      split <;> rfl
  · intro v
    constructor <;> rintro rfl <;> cases mem

theorem graph_step {g : Graph} (ok : Decoded code) (eq : lift code = some g)
    {s t : System p k} {l : Label} {i : CpuId}
    (off : Masked i s) (h : (system p k code (fromGraph g)).step s l t) :
    Masked i t ∧ excluded i l := by
  rcases h with cpu | irq | ⟨mem, _⟩
  · obtain ⟨j, op, node, _, rfl, rfl⟩ := cpu
    obtain ⟨x, hx, _, dec⟩ := (lift_exact eq _ _).mp node
    obtain ⟨_, u, same⟩ := ok x hx
    rw [same] at dec
    cases dec
    refine ⟨⟨?_, off.2⟩, fun _ => ⟨by simp [effect], by simp [effect]⟩⟩
    by_cases e : i = j <;> simpa [replaceCpu, e, effect, Arch.X86.retire,
      irqEnabled] using off.1
  · cases irq with
    | raise => exact ⟨off, fun _ => ⟨by simp, by simp⟩⟩
    | @deliverIRQ j _ _ ready =>
      have ne : i ≠ j := by
        rintro rfl
        exact Bool.false_ne_true (off.1.symm.trans ready.2.1)
      exact ⟨by simpa [Masked, deliver, switch, ne] using off,
        fun _ => ⟨by simp [Ne.symm ne], by simp⟩⟩
    | returnIRQ j _ _ _ top =>
      have ne : i ≠ j := by
        rintro rfl
        simp [off.2] at top
      exact ⟨by simpa [Masked, switch, ne] using off,
        fun _ => ⟨by simp, by simp [Ne.symm ne]⟩⟩
  · obtain ⟨cpu, irqEq, skip⟩ := memory_step mem i
    exact ⟨by simpa only [Masked, cpu, irqEq] using off, skip⟩

/-- Every live instruction boundary admits a real fetch and ISA step,
irrespective of data, stack contents and the current interrupt mask. -/
def Enabled (code : List Slice) (s : System p k) : Prop :=
  ∀ x ∈ code, ∀ j : CpuId, let a : Arch.X86.State := (s.cpus j).arch
    a.isa.rip.toNat = x.pc → a.isa.stopped = false →
    ∃ u, decode x.bytes = some (.user u) ∧
      (system p k code (fromBytes code)).step s .tau
        (replaceCpu s j { s.cpus j with arch := Arch.X86.retire a (X86.step u a.isa) })

theorem enabled (ok : Decoded code) {s : System p k} (bound : Bound code s.memory) :
    Enabled code s := by
  intro x hx j a pc live
  obtain ⟨_, u, dec⟩ := ok x hx
  exact ⟨u, dec, .inl ⟨j, .user u, ⟨x, hx, pc.symm, by rw [bound x hx, dec]⟩,
    ⟨live, by simp⟩, rfl, rfl⟩⟩

def contract (p : Platform) (k : Config) (code : List Slice) (i : CpuId) :
    Contract (world p k) where
  pre s := Masked i s ∧ Bound code s.memory
  post s := Masked i s ∧ Bound code s.memory ∧ Enabled code s
  rely _ _ := True
  guarantee _ t := Masked i t
  traceSafe tr := ∀ l ∈ tr, excluded i l

theorem satisfied {g : Graph} (ok : Decoded code) (eq : lift code = some g)
    {s : System p k} {i : CpuId} (off : Masked i s) (bound : Bound code s.memory) :
    ContractSatisfied (system p k code (fromBytes code)) s (contract p k code i) := by
  have safe : ∀ {a b tr}, Steps (system p k code (fromGraph g)) a tr b →
      Masked i a → Masked i b ∧ ∀ l ∈ tr, excluded i l := by
    intro a b tr path
    induction path with
    | refl => simp
    | step h _ ih =>
      intro start
      obtain ⟨mid, head⟩ := graph_step ok eq start h
      obtain ⟨last, tail⟩ := ih mid
      exact ⟨last, by simpa using And.intro head tail⟩
  have transfer : ∀ {t tr}, Steps (system p k code (fromBytes code)) s tr t →
      Bound code t.memory ∧ Masked i t ∧ ∀ l ∈ tr, excluded i l := by
    intro t tr h
    obtain ⟨_, path, rfl, fixed⟩ := (simulation p k eq).sound_steps h (s₂ := s) ⟨rfl, bound⟩
    have same : mapTrace some tr = tr := by clear path h; induction tr <;> simp_all [mapTrace]
    rw [same] at path
    exact ⟨fixed, safe path off⟩
  refine ⟨⟨off, bound⟩, ?_, ?_, fun _ _ path => (transfer path).2.2⟩
  · rintro _ _ _ ⟨_, path⟩ h
    exact (transfer (path.trans (Steps.single h))).2.1
  · rintro _ ⟨_, path⟩
    obtain ⟨fixed, masked, _⟩ := transfer path
    exact ⟨masked, fixed, enabled ok fixed⟩

def Closed (f : File) (rs : List Region) : Prop :=
  ∃ gs g, f.layout 62 = some gs ∧
    (∀ r ∈ rs, r.2.isEmpty = false) ∧
    (∀ x ∈ slices rs, backed gs x.pc x.bytes.length = true) ∧
    Bound (slices rs) (load f gs) ∧ lift (slices rs) = some g ∧
    ∀ (q : Platform) (cfg : Config) (s : System q cfg) (i : CpuId),
      Masked i s →
      let init := { s with memory := load f gs }
      ContractSatisfied (system q cfg (slices rs) (fromBytes (slices rs))) init
        (contract q cfg (slices rs) i)

theorem verified (f : File) (rs : List Region) (h : check f rs = true) : Closed f rs := by
  unfold check at h
  split at h
  · contradiction
  next gs layoutEq =>
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq] at h
    have each : ∀ x ∈ slices rs, (backed gs x.pc x.bytes.length = true ∧
        x.pc + x.bytes.length ≤ 2^64) ∧
        Image.fetch (load f gs) x.pc x.bytes.length = x.bytes ∧ ordinary x.bytes = true := by
      intro x hx
      obtain ⟨r, hr, member⟩ := List.mem_flatMap.mp hx
      exact (h r hr).2 x member
    have bound : Bound (slices rs) (load f gs) := fun x hx => (each x hx).2.1
    have ok : Decoded (slices rs) := by
      intro x hx
      have good := (each x hx).2.2
      refine ⟨(each x hx).1.2, ?_⟩
      unfold ordinary at good
      split at good
      next u dec => exact ⟨u, dec⟩
      · contradiction
    obtain ⟨g, eq⟩ := graph_exists ok
    exact ⟨gs, g, layoutEq, fun r hr => (h r hr).1, fun x hx => (each x hx).1.1,
      bound, eq, fun _ _ _ _ off => satisfied ok eq off bound⟩

end Solver.Machine.Interrupt.Linked
