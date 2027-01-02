import Solver.Machine.Arch.X86
import Solver.ThirdParty.MachCSL.BvLemmas

/-! Asynchronous translation invalidation in long mode. Each recipient,
including the issuer, may process outstanding requests in any order.
The flat TLB omits translation tags. The platform supplies tags for represented
entries and validates non-wrapping descriptors and feature support. -/
namespace Solver.Machine.Arch.X86.Broadcast
open Solver.Core _root_.X86

inductive Code where
  | invlpgb | tlbsync
  deriving DecidableEq

def Code.bytes : Code → List (BitVec 8)
  | .invlpgb => [0x0f, 0x01, 0xfe]
  | .tlbsync => [0x0f, 0x01, 0xff]

structure Request where
  rax : Val
  ecx : BitVec 32
  edx : BitVec 32

def request (a : State) : Request :=
  ⟨a.isa.regs.get .rax, (a.isa.regs.get .rcx).setWidth 32,
    (a.isa.regs.get .rdx).setWidth 32⟩

/-- Final translations only. The platform must justify the page size,
address-space tags and global bit throughout the execution. -/
structure Tag where
  asid : BitVec 16
  pcid : BitVec 12
  isGlobal : Bool
  pageShift : Nat

def Request.context (r : Request) (tag : Tag) : Bool :=
  (!r.rax[1] || tag.pcid == (r.edx >>> 16).setWidth 12) &&
  (!r.rax[2] || tag.asid == r.edx.setWidth 16) &&
  (r.rax[3] || !tag.isGlobal)

/-- The low count field specifies additional pages. -/
def Request.count (r : Request) := (r.ecx.setWidth 16).toNat

/-- Widening the truncated 16-bit count back to 32 bits preserves its value. -/
theorem Request.count_eq (r : Request) :
    r.count = ((r.ecx.setWidth 16).setWidth 32).toNat :=
  (MachCSL.zext32_toNat (r.ecx.setWidth 16)).symm

def Request.start (r : Request) := r.rax.toNat >>> 12 <<< 12
def Request.stride (r : Request) : Nat := if r.ecx[31] then 2^21 else 2^12
def Request.address (r : Request) (n : Nat) := r.start + n * r.stride

/-- Test only the last candidate at or below the end of the cached
page. This avoids enumerating a range on every cache lookup. -/
def Request.candidate (r : Request) (size x : Nat) :=
  min r.count ((x / size * size + size - 1 - r.start) / r.stride)

def Request.covers (r : Request) (tag : Tag) (x : VirtAddr) : Bool :=
  let size := 2 ^ tag.pageShift
  !r.rax[0] || r.address (r.candidate size x.toNat) / size == x.toNat / size

theorem Request.covers_iff (r : Request) (tag : Tag) (x : VirtAddr) :
    r.covers tag x = true ↔ r.rax[0] = false ∨
      ∃ n, n ≤ r.count ∧ r.address n / 2^tag.pageShift = x.toNat / 2^tag.pageShift := by
  simp only [covers, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  apply or_congr_right
  let size := 2 ^ tag.pageShift
  have pos : 0 < size := Nat.pow_pos (by decide)
  have stridePos : 0 < r.stride := by unfold stride; split <;> decide
  let last := r.candidate size x.toNat
  constructor
  · exact fun h => ⟨last, Nat.min_le_left _ _, h⟩
  rintro ⟨n, hn, eq⟩
  change r.address n / size = x.toNat / size at eq
  have upper := (Nat.div_le_iff_le_mul pos).mp (Nat.le_of_eq eq)
  unfold address at upper
  have bound : n ≤ last := Nat.le_min.mpr
    ⟨hn, (Nat.le_div_iff_mul_le stridePos).mpr (by omega)⟩
  apply Nat.le_antisymm
  · apply (Nat.div_le_iff_le_mul pos).mpr
    have lim := (Nat.le_div_iff_mul_le stridePos).mp
      (show last ≤ (x.toNat / size * size + size - 1 - r.start) / r.stride from
        Nat.min_le_right _ _)
    change r.start + last * r.stride ≤ x.toNat / size * size + size - 1
    omega
  · exact Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.div_le_div_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right r.stride bound) r.start))

abbrev Queue := CpuId → CpuId → List Request

def base (p : Platform) : Platform := { p with BusState := p.BusState × Queue }

abbrev System (p : Platform) := platform (base p)

variable {p : Platform}

structure Policy (p : Platform) where
  count : Nat
  permitted : CpuId → State → Code → Prop
  tag : CpuId → VirtAddr → Tag
  /-- Older accesses using invalidated translations have retired and
  corresponding buffered writes have drained. -/
  drained : MachineState (System p) → CpuId → Prop

def Policy.selects (cfg : Policy p) (r : Request) (j : CpuId) (x : VirtAddr) : Bool :=
  let tag := cfg.tag j x
  r.context tag && r.covers tag x

abbrev World (p : Platform) := MachineState (System p)

def empty (s : World p) (i : CpuId) := ∀ j, s.bus.2 i j = []

def ready (cfg : Policy p) (s : World p) (i : CpuId) (op : Code) : Prop :=
  let a : State := (s.cpus i).arch
  i < cfg.count ∧ a.mode = .kernel ∧ a.isa.stopped = false ∧ cfg.permitted i a op ∧
    (op = .tlbsync → empty s i ∧ cfg.drained s i)

def issue (cfg : Policy p) (s : World p) (i : CpuId) (op : Code) : World p :=
  let c := s.cpus i
  let a : State := c.arch
  let t := replaceCpu s i { c with arch := retire a (a.isa.advance 3) }
  match op with
  | .tlbsync => t
  | .invlpgb =>
    { t with bus := (s.bus.1, fun k j =>
        if k = i ∧ j < cfg.count then request a :: s.bus.2 k j else s.bus.2 k j) }

def ack (cfg : Policy p) (s : World p) (i j : CpuId) (r : Request)
    (rest : List Request) : World p :=
  let c := s.cpus j
  let cache : Tlb := fun x => if cfg.selects r j x then none else (c.tlb : Tlb) x
  let t := replaceCpu s j { c with tlb := cache }
  { t with bus := (s.bus.1, fun k n =>
      if k = i ∧ n = j then rest else s.bus.2 k n) }

/-- Remove exactly one occurrence, even for repeated identical descriptors. -/
def response (cfg : Policy p) : MachineSemantics (System p) where
  step s l t := ∃ i j r before after, s.bus.2 i j = before ++ r :: after ∧
    l = .vis (.tlbInvalidate j none) ∧ t = ack cfg s i j r (before ++ after)

theorem launch (cfg : Policy p) (s : World p) (i j : CpuId) (target : j < cfg.count) :
    let t := issue cfg s i .invlpgb
    t.bus.2 i j = request (s.cpus i).arch :: s.bus.2 i j ∧
    (t.cpus j).tlb = (s.cpus j).tlb ∧ ¬ ready cfg t i .tlbsync := by
  intro t
  have queued : t.bus.2 i j = request (s.cpus i).arch :: s.bus.2 i j := by
    simp [t, issue, target]
  refine ⟨queued, ?_, fun h => ?_⟩
  · by_cases e : j = i <;> simp [t, issue, replaceCpu, e]
  · have h := (h.2.2.2.2 rfl).1 j
    rw [queued] at h
    contradiction

/-- The old physical address may still hit until this recipient responds.
A walk that reinstalls the old address needs a separate interference proof. -/
def Protected (i j : CpuId) (r : Request) (x : VirtAddr) (old : PhysAddr) (s : World p) :=
  r ∈ s.bus.2 i j ∨ ((s.cpus j).tlb : Tlb) x ≠ some old

variable {cfg : Policy p} {i j : CpuId} {r : Request} {x : VirtAddr} {old : PhysAddr}
  {s t : World p} {l : Label}

theorem issue_preserves (cfg : Policy p) (k : CpuId) (op : Code)
    (safe : Protected i j r x old s) : Protected i j r x old (issue cfg s k op) := by
  rcases safe with h | h
  · left
    cases op
    · simp only [issue]
      split
      · exact List.mem_cons_of_mem _ h
      · exact h
    · exact h
  · right
    by_cases e : j = k <;> cases op <;> simpa [issue, replaceCpu, e] using h

theorem response_preserves (hit : cfg.selects r j x = true)
    (safe : Protected i j r x old s) (step : (response cfg).step s l t) :
    Protected i j r x old t := by
  obtain ⟨k, n, q, a, b, eq, _, rfl⟩ := step
  rcases safe with h | h
  · by_cases same : i = k ∧ j = n
    · obtain ⟨rfl, rfl⟩ := same
      rw [eq, List.mem_append, List.mem_cons] at h
      rcases h with left | rfl | right
      · exact Or.inl (by simp [ack, left])
      · exact Or.inr (by simp [ack, replaceCpu, hit])
      · exact Or.inl (by simp [ack, right])
    · exact Or.inl (by simp [ack, same, h])
  · right
    by_cases same : j = n
    · subst n
      simp [ack, replaceCpu, h]
    · simpa [ack, replaceCpu, same] using h

end Solver.Machine.Arch.X86.Broadcast
