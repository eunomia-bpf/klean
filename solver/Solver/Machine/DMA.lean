import Solver.Machine.Bus
import Solver.Machine.IOMMU
import Solver.Machine.MMU

namespace Solver.Machine.DMA
open Solver.Core

/-- The allocator tracks physical granules independently of translation caches.
References include interrupt contexts on each CPU. -/
structure Allocation where
  tables : CpuId → PageTable
  refs : CpuId → List PhysAddr
  freed : Region
  /-- Language definedness by physical byte, shared across CPU aliases.
  Devices see the concrete bytes in physical memory. -/
  poison : Region

abbrev platform (base : Platform) (d : DeviceSpec) : Platform :=
  { base with
    TlbState := Tlb
    MemoryState := Allocation
    DeviceState := d.State
    IrqState := List (DeviceId × Nat)
    BusState := DeviceId → Bus.Queue
    IommuState := IommuState }

abbrev State (base : Platform) (d : DeviceSpec) := MachineState (platform base d)

variable {base : Platform} {d : DeviceSpec}

def update {α : Type} (f : Nat → α) (n : Nat) (v : α) : Nat → α :=
  fun k => if k = n then v else f k

def transferEvent (t : Transfer) : Event :=
  if t.payload.isSome then .dmaWrite t.dev t.va.addr t.pa 1
  else .dmaRead t.dev t.va.addr t.pa 1

def commit (mem : PhysicalMemory) (t : Transfer) : PhysicalMemory :=
  match t.payload with
  | none => mem
  | some b => fun p => if p = t.pa then b else mem p

/-- One little-endian scalar transaction over the same bytes as DMA.
The step relation checks the translated extent before either operation. -/
def readLE (mem : PhysicalMemory) (p : PhysAddr) (w : Nat) : UInt64 :=
  ((List.range w).foldl (fun acc i =>
    acc + (mem (p.toNat + i).toUInt64).toNat * 2^(8*i)) 0).toUInt64

def writeLE (mem : PhysicalMemory) (p : PhysAddr) (w : Nat) (x : UInt64) : PhysicalMemory :=
  fun a =>
    let i := a.toNat - p.toNat
    if p.toNat ≤ a.toNat ∧ i < w then (x.toNat / 2^(8*i)).toUInt8 else mem a

/-- A scalar is poisoned if any of its bytes is still marked. -/
def hasPoison (marks : Region) (p : PhysAddr) (w : Nat) : Bool :=
  (List.range w).any fun i => marks (p.toNat + i).toUInt64

def mark (marks : Region) (p : PhysAddr) (w : Nat) (value : Bool) : Region :=
  fun a => if p.toNat ≤ a.toNat ∧ a.toNat - p.toNat < w then value else marks a

def store (s : State base d) (p : PhysAddr) (w : Nat) (x : UInt64) (poison : Bool) :
    State base d :=
  { s with memory := writeLE s.memory p w x
           memorySys := { s.memorySys with poison := mark s.memorySys.poison p w poison } }

/-- Submission and translation changes leave definedness untouched.
Only a completed write replaces the pinned physical byte. -/
def completeMarks (marks : Region) (tx : Transfer) : Region :=
  fun a => if tx.payload.isSome ∧ a = tx.pa then false else marks a

theorem mark_byte (marks : Region) (p : PhysAddr) (w : Nat) (value : Bool)
    (extent : p.toNat + w ≤ 2^64) (i : Nat) (hi : i < w) :
    mark marks p w value (p.toNat + i).toUInt64 = value := by
  have bound : p.toNat + i < 2^64 := by omega
  simp [mark, Nat.toUInt64, Nat.mod_eq_of_lt bound, hi]

theorem hasPoison_mark (marks : Region) (p : PhysAddr) (w : Nat) (value : Bool)
    (width : 0 < w) (extent : p.toNat + w ≤ 2^64) :
    hasPoison (mark marks p w value) p w = value := by
  cases value with
  | false =>
    simp only [hasPoison, List.any_eq_false, List.mem_range]
    intro i hi
    rw [mark_byte marks p w false extent i hi]
    decide
  | true =>
    simp only [hasPoison, List.any_eq_true, List.mem_range]
    exact ⟨0, width, mark_byte marks p w true extent 0 width⟩

def DisjointBytes (r : Region) (p : PhysAddr) (w : Nat) : Prop :=
  ∀ i, i < w → r (p.toNat + i).toUInt64 = false

theorem writeLE_preserves {r : Region} {p : PhysAddr} {w : Nat}
    (away : DisjointBytes r p w) (mem : PhysicalMemory) (x : UInt64) (a : PhysAddr)
    (ha : r a = true) : writeLE mem p w x a = mem a := by
  unfold writeLE
  dsimp only
  split
  · rename_i inside
    have h := away _ inside.2
    simp [Nat.add_sub_of_le inside.1, ha] at h
  · rfl

/-- The release protocol removes all aliases, then performs an acknowledged
global CPU and I/O flush. This is a sufficient teardown sequence. Neither
operation changes outstanding transfers or live CPU references. -/
def revokeRegion (s : State base d) (r : Region) : State base d :=
  { s with
    memorySys := { s.memorySys with
      tables := fun c v => (s.memorySys.tables c v).filter (fun p => !r p) }
    iommu := { s.iommu with
      translations := fun n v => (s.iommu.translations n v).filter (fun m => !r m.pa) } }

def flushAll (s : State base d) : State base d :=
  { s with
    cpus := fun c => { s.cpus c with tlb := fun _ => none }
    iommu := { s.iommu with iotlb := fun _ _ => none } }

/-- Hardware permits stale translations and outstanding writes after free.
Only a completion removes a transaction. IRQ delivery is a separate obligation. -/
inductive Step (base : Platform) (d : DeviceSpec) :
    State base d → Label → State base d → Prop where
  | io (s : State base d) (c dev : Nat) (a : Bus.Access) (t : d.State) (q : Bus.Queue)
      (h : Bus.issue d (s.devices dev) (s.bus dev) a = some (t, q)) :
      Step base d s (.vis (a.event c dev))
        { s with devices := update s.devices dev t, bus := update s.bus dev q }
  | flush (s : State base d) (dev : Nat) (t : d.State) (q : Bus.Queue)
      (h : Bus.flush d (s.devices dev) (s.bus dev) = some (t, q)) :
      Step base d s .tau { s with devices := update s.devices dev t, bus := update s.bus dev q }
  | autonomous (s : State base d) (dev : Nat) (a : Action) (t : d.State)
      (kind : a = .tick ∨ a = .reset ∨ a = .cancel)
      (h : d.transition (s.devices dev) a t) :
      Step base d s .tau { s with devices := update s.devices dev t }
  | raise (s : State base d) (dev vector : Nat) (t : d.State)
      (h : d.transition (s.devices dev) (.raise vector) t) :
      Step base d s (.vis (.irqRaise dev vector))
        { s with devices := update s.devices dev t, irq := (dev, vector) :: s.irq }
  | issue (s : State base d) (dev id : Nat) (v : DeviceVA) (data : Option UInt8)
      (t : Transfer) (next : IommuState)
      (permit : d.dmaAllowed (s.devices dev) v.addr data.isSome = true)
      (h : IommuState.submit s.iommu dev id v data = some (t, next)) :
      Step base d s (.vis (transferEvent t)) { s with iommu := next }
  | complete (s : State base d) (t : Transfer) (next : d.State)
      (pending : t ∈ IommuState.outstanding s.iommu)
      (h : d.transition (s.devices t.dev) (.complete t.id (s.memory t.pa)) next) :
      Step base d s (.vis (.dmaCompletion t.dev t.id))
        { s with
          devices := update s.devices t.dev next
          memory := commit s.memory t
          memorySys := { s.memorySys with poison := completeMarks s.memorySys.poison t }
          iommu := { (s.iommu : IommuState) with outstanding := s.iommu.outstanding.erase t } }
  | revoke (s : State base d) (domain : Nat) (v : DeviceVA) :
      Step base d s .tau { s with iommu := IommuState.unmap s.iommu domain v }
  | invalidate (s : State base d) (dev : Nat) (v : Option DeviceVA) :
      Step base d s (.vis (.iommuInvalidate dev (v.map DeviceVA.addr)))
        { s with iommu := IommuState.invalidate s.iommu dev v }
  | cpuRead (s : State base d) (c : CpuId) (v : CpuVA) (p : PhysAddr) (w : Nat)
      (hit : MMU.hitRange (s.cpus c).tlb v p w = true) :
      Step base d s (.vis (.memRead c .normal p w (readLE s.memory p w) .none)) s
  | cpuWrite (s : State base d) (c : CpuId) (v : CpuVA) (p : PhysAddr) (w : Nat) (x : UInt64)
      (poison : Bool) (hit : MMU.hitRange (s.cpus c).tlb v p w = true) (fits : x.toNat < 2^(8*w)) :
      Step base d s (.vis (.memWrite c .normal p w x .none))
        (store s p w x poison)
  | dropRef (s : State base d) (c : CpuId) (p : PhysAddr) :
      Step base d s .tau { s with memorySys := { s.memorySys with
        refs := update s.memorySys.refs c ((s.memorySys.refs c).erase p) } }
  | unmap (s : State base d) (c : CpuId) (v : CpuVA) :
      Step base d s .tau { s with memorySys := { (s.memorySys : Allocation) with
        tables := update s.memorySys.tables c (MMU.invlpg (s.memorySys.tables c) v) } }
  | walk (s : State base d) (c : CpuId) (v : CpuVA)
      (miss : (s.cpus c).tlb v = none) :
      Step base d s (.vis (.pageWalk c v.addr (MMU.walk (s.memorySys.tables c) v)))
        { s with cpus := update s.cpus c { s.cpus c with
          tlb := (MMU.translate (s.memorySys.tables c) (s.cpus c).tlb v).2 } }
  | invlpg (s : State base d) (c : CpuId) (v : CpuVA) :
      Step base d s (.vis (.tlbInvalidate c (some v.addr)))
        { s with cpus := update s.cpus c { s.cpus c with tlb := MMU.invlpg (s.cpus c).tlb v } }
  | shootdown (s : State base d) (ack : CpuId → Bool) (v : CpuVA) :
      Step base d s .tau { s with cpus := fun c => { s.cpus c with
        tlb := MMU.shootdown (fun k => (s.cpus k).tlb) ack v c } }
  | revokeAll (s : State base d) (r : Region) :
      Step base d s .tau (revokeRegion s r)
  | flushCaches (s : State base d) :
      Step base d s .tau (flushAll s)
  | free (s : State base d) (r : Region) :
      Step base d s .tau { s with memorySys := { (s.memorySys : Allocation) with
        freed := fun p => r p || s.memorySys.freed p } }

def machine (base : Platform) (d : DeviceSpec) : MachineSemantics (platform base d) :=
  ⟨Step base d⟩

def eraseMarks (s : State base d) : State base d :=
  { s with memorySys := { s.memorySys with poison := fun _ => false } }

/-- Raw hardware can replay every marked trace with only concrete writes,
including DMA samples of a chosen representation. This projection does
not erase poison before a language continuation consumes a load. -/
def physicalSim (base : Platform) (d : DeviceSpec) :
    ForwardSim (machine base d) (machine base d) some where
  rel s t := t = eraseMarks s
  sim s l t u eq h := by
    subst u
    refine ⟨eraseMarks t, Steps.single (M := machine base d) ?_, rfl⟩
    change Step base d (eraseMarks s) l (eraseMarks t)
    cases h
    case io _ _ _ _ _ h => exact .io _ _ _ _ _ _ h
    case flush _ _ _ h => exact .flush _ _ _ _ h
    case autonomous _ _ _ kind h => exact .autonomous _ _ _ _ kind h
    case raise _ _ _ h => exact .raise _ _ _ _ h
    case issue _ _ _ _ _ _ permit h => exact .issue _ _ _ _ _ _ _ permit h
    case revoke => exact .revoke _ _ _
    case invalidate => exact .invalidate _ _ _
    case cpuRead => apply Step.cpuRead <;> assumption
    case dropRef => exact .dropRef _ _ _
    case unmap => exact .unmap _ _ _
    case shootdown => exact .shootdown _ _ _
    case revokeAll => exact .revokeAll _ _
    case flushCaches => exact .flushCaches _
    case free => exact .free _ _
    case walk _ _ miss => exact .walk _ _ _ miss
    case invlpg => exact .invlpg _ _ _
    case complete tx x pending h =>
      have clear : completeMarks (fun _ => false) tx = fun _ => false := by
        funext a
        simp [completeMarks]
      simpa only [eraseMarks, clear] using
        Step.complete (base := base) (d := d) (eraseMarks s) tx x pending h
    case cpuWrite c v p w x _ hit fits =>
      have clear : mark (fun _ => false) p w false = fun _ => false := by
        funext a
        simp [mark]
      simpa only [eraseMarks, store, clear] using
        Step.cpuWrite (base := base) (d := d) (eraseMarks s) c v p w x false hit fits

/-- Replace only a CPU's language continuation. In particular the TLB is
still the hardware cache and can be changed by any subsequent walk. -/
def withControl {P : Platform} (s : MachineState P) (c : CpuId) (x : P.ControlState) : MachineState P :=
  { s with cpus := fun k => { s.cpus k with control := if k = c then x else (s.cpus k).control } }

theorem control_frame {s t : State base d} {l} (h : Step base d s l t)
    (c : CpuId) (x : base.ControlState) :
    (t.cpus c).control = (s.cpus c).control ∧
    Step base d (withControl s c x) l (withControl t c x) := by
  constructor
  · cases h <;> try rfl
    all_goals simp only [update]; split <;> simp_all
  have transport {l u v} (h : Step base d (withControl s c x) l u) (eq : u = v) :
      Step base d (withControl s c x) l v := eq ▸ h
  cases h
  case io _ _ _ _ _ h => exact .io _ _ _ _ _ _ h
  case flush _ _ _ h => exact .flush _ _ _ _ h
  case autonomous _ _ _ kind h => exact .autonomous _ _ _ _ kind h
  case raise _ _ _ h => exact .raise _ _ _ _ h
  case issue _ _ _ _ _ _ permit h => exact .issue _ _ _ _ _ _ _ permit h
  case complete _ _ pending h => exact .complete _ _ _ pending h
  case revoke => exact .revoke _ _ _
  case invalidate => exact .invalidate _ _ _
  case cpuRead => apply Step.cpuRead <;> assumption
  case cpuWrite => apply Step.cpuWrite <;> assumption
  case dropRef => exact .dropRef _ _ _
  case unmap => exact .unmap _ _ _
  case shootdown => exact .shootdown _ _ _
  case revokeAll => exact .revokeAll _ _
  case flushCaches => exact .flushCaches _
  case free => exact .free _ _
  case' walk k v miss => refine transport (.walk _ k v miss) ?_
  case' invlpg k v => refine transport (.invlpg _ k v) ?_
  all_goals
    simp only [withControl]
    congr 1
    funext i
    simp only [update]
    split <;> simp_all

/-- One possible schedule drains just this device, with one physical
bus completion per pending write. No progress or fairness is assumed. -/
theorem flush_queue (s : State base d) (dev : DeviceId) :
    Steps (machine base d) s (List.replicate (s.bus dev).length .tau)
      { s with devices := update s.devices dev (Bus.drain d (s.devices dev) (s.bus dev))
               bus := update s.bus dev [] } := by
  generalize eq : s.bus dev = q
  induction q generalizing s with
  | nil =>
    have idUpdate {α : Type} (f : Nat → α) : update f dev (f dev) = f := by
      funext i
      by_cases h : i = dev <;> simp [update, h]
    simp only [Bus.drain, List.foldl_nil, idUpdate]
    rw [show update s.bus dev [] = s.bus by rw [← eq, idUpdate]]
    exact .refl _
  | cons x q ih =>
    obtain ⟨r, v⟩ := x
    let t := d.write (s.devices dev) r v
    have flush : Bus.flush d (s.devices dev) (s.bus dev) = some (t, q) := by rw [eq]; rfl
    rw [List.length_cons, List.replicate_succ]
    refine .step (.flush s dev t q flush) ?_
    have tail := ih { s with devices := update s.devices dev t, bus := update s.bus dev q }
      (by simp [update])
    have overwrite {α : Type} (f : Nat → α) (x y : α) :
        update (update f dev x) dev y = update f dev y := by
      funext i
      by_cases h : i = dev <;> simp [update, h]
    have here : update s.devices dev t dev = t := by simp [update]
    simpa only [overwrite, here, Bus.drain, List.foldl_cons, t] using tail

def Free (s : State base d) (r : Region) : Prop :=
  ∀ p, r p = true → s.memorySys.freed p = true

def NoLiveCPU (s : State base d) (r : Region) : Prop :=
  (∀ c p, p ∈ s.memorySys.refs c → r p = false) ∧
  ∀ c v p, s.memorySys.tables c v = some p → r p = false

def NoDeviceRights (s : State base d) (r : Region) : Prop :=
  ∀ n v m, s.iommu.translations n v = some m → r m.pa = false

def NoOutstandingDMA (s : State base d) (r : Region) : Prop :=
  ∀ t ∈ s.iommu.outstanding, r t.pa = false

def NoStaleTranslations (s : State base d) (r : Region) : Prop :=
  (∀ c v p, (s.cpus c).tlb v = some p → r p = false) ∧
  ∀ dev v m, s.iommu.iotlb dev v = some m → r m.pa = false

def Isolated (s : State base d) (r : Region) : Prop :=
  NoLiveCPU s r ∧ NoDeviceRights s r ∧ NoOutstandingDMA s r ∧ NoStaleTranslations s r

/-- After revocation the tables must exclude the region, but cache hits
may still name it. Each such alias needs an invalidation in the remaining
trace. A device-wide invalidation covers all IOVAs of that device. -/
def Covered (s : State base d) (r : Region) (tr : Trace) : Prop :=
  (∀ c v p, s.memorySys.tables c v = some p → r p = false) ∧ NoDeviceRights s r ∧
  (∀ c v p, (s.cpus c).tlb v = some p → r p = false ∨
    Label.vis (.tlbInvalidate c (some v.addr)) ∈ tr) ∧
  (∀ dev v m, s.iommu.iotlb dev v = some m → r m.pa = false ∨
    Label.vis (.iommuInvalidate dev (some v.addr)) ∈ tr ∨
    Label.vis (.iommuInvalidate dev none) ∈ tr)

private theorem lookup_source {s : IommuState} {dev : DeviceId} {v : DeviceVA} {m : Mapping}
    (hit : s.lookup dev v = some m) :
    s.iotlb dev v = some m ∨ ∃ n, s.translations n v = some m := by
  unfold IommuState.lookup at hit
  cases hc : s.iotlb dev v with
  | some x => exact .inl (by simpa [hc, eq_comm] using hit)
  | none =>
    simp [hc, Option.bind_eq_some_iff] at hit
    exact .inr ⟨_, hit.choose_spec.2⟩

/-- No intervening walk or DMA submission can restore a revoked alias
after its invalidation. Submissions through older hits are still possible
and must be drained independently before release. -/
theorem covered_step {s t : State base d} {l : Label} {r : Region} {tr : Trace}
    (h : Covered s r (l :: tr)) (hs : Step base d s l t) : Covered t r tr := by
  obtain ⟨pt, rights, cpu, io⟩ := h
  cases hs with
  | io c dev a _ _ _ =>
    cases a with
    | mk space _ _ _ write =>
      cases space <;> cases write <;> simp [Bus.Access.event] at cpu io <;>
        exact ⟨pt, rights, cpu, io⟩
  | issue dev id v data tx next _ submit =>
    obtain ⟨m, hit, _, _, tables, cached⟩ := IommuState.submit_spec submit
    have rest : Covered s r tr := by
      cases htx : tx.payload.isSome <;> simp [transferEvent, htx] at cpu io <;>
        exact ⟨pt, rights, cpu, io⟩
    refine ⟨pt, ?_, rest.2.2.1, ?_⟩
    · intro k a x hx
      exact rights k a x (by simpa only [tables] using hx)
    · intro k a x hx
      simp only [cached] at hx
      split at hx
      · rename_i eq
        obtain ⟨rfl, rfl⟩ := eq
        obtain rfl := Option.some.inj hx
        rcases lookup_source hit with old | ⟨n, fresh⟩
        · exact rest.2.2.2 _ _ _ old
        · exact .inl (rights n _ _ fresh)
      · exact rest.2.2.2 k a x hx
  | revoke n v =>
    simp at cpu io
    refine ⟨pt, ?_, cpu, io⟩
    intro k a m hit
    simp only [IommuState.unmap] at hit
    split at hit
    · contradiction
    · exact rights k a m hit
  | invalidate dev v =>
    simp at cpu
    refine ⟨pt, rights, cpu, ?_⟩
    intro k a m hit
    simp only [IommuState.invalidate] at hit
    split at hit
    · contradiction
    · rename_i missed
      specialize io k a m hit
      cases v with
      | none => simp at io missed; grind
      | some b => cases b; cases a; simp at io missed; grind
  | unmap c v =>
    simp at cpu io
    refine ⟨?_, rights, cpu, io⟩
    intro k a p hit
    simp only [update] at hit
    split at hit
    · simp only [MMU.invlpg] at hit
      split at hit
      · contradiction
      · exact pt c a p hit
    · exact pt k a p hit
  | walk c v miss =>
    simp at cpu io
    refine ⟨pt, rights, ?_, io⟩
    intro k a p hit
    simp only [update, MMU.translate, miss, MMU.walk] at hit
    split at hit
    · rename_i eq
      subst k
      simp only at hit
      split at hit
      · exact .inl (pt c v p hit)
      · exact cpu c a p hit
    · exact cpu k a p hit
  | invlpg c v =>
    simp at io
    refine ⟨pt, rights, ?_, io⟩
    intro k a p hit
    by_cases eq : k = c
    · subst k
      simp only [update, ↓reduceIte, MMU.invlpg] at hit
      split at hit
      · contradiction
      · rename_i missed
        specialize cpu c a p hit
        cases v <;> cases a <;> simp at cpu missed <;> grind
    · simpa [eq] using cpu k a p (by simpa [update, eq] using hit)
  | shootdown ack v =>
    simp at cpu io
    refine ⟨pt, rights, ?_, io⟩
    intro k a p hit
    simp only [MMU.shootdown] at hit
    split at hit
    · simp only [MMU.invlpg] at hit
      split at hit
      · contradiction
      · exact cpu k a p hit
    · exact cpu k a p hit
  | revokeAll region =>
    simp at cpu io
    refine ⟨?_, ?_, cpu, io⟩
    · intro c v p hp
      simp [revokeRegion, Option.filter_eq_some_iff] at hp
      exact pt c v p hp.1
    · intro n v m hm
      simp [revokeRegion, Option.filter_eq_some_iff] at hm
      exact rights n v m hm.1
  | flushCaches => exact ⟨pt, rights, by simp [flushAll]⟩
  | _ => simp at cpu io; exact ⟨pt, rights, cpu, io⟩

/-- Neither a refill nor a new autonomous request can reintroduce a reference
to an isolated region. This statement does not require the allocator to be safe. -/
theorem isolated_step {s t : State base d} {l : Label} {r : Region}
    (safe : Isolated s r) (hs : Step base d s l t) : Isolated t r := by
  obtain ⟨⟨refs, pt⟩, rights, pending, cpu, io⟩ := safe
  have before : Covered s r [l] :=
    ⟨pt, rights, fun c v p h => .inl (cpu c v p h), fun k a m h => .inl (io k a m h)⟩
  have after := covered_step before hs
  simp [Covered] at after
  refine ⟨⟨?_, after.1⟩, after.2.1, ?_, after.2.2⟩
  · cases hs with
    | dropRef c p =>
      intro k a h
      simp only [update] at h
      split at h
      · exact refs c a (List.mem_of_mem_erase h)
      · exact refs k a h
    | _ => exact refs
  · cases hs with
    | issue dev id v data tx next _ submit =>
      obtain ⟨m, hit, dest, queued, _⟩ := IommuState.submit_spec submit
      intro x hx
      simp only [queued, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [dest]
        rcases lookup_source hit with old | ⟨n, fresh⟩
        · exact io dev v m old
        · exact rights n v m fresh
      · exact pending x hx
    | complete => exact fun x hx => pending x (List.mem_of_mem_erase hx)
    | _ => exact pending

/-- Check the full RAM footprint. Completion labels carry only an identifier,
so memory preservation must also account for pending transactions. -/
def Avoids (r : Region) : Label → Prop
  | .vis (.memRead _ _ p w ..) | .vis (.memWrite _ _ p w ..)
  | .vis (.dmaRead _ _ p w) | .vis (.dmaWrite _ _ p w) => DisjointBytes r p w
  | _ => True

theorem isolated_range {s : State base d} {r : Region} {c : CpuId} {v : CpuVA}
    {p : PhysAddr} {w : Nat} (safe : Isolated s r)
    (hit : MMU.hitRange (s.cpus c).tlb v p w = true) : DisjointBytes r p w :=
  fun i hi => safe.2.2.2.1 c _ _ (MMU.hitRange_byte hit i hi)

theorem isolated_access {s t : State base d} {l : Label} {r : Region}
    (safe : Isolated s r) (hs : Step base d s l t) :
    Avoids r l ∧ ∀ p, r p = true → t.memory p = s.memory p := by
  have after := isolated_step safe hs
  cases hs with
  | io c dev a _ _ _ => cases a with
    | mk space addr width value write => cases space <;> cases write <;> exact ⟨trivial, fun _ _ => rfl⟩
  | issue dev id v data tx next _ submit =>
    obtain ⟨_, _, _, queued, _⟩ := IommuState.submit_spec submit
    have good := after.2.2.1 tx (by simp [queued])
    have away : DisjointBytes r tx.pa 1 := by
      intro i hi
      have : i = 0 := by omega
      simpa [this] using good
    unfold transferEvent
    split <;> exact ⟨away, fun _ _ => rfl⟩
  | complete tx _ ht _ =>
    refine ⟨trivial, fun p hp => ?_⟩
    have ne : p ≠ tx.pa := by
      intro eq
      rw [eq, safe.2.2.1 tx ht] at hp
      contradiction
    simp only [commit]
    cases tx.payload <;> simp [ne]
  | cpuRead c v p w hit => exact ⟨isolated_range (c := c) safe hit, fun _ _ => rfl⟩
  | cpuWrite c v p w x _ hit _ =>
    have away := isolated_range (c := c) safe hit
    exact ⟨away, writeLE_preserves away s.memory x⟩
  | _ => exact ⟨trivial, fun _ _ => rfl⟩

/-- Reclamation protects deferred values as well as physical bytes.
A write of identical bytes could otherwise silently clear poison. -/
theorem isolated_marks {s t : State base d} {l : Label} {r : Region}
    (safe : Isolated s r) (hs : Step base d s l t) (a : PhysAddr) (ha : r a = true) :
    t.memorySys.poison a = s.memorySys.poison a := by
  cases hs with
  | complete tx _ ht _ =>
    have ne : a ≠ tx.pa := fun eq => by simp [eq, safe.2.2.1 tx ht] at ha
    simp [completeMarks, ne]
  | cpuWrite c v p w x value hit _ =>
    have away := isolated_range (c := c) safe hit
    simp only [store, mark]
    split
    · rename_i inside
      have h := away _ inside.2
      simp [Nat.add_sub_of_le inside.1, ha] at h
    · rfl
  | _ => rfl

def drained (s : State base d) (r : Region) : Prop :=
  (∀ c, (s.memorySys.refs c).any r = false) ∧
  s.iommu.outstanding.any (fun t => r t.pa) = false

theorem isolated_of_drained {s : State base d} {r : Region}
    (covered : Covered s r []) (h : drained s r) : Isolated s r := by
  obtain ⟨hc, hd⟩ := h
  simp [List.any_eq_false] at hc hd
  simp [Covered] at covered
  exact ⟨⟨hc, covered.1⟩, covered.2.1, hd, covered.2.2⟩

theorem teardown_isolated (s : State base d) (r : Region) (h : drained s r) :
    Isolated (flushAll (revokeRegion s r)) r := by
  refine isolated_of_drained ⟨?_, ?_, ?_, ?_⟩ h
  · intro c v p hp
    simp [flushAll, revokeRegion, Option.filter_eq_some_iff] at hp
    exact hp.2
  · intro n v m hm
    simp [flushAll, revokeRegion, Option.filter_eq_some_iff] at hm
    exact hm.2
  · simp [flushAll]
  · simp [flushAll]

/-- The teardown establishes a reachable free state for any drained input,
including one with stale translations before the shootdown. -/
theorem teardown_reaches_free (s : State base d) (r : Region) (h : drained s r) :
    ∃ t, Steps (machine base d) s [.tau, .tau, .tau] t ∧ Free t r ∧ Isolated t r := by
  have release := Step.free (flushAll (revokeRegion s r)) r
  refine ⟨_, .step (.revokeAll s r) (.step (.flushCaches _) (.single release)),
    ?_, isolated_step (teardown_isolated s r h) release⟩
  intro p hp
  simp [hp]

/-- Program steps may change local execution state independently of the
hardware as long as they preserve isolation once established. -/
theorem reclamation_of_preservation (M : MachineSemantics (platform base d))
    (init : State base d) (r : Region) (allocated : ¬ Free init r)
    (preserve : ∀ s l t, Isolated s r → M.step s l t → Isolated t r)
    (order : ∀ s l t, M.step s l t → ¬ Free s r → Free t r →
      ∃ before : State base d, drained before r ∧ s = flushAll (revokeRegion before r)) :
    ∀ t, Reachable M init t → Free t r → Isolated t r := by
  apply Reachable.invariant_induction (Inv := fun u => Free u r → Isolated u r)
  · exact fun h => False.elim (allocated h)
  intro s l t ih hs freed
  apply preserve s l t _ hs
  by_cases already : Free s r
  · exact ih already
  obtain ⟨before, drain, rfl⟩ := order s l t hs already freed
  exact teardown_isolated before r drain

/-- The enclosing program must refine hardware steps and show that the
first release follows a drain, revocation and acknowledged flush. The raw
hardware relation alone permits an unsafe release. -/
theorem reclamation_invariant (M : MachineSemantics (platform base d))
    (init : State base d) (r : Region) (allocated : ¬ Free init r)
    (hardware : ∀ s l t, M.step s l t → (machine base d).step s l t)
    (order : ∀ s l t, M.step s l t → ¬ Free s r → Free t r →
      ∃ before : State base d, drained before r ∧ s = flushAll (revokeRegion before r)) :
    ∀ t, Reachable M init t → Free t r →
      NoLiveCPU t r ∧ NoDeviceRights t r ∧ NoOutstandingDMA t r ∧ NoStaleTranslations t r := by
  exact reclamation_of_preservation M init r allocated
    (fun s l t safe hs => isolated_step safe (hardware s l t hs)) order

/-- Account separately for each device, even when transaction identifiers
or interrupt vectors coincide. -/
def submitted (dev : DeviceId) : Label → Bool
  | .vis (.dmaRead k ..) | .vis (.dmaWrite k ..) => k == dev
  | _ => false

def completed (dev : DeviceId) : Label → Bool
  | .vis (.dmaCompletion k _) => k == dev
  | _ => false

def raised (dev : DeviceId) : Label → Bool
  | .vis (.irqRaise k _) => k == dev
  | _ => false

variable {cfg : DeviceConfig}

def ValidDevices (cfg : DeviceConfig) (s : State base cfg.spec) : Prop :=
  ∀ dev, Bus.Valid cfg (s.devices dev) (s.bus dev)

theorem valid_devices_step (ok : cfg.validBank = true)
    {s t : State base cfg.spec} {l} (inv : ValidDevices (base := base) cfg s)
    (h : Step base cfg.spec s l t) : ValidDevices (base := base) cfg t := by
  have changed (k : DeviceId) (x : Bank) (q : Bus.Queue)
      (good : Bus.Valid cfg x q) (dev : DeviceId) :
      Bus.Valid cfg (update s.devices k x dev) (update s.bus k q dev) := by
    by_cases e : dev = k
    · simpa [update, e] using good
    · simpa [update, e] using inv dev
  have action (k : DeviceId) (a : Action) (x : Bank)
      (step : cfg.advance (s.devices k) a x) (dev : DeviceId) :
      Bus.Valid cfg (update s.devices k x dev) (s.bus dev) := by
    by_cases e : dev = k
    · subst dev
      simp only [update]
      exact ⟨DeviceConfig.advance_invariant ok (inv k).1 step, (inv k).2⟩
    · simpa [update, e] using inv dev
  cases h with
  | io c k a x q h => exact changed k x q (Bus.issue_valid ok (inv k) h)
  | flush k x q h => exact changed k x q (Bus.flush_valid ok (inv k) h)
  | autonomous k a x _ h => exact action k a x h
  | raise k v x h => exact action k (.raise v) x h
  | complete tx x _ h => exact action tx.dev (.complete tx.id (s.memory tx.pa)) x h
  | _ => exact inv

/-- Outstanding transfers balance exactly. An autonomous reset can discard
unused completions, so the second balance is an inequality. -/
def Balance (dev : DeviceId) (s : State base cfg.spec) (l : Label)
    (t : State base cfg.spec) : Prop :=
  t.iommu.outstanding.countP (fun x => x.dev == dev) + (completed dev l).toNat =
    s.iommu.outstanding.countP (fun x => x.dev == dev) + (submitted dev l).toNat ∧
  (t.devices dev : Bank).completions + (raised dev l).toNat ≤
    (s.devices dev : Bank).completions + (completed dev l).toNat

theorem step_balance (dev : DeviceId) (ordered : cfg.completionBeforeIrq = true)
    {s t : State base cfg.spec} {l}
    (h : Step base cfg.spec s l t) : Balance (base := base) (cfg := cfg) dev s l t := by
  cases h with
  | io c k a x q h =>
    have same := Bus.issue_credit (cfg := cfg) h
    have eq : ((update s.devices k x dev) : Bank).completions =
        (s.devices dev : Bank).completions := by
      by_cases e : dev = k <;> simp [update, e, same]
    cases a with
    | mk space _ _ _ write =>
      cases space <;> cases write <;>
        exact ⟨rfl, Nat.le_of_eq (congrArg (· + 0) eq)⟩
  | flush k x q h =>
    have same := Bus.flush_credit (cfg := cfg) h
    by_cases e : dev = k <;> simp [Balance, update, submitted, completed, raised, e, same]
  | autonomous k a x kind h =>
    by_cases e : dev = k
    · subst dev
      change cfg.advance _ a x at h
      rcases kind with rfl | rfl | rfl <;>
        simp [DeviceConfig.advance] at h <;>
        simp [Balance, update, submitted, completed, raised, h, DeviceConfig.initial]
    · simp [Balance, submitted, completed, raised, update, e]
  | raise k v x h =>
    have credit := (cfg.irq_requires_completion _ _ _ ordered h).2
    by_cases e : dev = k
    · subst dev
      simp [Balance, submitted, completed, raised, update, credit]
    · simp [Balance, submitted, completed, raised, update, e, Bool.toNat, Ne.symm e]
  | issue k id v data tx next _ h =>
    obtain ⟨_, _, _, queued, _⟩ := IommuState.submit_spec h
    unfold transferEvent
    split <;> simp [Balance, submitted, completed, raised, queued, List.countP_cons,
      Bool.toNat]
  | complete tx x pending h =>
    have count := (List.perm_cons_erase pending).countP_eq (fun t => t.dev == dev)
    rw [List.countP_cons] at count
    change x = { (s.devices tx.dev : Bank) with
      completions := (s.devices tx.dev : Bank).completions + 1, lastData := s.memory tx.pa } at h
    refine ⟨by simpa [completed, submitted, Bool.toNat] using count.symm, ?_⟩
    by_cases e : dev = tx.dev <;> simp [raised, completed, update, h, e]
  | _ => exact ⟨rfl, Nat.le_refl _⟩

/-- Every finite prefix has enough submissions and completions, including
operations carried in from before the trace. Counts use the same device. -/
def Ordered (dev : DeviceId) (pending credit : Nat) (tr : Trace) : Prop :=
  ∀ pre : Trace, pre <+: tr →
    pre.countP (raised dev) ≤ credit + pre.countP (completed dev) ∧
    pre.countP (completed dev) ≤ pending + pre.countP (submitted dev)

theorem ordered_of_balance {M : MachineSemantics (platform base cfg.spec)}
    (dev : DeviceId)
    (balance : ∀ s l t, M.step s l t → Balance (base := base) (cfg := cfg) dev s l t)
    {s t tr} (run : Steps M s tr t) :
    Ordered dev (s.iommu.outstanding.countP (fun x => x.dev == dev))
      (s.devices dev : Bank).completions tr := by
  intro pre hp
  induction run generalizing pre with
  | refl => simp at hp; simp [hp]
  | @step a b c l tr h _ ih =>
    cases pre with
    | nil => simp
    | cons x xs =>
      obtain ⟨rfl, rest⟩ := List.cons_prefix_cons.mp hp
      obtain ⟨pending, credit⟩ := balance a _ b h
      obtain ⟨irqs, tx⟩ := ih xs rest
      simp [List.countP_cons, Bool.toNat] at pending credit ⊢
      constructor <;> omega

/-- A concrete device and bus must refine the configured hardware from
the stated initial pair. The identity label map forbids hiding an early
IRQ or inserting an unobserved completion. -/
def deviceBinding {P : Platform} (actual : MachineSemantics P) (init : MachineState P)
    (base : Platform) (cfg : DeviceConfig) (start : State base cfg.spec) : Assumption :=
  ⟨cfg.name, .deviceSpec,
    ∃ sim : ForwardSim actual (machine base cfg.spec) some, sim.rel init start⟩

theorem identity_trace (tr : Trace) : mapTrace some tr = tr := by
  induction tr with
  | nil => rfl
  | cons _ _ ih => simp [mapTrace, ih]

theorem external_irq_order {P : Platform} {actual : MachineSemantics P}
    {init : MachineState P} {start : State base cfg.spec}
    (holds : AllAssumptionsHold [deviceBinding actual init base cfg start])
    (dev : DeviceId) (ordered : cfg.completionBeforeIrq = true)
    {tr t} (run : Steps actual init tr t) :
    Ordered dev (start.iommu.outstanding.countP (fun x => x.dev == dev))
      (start.devices dev : Bank).completions tr := by
  obtain ⟨sim, related⟩ := holds.1
  obtain ⟨_, path, _⟩ := sim.sound_steps run related
  rw [identity_trace] at path
  exact ordered_of_balance (base := base) (cfg := cfg) dev
    (fun _ _ _ h => step_balance dev ordered h) path

end Solver.Machine.DMA
