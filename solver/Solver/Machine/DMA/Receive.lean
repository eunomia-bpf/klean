import Solver.Machine.DMA.Drain

/-!
Reconstruct an inbound byte buffer from a queue snapshot and a trace.
Completion labels carry no address or data. Resolve each against the
pinned transfer once, even if another device uses the same numeric ID or
a later request reuses the key. Conflicting writes follow completion order.
-/
namespace Solver.Machine.DMA.Receive
open Solver.Core Drain

attribute [local instance] lexOrd

abbrev Pending := Std.TreeMap Key Transfer
abbrev Writes := Std.TreeMap PhysAddr UInt8

def writes (r : Region) (x : Transfer) : Bool := r x.pa && x.payload.isSome

def index (r : Region) (xs : List Transfer) : Pending :=
  xs.foldr (fun x q => if writes r x then q.insert (key x) x else q) ∅

/-- A write issue hides the new ID and payload. Reject it only if it
targets the observed region. Check every byte of a CPU store. -/
def quiet (r : Region) : Label → Bool
  | .vis (.dmaWrite _ _ pa _) => !r pa
  | .vis (.memWrite _ _ pa w ..) =>
    (List.range w).all fun i => !r (pa.toNat + i).toUInt64
  | _ => true

structure Replay where
  pending : Pending
  bytes : Writes := ∅

def advance (a : Replay) (l : Label) : Replay :=
  match completion l with
  | none => a
  | some k =>
    let bytes := match a.pending[k]? with
      | some tx => match tx.payload with
        | some v => a.bytes.insert tx.pa v
        | none => a.bytes
      | none => a.bytes
    ⟨a.pending.erase k, bytes⟩

/-- Require all initial writes into the region to retire. Reads and
unrelated DMA may still be pending, so success does not authorize free. -/
def check (r : Region) (xs : List Transfer) (tr : Trace) : Option Writes := do
  guard (tr.all (quiet r))
  let out := tr.foldl advance { pending := index r xs }
  guard out.pending.isEmpty
  return out.bytes

def Tracks (r : Region) (q : Pending) (xs : List Transfer) : Prop :=
  ∀ k x, q[k]? = some x ↔ x ∈ xs ∧ key x = k ∧ writes r x = true

private theorem without_key {xs : List Transfer} {x : Transfer} (u : Unique (x :: xs))
    (y : Transfer) (hy : y ∈ xs) : key x ≠ key y := by
  have h := u (key x)
  simp [multiplicity] at h
  exact fun e => h y hy e.symm

theorem index_tracks (r : Region) (xs : List Transfer) (u : Unique xs) :
    Tracks r (index r xs) xs := by
  induction xs with
  | nil => simp [Tracks, index]
  | cons x xs ih =>
    have tail : Unique xs := by
      intro k
      have h := u k
      simp only [multiplicity, List.countP_cons] at *
      omega
    intro k y
    have fresh := without_key u y
    change (if writes r x then (index r xs).insert (key x) x else index r xs)[k]? = _ ↔ _
    have recEq := ih tail k y
    cases h : writes r x <;> simp [Std.TreeMap.getElem?_insert] <;> grind

variable {r : Region} {q : Pending} {xs : List Transfer}

private theorem Tracks.lookup (h : Tracks r q xs) {x : Transfer}
    (mem : x ∈ xs) (u : Unique xs) :
    q[key x]? = if writes r x then some x else none := by
  split
  · exact (h _ _).mpr ⟨mem, rfl, by assumption⟩
  cases e : q[key x]? with
  | none => rfl
  | some y =>
    obtain ⟨hy, eq, hit⟩ := (h _ _).mp e
    have perm := List.perm_cons_erase mem
    have unique : Unique (x :: xs.erase x) := fun k => by
      unfold multiplicity
      rw [← perm.countP_eq]
      exact u k
    rcases List.mem_cons.mp (perm.mem_iff.mp hy) with rfl | tail
    · contradiction
    exact False.elim (without_key unique y tail eq.symm)

private theorem Tracks.retire (h : Tracks r q xs) {x : Transfer}
    (mem : x ∈ xs) (u : Unique xs) :
    Tracks r (q.erase (key x)) (xs.erase x) := by
  have perm := List.perm_cons_erase mem
  have unique : Unique (x :: xs.erase x) := fun k => by
    unfold multiplicity
    rw [← perm.countP_eq]
    exact u k
  intro k y
  have fresh := without_key unique y
  simp [Std.TreeMap.getElem?_erase, h k y, perm.mem_iff]
  grind

variable {base : Platform} {d : DeviceSpec}

/-- The projected bytes augment the original memory. Absence preserves
both projections, including a marked byte's concrete representation. -/
def Agrees (r : Region) (s t : State base d) (out : Writes) : Prop :=
  ∀ pa, r pa = true →
    t.memory pa = out[pa]?.getD (s.memory pa) ∧
    t.memorySys.poison pa = (out[pa]?.isNone && s.memorySys.poison pa)

structure Represents (r : Region) (s t : State base d) (a : Replay) : Prop where
  unique : Unique t.iommu.outstanding
  tracks : Tracks r a.pending t.iommu.outstanding
  agrees : Agrees r s t a.bytes

variable {s t u : State base d} {a : Replay} {l : Label}

private theorem Represents.complete (inv : Represents r s t a) (x : Transfer)
    (mem : x ∈ t.iommu.outstanding) (next : d.State) :
    Represents r s
      { t with
        devices := update t.devices x.dev next
        memory := commit t.memory x
        memorySys := { t.memorySys with poison := completeMarks t.memorySys.poison x }
        iommu := { (t.iommu : IommuState) with outstanding := t.iommu.outstanding.erase x } }
      (advance a (.vis (.dmaCompletion x.dev x.id))) := by
  refine ⟨(Change.retire x mem).unique inv.unique, inv.tracks.retire mem inv.unique, ?_⟩
  intro pa inside
  have old := inv.agrees pa inside
  simp only [advance, completion, show (x.dev, x.id) = key x from rfl, inv.tracks.lookup mem inv.unique]
  by_cases eq : pa = x.pa
  · subst pa
    cases h : x.payload <;>
      simp [writes, commit, completeMarks, h, inside, old]
  · cases h : x.payload <;> cases hit : r x.pa <;>
      simp [writes, commit, completeMarks, h, hit, eq, Ne.symm eq,
        Std.TreeMap.getElem?_insert, old]

theorem Represents.step (inv : Represents r s t a) (step : Step base d t l u)
    (ok : quiet r l = true) : Represents r s u (advance a l) := by
  have uniq := (step_change step).unique inv.unique
  cases step with
  | complete x next mem _ => exact inv.complete x mem next
  | issue dev id v data tx io _ sub =>
    obtain ⟨_, _, _, queued, _⟩ := IommuState.submit_spec sub
    have miss : writes r tx = false := by
      unfold transferEvent at ok
      split at ok <;> simp_all only [quiet, Bool.not_eq_true', writes, Bool.and_eq_false_iff,
        Bool.not_eq_true, true_or, or_true]
    have idle : advance a (.vis (transferEvent tx)) = a := by
      unfold transferEvent
      split <;> rfl
    rw [idle]
    refine ⟨uniq, ?_, inv.agrees⟩
    change Tracks r a.pending io.outstanding
    rw [queued]
    intro k y
    rw [inv.tracks]
    simp only [List.mem_cons]
    grind
  | cpuWrite c v p w x value _ _ =>
    have away : DisjointBytes r p w := by simpa [quiet, List.all_eq_true, DisjointBytes] using ok
    refine ⟨uniq, inv.tracks, ?_⟩
    intro pa inside
    simp only [advance, completion, store, mark, writeLE_preserves away _ _ pa inside]
    split
    · rename_i h
      have bad := away _ h.2
      simp [Nat.add_sub_of_le h.1, inside] at bad
    · exact inv.agrees pa inside
  | io c dev access _ _ _ =>
    cases access with
    | mk space _ _ _ write =>
      cases space <;> cases write <;> exact ⟨uniq, inv.tracks, inv.agrees⟩
  | _ => exact ⟨uniq, inv.tracks, inv.agrees⟩

/-- A language extension may change CPU control without changing the
pinned queue, physical memory or its poison marks. -/
def Projects (M : MachineSemantics (platform base d)) : Prop :=
  ∀ s t u a r l, Represents r s t a → M.step t l u → quiet r l = true →
    Represents r s u (advance a l)

variable {M : MachineSemantics (platform base d)}

theorem replay_sound (proj : Projects M) {tr : Trace} (run : Steps M t tr u)
    (inv : Represents r s t a) (ok : tr.all (quiet r) = true) :
    Represents r s u (tr.foldl advance a) := by
  induction run generalizing a with
  | refl => exact inv
  | step h _ ih =>
    obtain ⟨front, tail⟩ := Bool.and_eq_true_iff.mp ok
    exact ih (proj _ _ _ _ _ _ inv h front) tail

theorem check_sound (proj : Projects M) {tr : Trace} {out : Writes} (run : Steps M s tr t)
    (uniq : Unique s.iommu.outstanding)
    (ok : check r s.iommu.outstanding tr = some out) :
    Agrees r s t out ∧ ∀ x ∈ t.iommu.outstanding, writes r x = false := by
  let start : Replay := { pending := index r s.iommu.outstanding }
  have init : Represents r s s start :=
    ⟨uniq, index_tracks _ _ uniq, by simp [Agrees, start]⟩
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def,
    Option.some.injEq] at ok
  split at ok <;> simp [failure] at ok
  rename_i clean
  obtain ⟨empty, rfl⟩ := ok
  have inv := replay_sound proj run init clean
  refine ⟨inv.agrees, fun x mem => Bool.eq_false_iff.mpr fun hit => ?_⟩
  have found := (inv.tracks (key x) x).mpr ⟨mem, rfl, hit⟩
  rw [Std.TreeMap.getElem?_of_isEmpty empty] at found
  contradiction

theorem hardware_projection (base : Platform) (d : DeviceSpec) :
    Projects (machine base d) := fun _ _ _ _ _ _ inv step ok => inv.step step ok

/-- Pin a permitted write through the current IOTLB or domain tables.
The caller supplies only the device address and data, never the destination. -/
def submit (base : Platform) (d : DeviceSpec) (s : State base d) (dev : DeviceId)
    (id : Nat) (v : DeviceVA) (byte : UInt8) :
    Option { t // ∃ tx, Step base d s (.vis (transferEvent tx)) t } :=
  if permit : d.dmaAllowed (s.devices dev) v.addr true then
    match h : s.iommu.submit dev id v (some byte) with
    | none => none
    | some (tx, io) => some ⟨_, tx, .issue s dev id v (some byte) tx io permit h⟩
  else none

/-- Construct a witness for a bank-only completion window. Unlike the
projection above, this also checks that each scheduled label is possible.
It never invents a request, completion credit or interrupt delivery. -/
def bankStep (base : Platform) (cfg : DeviceConfig) (s : State base cfg.spec) (l : Label) :
    Option { t // Step base cfg.spec s l t } :=
  match l with
  | .vis (.dmaCompletion dev id) => do
    let pending := fun x : Transfer => key x == (dev, id)
    match found : s.iommu.outstanding.find? pending with
    | none => failure
    | some x =>
      have eq : key x = (dev, id) := eq_of_beq (show pending x = true from List.find?_some found)
      let devState : Bank := s.devices x.dev
      let next := { devState with completions := devState.completions + 1, lastData := s.memory x.pa }
      let step := Step.complete (base := base) (d := cfg.spec) s x next
        (List.mem_of_find?_eq_some found) (by rfl)
      return ⟨_, by simpa only [(Prod.mk.inj eq).1, (Prod.mk.inj eq).2] using step⟩
  | .vis (.iommuInvalidate dev v) =>
    match v with
    | none => some ⟨_, .invalidate s dev none⟩
    | some va => some ⟨_, .invalidate s dev (some ⟨va⟩)⟩
  | .vis (.irqRaise dev n) =>
    let bank : Bank := s.devices dev
    if ok : n = cfg.vector ∧ (cfg.completionBeforeIrq = true → bank.completions > 0) then
      let next := { bank with completions := bank.completions - 1 }
      some ⟨_, .raise s dev n next ⟨ok.1, ok.2, rfl⟩⟩
    else none
  | _ => none

def bankRun (base : Platform) (cfg : DeviceConfig) (s : State base cfg.spec) :
    (tr : Trace) → Option { t // Steps (machine base cfg.spec) s tr t }
  | [] => some ⟨s, .refl _⟩
  | l :: tr => do
    let ⟨mid, step⟩ ← bankStep base cfg s l
    let ⟨t, tail⟩ ← bankRun base cfg mid tr
    return ⟨t, .step step tail⟩

end Solver.Machine.DMA.Receive
