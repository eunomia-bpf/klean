import Device

/-! Resolve the dynamic-major search and the publication slot from a
    single snapshot of chrdevs under chrdevs_lock. -/
namespace Device
open Entry

abbrev Buckets := Nat → List Node

def index (m : Word) := m.toNat % 255

/-- Successor blocks up to the selected-major phi or the retry test.
    At 9 the cursor is the link, first the bucket head, then cd->next.
    At 10 compare only the major, regardless of the minor interval. -/
def probe (r : Route) (m : Word) : List Node → List Nat × Bool
  | [] => ([12], true)
  | n :: ns =>
    if enabled r (fun _ => some (decide (n.key.major = m))) 10 11 then ([10,11], false)
    else
      let (ds, ok) := probe r m ns
      (10 :: 9 :: ds, ok)

theorem probed (m : Word) (ns : List Node) :
    (probe reviewed.reserve m ns).2 = true ↔ ∀ n ∈ ns, n.key.major ≠ m := by
  have eq (b : Bool) : enabled reviewed.reserve (fun _ => some b) 10 11 = b := by
    cases b <;> decide
  induction ns with
  | nil => simp [probe]
  | cons n ns ih =>
    rw [probe, eq]
    by_cases h : n.key.major = m <;> simp [h, ih]

/-- The low range skips nonempty buckets even on a hash collision.
    Only the extended range traverses the chain. -/
def trial (r : Route) (buckets : Buckets) (m : Word) : List Nat × Bool :=
  if m.toNat < 255 then
    if enabled r (fun _ => some (buckets m.toNat).isEmpty) 6 12 then ([6,12], true)
    else ([6,7], false)
  else
    let (ds, ok) := probe r m (buckets (index m))
    (8 :: 9 :: ds, ok)

def Available (buckets : Buckets) (m : Word) : Prop :=
  if m.toNat < 255 then buckets m.toNat = []
  else ∀ n ∈ buckets (index m), n.key.major ≠ m

theorem tried (buckets : Buckets) (m : Word) :
    (trial reviewed.reserve buckets m).2 = true ↔ Available buckets m := by
  have eq (b : Bool) : enabled reviewed.reserve (fun _ => some b) 6 12 = b := by
    cases b <;> decide
  unfold trial Available
  split
  · by_cases h : buckets m.toNat = [] <;> simp [eq, h]
  · exact probed m _

def candidates : List Word :=
  ((List.range' 234 21).reverse ++ (List.range' 384 128).reverse).map (BitVec.ofNat 32)

/-- Start at block 5 after the allocation and mutex acquisition.
    Exhaustion follows the -EBUSY phi through unlock and free. -/
def choose (r : Route) (buckets : Buckets) : List Word → List Nat × Option Word
  | [] => ([13,23,24,25], none)
  | m :: ms =>
    let (ds, ok) := trial r buckets m
    if ok then (ds ++ [14], some m)
    else
      let (rest, result) := choose r buckets ms
      (ds ++ rest, result)

theorem first_available (buckets : Buckets) (ms : List Word) :
    match (choose reviewed.reserve buckets ms).2 with
    | none => ∀ k ∈ ms, ¬ Available buckets k
    | some m => ∃ earlier later, ms = earlier ++ m :: later ∧
        (∀ k ∈ earlier, ¬ Available buckets k) ∧ Available buckets m := by
  induction ms with
  | nil => simp [choose]
  | cons k ks ih =>
    rw [choose]
    by_cases ok : (trial reviewed.reserve buckets k).2 = true
    · simp only [ok, ↓reduceIte]
      exact ⟨[], ks, rfl, by simp, (tried buckets k).mp ok⟩
    · have taken := mt (tried buckets k).mpr ok
      simp only [ok]
      cases h : (choose reviewed.reserve buckets ks).2 with
      | none =>
        rw [h] at ih
        exact List.forall_mem_cons.mpr ⟨taken, ih⟩
      | some m =>
        rw [h] at ih
        obtain ⟨xs,ys,rfl,earlier,free⟩ := ih
        exact ⟨k :: xs, ys, rfl, List.forall_mem_cons.mpr ⟨taken,earlier⟩, free⟩

/-- Both loop latches add -1 with the LLVM signed no-wrap flag,
    even on the last iteration. The selected-major phi is nonnegative. -/
theorem candidate_safe {m : Word} (mem : m ∈ candidates) :
    m.toNat ≤ 511 ∧ 0 ≤ m.toInt ∧ m.saddOverflow (-1) = false := by
  have bounds : 234 ≤ m.toNat ∧ m.toNat ≤ 511 := by
    simp only [candidates, List.mem_map, List.mem_append, List.mem_reverse, List.mem_range'] at mem
    obtain ⟨k, range, rfl⟩ := mem
    rw [BitVec.toNat_ofNat]
    rcases range with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> omega
  have pos := BitVec.toInt_eq_toNat_of_lt (x := m) (by omega)
  refine ⟨bounds.2, by omega, ?_⟩
  simp only [BitVec.saddOverflow, pos, show (-1 : Word).toInt = -1 from rfl,
    Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem fresh_major {buckets : Buckets} {m : Word}
    (selected : (choose reviewed.reserve buckets candidates).2 = some m) :
    m.toNat ≤ 511 ∧ ∀ n ∈ buckets (index m), n.key.major ≠ m := by
  have h := first_available buckets candidates
  rw [selected] at h
  obtain ⟨xs,ys,split,_,free⟩ := h
  have mem : m ∈ candidates := by rw [split]; simp
  refine ⟨(candidate_safe mem).1, ?_⟩
  unfold Available at free
  split at free
  · rename_i small
    unfold index
    rw [Nat.mod_eq_of_lt small, free]
    simp
  · exact free

/-- If records are stored in the bucket for their major, the locked
    search rules out this major everywhere in the original table. -/
theorem table_fresh {buckets : Buckets} {m : Word}
    (hashed : ∀ i, ∀ n ∈ buckets i, index n.key.major = i)
    (selected : (choose reviewed.reserve buckets candidates).2 = some m) :
    ∀ i, ∀ n ∈ buckets i, n.key.major ≠ m := by
  intro i n hn same
  have eq := hashed i n hn
  rw [same] at eq
  exact (fresh_major selected).2 n (eq.symm ▸ hn) same

/-- At block 20 the last skipped node is prev, and the first remaining
    node is curr. A null prev selects the head store in block 21. -/
structure Slot where
  steps : List Nat
  skipped : List Node
  rest : List Node

def locate (m : Word) : List Node → Slot
  | [] => ⟨[20], [], []⟩
  | n :: ns =>
    if n.key.major < m then
      let s := locate m ns
      ⟨15 :: 19 :: s.steps, n :: s.skipped, s.rest⟩
    else ⟨[15,16,20], [], n :: ns⟩

/-- For a fresh major, the two comparisons at 15 and 16 suffice.
    The equal-major overlap tests at 17 and 18 are unreachable. -/
theorem located (m : Word) (ns : List Node) (free : ∀ n ∈ ns, n.key.major ≠ m) :
    let s := locate m ns
    s.skipped ++ s.rest = ns ∧ (∀ n ∈ s.skipped, n.key.major < m) ∧
      (∀ n ∈ s.rest.head?, m < n.key.major) := by
  induction ns with
  | nil => simp [locate]
  | cons n ns ih =>
    have ne := free n (by simp)
    have tail := ih (fun a ha => free a (by simp [ha]))
    rw [locate]
    split
    · rename_i below
      exact ⟨congrArg (n :: ·) tail.1, List.forall_mem_cons.mpr ⟨below,tail.2.1⟩, tail.2.2⟩
    · rename_i above
      have gt : m < n.key.major := by
        rw [BitVec.lt_def] at above ⊢
        have : n.key.major.toNat ≠ m.toNat := fun e => ne (BitVec.eq_of_toNat_eq e)
        omega
      simp [gt]

def record (m : Word) (addr : Nat) : Node := ⟨addr, ⟨m,0,1⟩⟩

def publish (buckets : Buckets) (m : Word) (addr : Nat) : Buckets :=
  let s := locate m (buckets (index m))
  fun i => if i = index m then s.skipped ++ record m addr :: s.rest else buckets i

/-- No assumption about the insertion position or uniqueness at removal.
    Use the bucket just published, with no intervening writes to it. -/
theorem roundtrip {buckets : Buckets} {m : Word} (addr : Nat)
    (selected : (choose reviewed.reserve buckets candidates).2 = some m) :
    release reviewed (number m) (publish buckets m addr) =
      some (record m addr, buckets (index m)) := by
  obtain ⟨limit, free⟩ := fresh_major selected
  let s := locate m (buckets (index m))
  have same : s.skipped ++ s.rest = buckets (index m) := (located m _ free).1
  have linked : publish buckets m addr (index m) = s.skipped ++ record m addr :: s.rest := by
    simp [publish, s]
  have unique : ∀ n ∈ s.skipped, n.key ≠ ⟨m,0,1⟩ := by
    intro n hn eq
    exact free n (by rw [← same]; simp [hn]) (congrArg Key.major eq)
  have h := released limit addr _ _ _ linked unique
  rw [same] at h
  exact h

/-- Check every transition between successive probes, including the
    change of ranges and exhaustion. This uses the same 32-bit advance
    and edge checks as the full registration graph. -/
def start (m : Word) := if m.toNat < 255 then 6 else 8
def retryAt (m : Word) := if m.toNat < 255 then 7 else 11

def chain (b : Nat) (n : Word) : List Word → Bool
  | [] => decide (register reviewed.reserve b (if b = 5 then [] else held) n [13,23,24,25] = some (25,failed,384))
  | m :: ms =>
    let t := if b = 5 then [] else held
    decide (register reviewed.reserve b t n [start m] = some (start m,held,m)) &&
      chain (retryAt m) m ms

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem countdown : chain 5 0 candidates = true := by decide

theorem append_path {r b t m xs d u k}
    (step : register r b t m xs = some (d,u,k)) (ys : List Nat) :
    register r b t m (xs ++ ys) = register r d u k ys := by
  induction xs generalizing b t m with
  | nil =>
    simp only [register, Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl,rfl,rfl⟩ := step
    rfl
  | cons x xs ih =>
    rw [List.cons_append, register]
    rw [register] at step
    split at step
    · rename_i edge
      rw [ite_eq_left edge]
      split at step
      · exact ih step
      · contradiction
    · contradiction

theorem probe_path (m : Word) (ns : List Node) (ds : List Nat) :
    let p := probe reviewed.reserve m ns
    register reviewed.reserve 9 held m (p.1 ++ ds) =
      register reviewed.reserve (if p.2 then 12 else 11) held m ds := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    dsimp only
    rw [probe]
    split
    · rfl
    · exact ih

theorem trial_path (buckets : Buckets) (m : Word) (ds : List Nat) :
    let p := trial reviewed.reserve buckets m
    ∀ b t n, register reviewed.reserve b t n [start m] = some (start m,held,m) →
    register reviewed.reserve b t n (p.1 ++ ds) =
      register reviewed.reserve (if p.2 then 12 else retryAt m) held m ds := by
  intro p b t n step
  unfold p trial retryAt
  unfold start at step
  split at step
  · rename_i lt
    rw [ite_eq_left lt, ite_eq_left lt]
    split
    · exact append_path step (12 :: ds)
    · exact append_path step (7 :: ds)
  · rename_i ge
    rw [ite_eq_right ge, ite_eq_right ge]
    exact (append_path step (9 :: (probe reviewed.reserve m (buckets (index m))).1 ++ ds)).trans
      (probe_path m _ ds)

def finish (buckets : Buckets) : Option Word → List Nat
  | none => []
  | some m =>
    let s := locate m (buckets (index m))
    s.steps ++ [if s.skipped.isEmpty then 21 else 22, 23, 25]

theorem slot_path (m : Word) (ns : List Node) (ds : List Nat) :
    ∀ b, b = 14 ∨ b = 19 →
    register reviewed.reserve b held m ((locate m ns).steps ++ ds) =
      register reviewed.reserve 20 held m ds := by
  induction ns with
  | nil => intro b hb; rcases hb with rfl | rfl <;> rfl
  | cons n ns ih =>
    intro b hb
    rw [locate]
    split
    · rcases hb with rfl | rfl <;> exact ih 19 (.inr rfl)
    · rcases hb with rfl | rfl <;> rfl

theorem publish_path (m : Word) (buckets : Buckets) :
    register reviewed.reserve 12 held m (14 :: finish buckets (some m)) =
      some (25,published,m) := by
  change register reviewed.reserve 14 held m (finish buckets (some m)) = _
  unfold finish
  dsimp only
  rw [slot_path _ _ _ 14 (.inl rfl)]
  split <;> rfl

def terminal : Option Word → Nat × Trace × Word
  | none => (25,failed,384)
  | some m => (25,published,m)

/-- All 149 candidates exhausted or the first available major selected.
    In either case the calculated walk must execute in the extracted CFG. -/
theorem choose_path (buckets : Buckets) (ms : List Word) (b : Nat) (n : Word)
    (ok : chain b n ms = true) :
    let p := choose reviewed.reserve buckets ms
    register reviewed.reserve b (if b = 5 then [] else held) n (p.1 ++ finish buckets p.2) =
      some (terminal p.2) := by
  induction ms generalizing b n with
  | nil => exact of_decide_eq_true ok
  | cons m ms ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    dsimp only
    rw [choose]
    by_cases found : (trial reviewed.reserve buckets m).2 = true
    · simp only [found, ↓reduceIte]
      rw [List.append_assoc, trial_path buckets m _ b _ n ok.1, ite_eq_left found]
      exact publish_path m buckets
    · simp only [found, Bool.false_eq_true, ↓reduceIte]
      rw [List.append_assoc, trial_path buckets m _ b _ n ok.1, ite_eq_right found]
      have tail := ih _ _ ok.2
      have ne : retryAt m ≠ 5 := by unfold retryAt; split <;> decide
      rw [ite_eq_right ne] at tail
      exact tail

def successors (r : Route) (buckets : Buckets) :=
  let p := choose r buckets candidates
  [2,4,5] ++ (p.1 ++ finish buckets p.2)

theorem reservation (buckets : Buckets) :
    register reviewed.reserve 0 [] 0 (successors reviewed.reserve buckets) =
      some (terminal (choose reviewed.reserve buckets candidates).2) :=
  choose_path buckets candidates 5 0 countdown

/-- A collision at every low index forces the extended search. Major
    511 occurs behind 256 in bucket 1. Bucket 0 has only major 255. -/
def collisions (i : Nat) : List Node :=
  if i = 1 then [record 256 1, record 511 2]
  else [record (BitVec.ofNat 32 (i+255)) (i+3)]

set_option maxRecDepth 4096 in
theorem collision :
    (choose reviewed.reserve collisions candidates).2 = some 510 ∧
    publish collisions 510 300 0 = [record 255 3, record 510 300] ∧
    release reviewed (number 510) (publish collisions 510 300) =
      some (record 510 300, [record 255 3]) := by decide

/-- Cover both end points of the extended range. Hash collisions with
    extended majors also occupy all 21 direct slots. -/
def full (i : Nat) : List Node :=
  if i < 2 then [record (BitVec.ofNat 32 (i + 510)) (i + 1)]
  else if 129 ≤ i then [record (BitVec.ofNat 32 (i + 255)) (i + 1)]
  else []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem exhausted :
    register reviewed.reserve 0 [] 0 (successors reviewed.reserve full) =
      some (25,failed,384) := by
  rw [reservation]
  have h : (choose reviewed.reserve full candidates).2 = none := by decide
  rw [h]
  rfl

theorem reversed_major :
    let bad := {reviewed.reserve with yes := reviewed.reserve.yes.set 7 (10,9)}
    probe reviewed.reserve 511 [record 511 1] = ([10,11], false) ∧
    probe bad 511 [record 511 1] = ([10,9,12], true) := by decide

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``probed, ``tried, ``first_available, ``candidate_safe, ``fresh_major,
    ``table_fresh, ``located, ``roundtrip,
    ``countdown, ``append_path, ``probe_path, ``trial_path, ``slot_path, ``publish_path,
    ``choose_path, ``reservation, ``collision, ``exhausted, ``reversed_major]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} dynamic major statements)"

end Device
