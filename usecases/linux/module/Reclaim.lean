import Entry

/-! The lifetime of the procfs allocation is separate from the ioctl pins.
    The tree owns the initial reference. An inode can retain another one
    beyond removal. The old signed word returned by xadd selects the path. -/
namespace Reclaim
open Entry Rundown Klean.Flow

structure Protocol where
  put : Route
  free : Route
  initialRefs : Int
  delta : Int
  encode : Int
  decode : Int
  inlineLimit : Nat
  inlineOnTrue : Bool
  deriving DecidableEq

def reviewed : Protocol := {
  put := {
    graph := {
      n := 5, entry := 0
      edges := [(0,1),(0,3),(1,2),(1,4),(2,4),(3,4)]
      actions := [(2,"warn"),(3,"freeInum"),(3,"free"),(4,"ret")] }
    yes := [(0,3),(1,2)] }
  free := {
    graph := {
      n := 5, entry := 0
      edges := [(0,1),(0,2),(1,2),(2,3),(2,4),(3,4)]
      actions := [(1,"kfree"),(3,"kfree"),(4,"kfree"),(4,"kfree"),(4,"cache"),(4,"ret")] }
    yes := [(0,1),(2,4)] }
  initialRefs := 1, delta := -1, encode := -268435456, decode := 268435456
  inlineLimit := 33, inlineOnTrue := true }

/-- Registration uses add nsw. Both duplicate cleanup and final put use
    wrapping addition on the stored low_ino. -/
theorem inode {id : Int} (lo : 0 ≤ id) (hi : id ≤ 268435455) :
    let stored := add32 id reviewed.encode
    stored = id - 268435456 ∧
    (BitVec.ofInt 32 stored).toNat = (id + 4026531840).toNat ∧
    add32 stored reviewed.decode = id := by
  dsimp only [reviewed]
  rw [add_exact (by omega) (by omega)]
  have signed := BitVec.toInt_ofInt_eq_self (w := 32) (n := id + -268435456)
    (by decide) (by omega) (by omega)
  rw [BitVec.toInt_eq_toNat_cond] at signed
  refine ⟨by omega, ?_, ?_⟩
  · split at signed <;> omega
  · change add32 _ 268435456 = _
    rw [add_exact] <;> omega

/-- A successful proc_create_reg checked the high mode bits for S_IFREG.
    The translated component is the eight-byte name plus its terminator. -/
def freeing (p : Protocol) : Guard
  | 0 => some ((0x8000 : BitVec 16) == 0xa000)
  | 2 => some (decide (8 + 1 < p.inlineLimit) == p.inlineOnTrue)
  | _ => none

def freeInv : Nat → List Trace
  | 0 | 2 | 4 => [[]]
  | _ => []

def cacheRelease : Trace := ["kfree","kfree","cache","ret"]

/-- The two unconditional kfree operands are open and seq_direct. The
    terminal block also returns the original entry to its slab cache. -/
theorem freed {ds t} (path : run reviewed.free (freeing reviewed) 0 [] ds = some (4,t)) :
    t ++ actionsAt reviewed.free.graph 4 = cacheRelease := by
  have closed : Closed reviewed.free (freeing reviewed) freeInv := by unfold Closed; decide
  have h : t = [] := by simpa [freeInv] using invariant closed (by decide) path
  rw [h]
  decide

def dropping (last bad : Bool) : Guard
  | 0 => some last
  | 1 => some bad
  | _ => none

def outcome (last bad : Bool) : Trace :=
  if last then ["freeInum","free"] else if bad then ["warn"] else []

def putInv (last bad : Bool) : Nat → List Trace
  | 0 => [[]]
  | 1 => if last then [] else [[]]
  | 2 => if !last && bad then [[]] else []
  | 3 => if last then [[]] else []
  | 4 => [outcome last bad]
  | _ => []

theorem put_closed (last bad : Bool) :
    Closed reviewed.put (dropping last bad) (putInv last bad) := by
  unfold Closed
  cases last <;> cases bad <;> decide

/-- Expand pde_free only on walks that called it. -/
def Release (p : Protocol) (old : Int) (events : Trace) : Prop :=
  ∃ ds t, run p.put (dropping (old == 1) (decide (old < 1))) 0 [] ds = some (4,t) ∧
    if "free" ∈ t then
      ∃ fs u, run p.free (freeing p) 0 [] fs = some (4,u) ∧
        events = t ++ u ++ actionsAt p.free.graph 4
    else events = t

def reclaimed : Trace := ["freeInum","free"] ++ cacheRelease

theorem release {old events} (walk : Release reviewed old events) :
    events = if old = 1 then reclaimed else if old < 1 then ["warn"] else [] := by
  obtain ⟨ds,t,path,expand⟩ := walk
  have eq : t = outcome (old == 1) (decide (old < 1)) := by
    simpa [putInv] using invariant (put_closed _ _) (by simp [putInv]) path
  subst t
  by_cases last : old = 1
  · simp [last, outcome] at expand ⊢
    obtain ⟨fs,u,runFree,rfl⟩ := expand
    rw [freed runFree]
    rfl
  · by_cases bad : old < 1 <;> simp_all [outcome]

/-- Linearized operations on one allocation, with a non-saturating get
    on a live reference and one put per owned reference. The event trace
    includes the physical releases, even when the last put is delayed. -/
inductive History (p : Protocol) : Int → Nat → Trace → Prop where
  | start : History p p.initialRefs 1 []
  | get {w n t} : History p w (n + 1) t → n + 2 < 2147483648 →
      History p (add32 w 1) (n + 2) t
  | put {w n t events} : History p w (n + 1) t → Release p w events →
      History p (add32 w p.delta) n (t ++ events)

theorem lifetime {w n t} (h : History reviewed w n t) :
    n < 2147483648 ∧ w = n ∧ t = if n = 0 then reclaimed else [] := by
  induction h with
  | start => decide
  | get _ bound ih =>
    refine ⟨bound, ?_, ?_⟩
    · rw [add_exact] <;> omega
    · simpa using ih.2.2
  | @put w n t events _ walk ih =>
    refine ⟨by omega, ?_, ?_⟩
    · change add32 w (-1) = _
      rw [add_exact] <;> omega
    · have before : t = [] := by simpa using ih.2.2
      rw [before, List.nil_append, release walk]
      have pos : ¬ w < 1 := by omega
      simp only [ite_eq_right pos, show w = 1 ↔ n = 0 by omega]

theorem delayed :
    Release reviewed 2 [] ∧ Release reviewed 1 reclaimed ∧ History reviewed 0 0 reclaimed := by
  have keep : Release reviewed 2 [] := ⟨[1,4], [], by decide, by simp⟩
  have final : Release reviewed 1 reclaimed := by
    refine ⟨[3,4], ["freeInum","free"], by decide, ?_⟩
    rw [ite_eq_left (by decide)]
    exact ⟨[2,4], [], by decide, by decide⟩
  have got : History reviewed 2 2 [] := History.get (n := 0) .start (by decide)
  have h := History.put got keep
  rw [show add32 2 reviewed.delta = 1 by decide] at h
  have done := History.put h final
  rw [show add32 1 reviewed.delta = 0 by decide] at done
  exact ⟨keep, final, done⟩

theorem reversed_last :
    Release {reviewed with put.yes := [(0,1),(1,2)]} 2 reclaimed := by
  refine ⟨[3,4], ["freeInum","free"], by decide, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨[2,4], [], by decide, by decide⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``inode, ``freed, ``put_closed, ``release, ``lifetime, ``delayed, ``reversed_last]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} reclamation statements)"

end Reclaim
