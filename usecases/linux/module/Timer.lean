import Entry

/-! One-shot timer shutdown in kernel/time/timer.c. Each deletion attempt
    owns the base lock. Expiry releases it around the indirect call, with
    running_timer set until the base lock has been taken again. -/
namespace Timer
open Entry Klean.Flow

structure Protocol where
  base : Cfg
  attempt : Route
  detach : Route
  expiry : Route
  first : Nat × Nat
  retry : Nat × Nat
  deriving DecidableEq

def reviewed : Protocol := {
  base := {
    n := 6, entry := 0
    edges := [(0,1),(1,2),(1,4),(2,3),(2,5),(3,4),(4,1)]
    actions := [(2,"acq:spinlock"),(3,"rel:spinlock"),(5,"ret")] }
  attempt := {
    graph := {
      n := 4, entry := 0
      edges := [(0,1),(0,3),(1,2),(1,3),(2,3)]
      actions := [(0,"lock"),(1,"detach"),(2,"disable"),(3,"unlock")] }
    yes := [(0,3),(1,2)] }
  detach := {
    graph := {
      n := 11, entry := 0
      edges := [(0,1),(0,10),(1,2),(1,3),(2,6),(3,4),(3,5),(4,7),(5,6),(5,7),
                (6,7),(7,8),(7,9),(8,9),(9,10)]
      actions := [(2,"unlink"),(4,"unlink"),(5,"unlink"),(8,"clear"),(9,"one")] }
    yes := [(0,10),(7,8)] }
  expiry := {
    graph := {
      n := 33, entry := 0
      edges := [(0,1),(0,32),(1,2),(1,31),(2,3),(2,31),(3,6),(4,5),(5,6),(5,31),
                (6,7),(6,31),(7,8),(8,9),(8,12),(9,10),(9,11),(10,11),(11,12),
                (12,13),(12,14),(13,8),(13,14),(14,15),(15,16),(15,17),(16,18),
                (17,18),(17,20),(18,19),(18,20),(19,20),(19,21),(20,15),(20,21),
                (21,5),(21,22),(22,23),(22,30),(23,24),(23,25),(24,25),(25,26),
                (25,29),(26,27),(26,28),(27,29),(28,29),(29,23),(29,30),(30,4),
                (30,22),(31,32)]
      actions := [(1,"acq:spinlock"),(23,"mark"),(23,"unlink"),(25,"clear"),
                  (27,"rel:spinlock"),(27,"invoke"),(27,"acq:spinlock"),
                  (28,"rel:spinlock"),(28,"invoke"),(28,"acq:spinlock"),
                  (29,"forget"),(31,"rel:spinlock"),(32,"ret")] }
    yes := [(25,29)] }
  first := (1,2), retry := (1,2) }

def held := ["spinlock"]
def baseInv : Inv := #[some [], some [], some [], some held, some [], some held]
def expiryInv : Inv := ((List.range 33).map fun b =>
  some (if 2 ≤ b ∧ b ≤ 31 then held else [])).toArray

set_option maxHeartbeats 4000000 in
theorem locks : checkInvE reviewed.base baseInv [] held = true ∧
    checkInv reviewed.expiry.graph expiryInv = true := by decide

theorem handoff {bs} (walk : WalkFrom reviewed.base 0 bs)
    (exit : isExit reviewed.base bs.getLast! = true) :
    foldEffects reviewed.base bs [] = some held := by
  obtain ⟨_, _, h⟩ := checkInvE_sound _ _ _ _ locks.1 0 bs [] walk (by decide) (by decide)
  obtain ⟨_, eq, rfl⟩ := h exit
  exact eq

/-- Keep a single head iteration, through the join just before clearing
    running_timer. The full graph above includes the next iteration. -/
def iteration (p : Protocol) : Route :=
  let g := p.expiry.graph
  let edges := g.edges.filter (fun e => 23 ≤ e.1 && e.1 < 29)
  { p.expiry with graph := { g with entry := 23, edges := edges } }

def marked : Trace := ["mark","unlink","clear"]
def dispatched := marked ++ ["rel:spinlock","invoke","acq:spinlock"]

def expiring (installed : Bool) : Nat → List Trace
  | 23 => [[]]
  | 24 | 25 => [["mark","unlink"]]
  | 26 | 27 | 28 => if installed then [marked] else []
  | 29 => [if installed then dispatched else marked]
  | _ => []

def missing (installed : Bool) : Guard
  | 25 => some (!installed)
  | _ => none

theorem callback {installed ds t}
    (path : run (iteration reviewed) (missing installed) 23 [] ds = some (29,t)) :
    t = (if installed then dispatched else marked) ∧
    actionsAt reviewed.expiry.graph 29 = ["forget"] := by
  have closed : Closed (iteration reviewed) (missing installed) (expiring installed) := by
    unfold Closed
    cases installed <;> decide
  exact ⟨by simpa [expiring] using invariant closed (by simp [expiring]) path, by decide⟩

def pendingTest (pending : Bool) : Guard
  | 0 => some (!pending)
  | 7 => some true
  | _ => none

def unlinked : Trace := ["unlink","clear","one"]

def detaching (pending : Bool) : Nat → List Trace
  | 0 => [[]]
  | 1 | 2 | 3 | 4 | 5 => if pending then [[]] else []
  | 6 | 7 | 8 => if pending then [["unlink"]] else []
  | 9 => if pending then [["unlink","clear"]] else []
  | 10 => [if pending then unlinked else []]
  | _ => []

theorem detached {pending ds t}
    (path : run reviewed.detach (pendingTest pending) 0 [] ds = some (10,t)) :
    t = if pending then unlinked else [] := by
  have closed : Closed reviewed.detach (pendingTest pending) (detaching pending) := by
    unfold Closed
    cases pending <;> decide
  simpa [detaching] using invariant closed (by simp [detaching]) path

def busyTest (running : Bool) : Guard
  | 0 => some running
  | 1 => some true
  | _ => none

def stopping (running : Bool) : Nat → List Trace
  | 0 => [[]]
  | 1 => if running then [] else [["lock"]]
  | 2 => if running then [] else [["lock","detach"]]
  | 3 => [if running then ["lock"] else ["lock","detach","disable"]]
  | _ => []

theorem attempted {running ds t}
    (path : run reviewed.attempt (busyTest running) 0 [] ds = some (3,t)) :
    t = (if running then ["lock"] else ["lock","detach","disable"]) ∧
    actionsAt reviewed.attempt.graph 3 = ["unlock"] := by
  have closed : Closed reviewed.attempt (busyTest running) (stopping running) := by
    unfold Closed
    cases running <;> decide
  exact ⟨by simpa [stopping] using invariant closed (by simp [stopping]) path, by decide⟩

structure State where
  pending : Bool
  running : Bool
  installed : Bool
  deriving DecidableEq

def drained : State := ⟨false,false,false⟩

/-- The return phis select -1 on the running edge, and the result of
    detach_if_pending (one from block 9, zero from entry) otherwise. -/
def result (t u : Trace) : Int :=
  if "detach" ∈ t then (if "one" ∈ u then 1 else 0) else -1

def after (s : State) (t u : Trace) : State :=
  { s with pending := s.pending && !u.contains "clear",
           installed := s.installed && !t.contains "disable" }

def next (p : Protocol) (pc : Nat) (rc : Int) :=
  let edges := if pc = 0 then p.first else p.retry
  if rc < 0 then edges.1 else edges.2

def Detach (p : Protocol) (s : State) (t u : Trace) : Prop :=
  if "detach" ∈ t then ∃ ds, run p.detach (pendingTest s.pending) 0 [] ds = some (10,u)
  else u = []

theorem step {s : State} {ds t u pc}
    (path : run reviewed.attempt (busyTest s.running) 0 [] ds = some (3,t))
    (sub : Detach reviewed s t u) :
    if s.running then
      result t u = -1 ∧ next reviewed pc (result t u) = 1 ∧ after s t u = s
    else
      result t u = (if s.pending then 1 else 0) ∧
      next reviewed pc (result t u) = 2 ∧ after s t u = drained := by
  obtain ⟨rfl,_⟩ := attempted path
  rcases s with ⟨pending,running,installed⟩
  simp only [next, show reviewed.first = reviewed.retry by decide, ite_self]
  cases running
  · rw [Detach, ite_eq_left (by simp)] at sub
    obtain ⟨_, walk⟩ := sub
    rw [detached walk]
    cases pending <;> cases installed <;> decide
  · rw [Detach, ite_eq_right (by simp)] at sub
    subst u
    cases pending <;> cases installed <;> decide

/-- pc 0 and 1 are the initial and repeated attempts. pc 2 is the return.
    A one-shot timer can expire before either attempt. While the base lock
    is dropped, the callback may stay active across any number of retries.
    No other operation rearms this timer or changes its function. -/
inductive Reach (p : Protocol) : Nat → State → Prop where
  | start (pending : Bool) : Reach p 0 ⟨pending,false,true⟩
  | fire {pc ds t} : Reach p pc ⟨true,false,true⟩ →
      run (iteration p) (missing true) 23 [] ds = some (29,t) →
      Reach p pc ⟨!t.contains "clear", t.contains "mark" && t.contains "invoke", true⟩
  | finish {pc} : Reach p pc ⟨false,true,true⟩ →
      Reach p pc ⟨false, !(actionsAt p.expiry.graph 29).contains "forget", true⟩
  | poll {pc s ds t u} : Reach p pc s → pc < 2 →
      run p.attempt (busyTest s.running) 0 [] ds = some (3,t) →
      Detach p s t u → Reach p (next p pc (result t u)) (after s t u)

theorem returned {pc s} (r : Reach reviewed pc s) : pc = 2 → s = drained := by
  induction r with
  | start => simp
  | fire _ path ih =>
    intro h
    have := ih h
    contradiction
  | finish _ ih =>
    intro h
    have := ih h
    contradiction
  | @poll pc _ _ _ _ _ _ path sub _ =>
    have h := step (pc := pc) path sub
    split at h
    · rw [h.2.1]
      simp
    · exact fun _ => h.2.2

def active : State := ⟨false,true,true⟩

theorem firing : Reach reviewed 0 active :=
  .fire (ds := [25,26,28,29]) (t := dispatched) (.start true) (by decide)

theorem contended : Reach reviewed 2 drained := by
  have busy : Reach reviewed 1 active :=
    .poll (ds := [3]) (t := ["lock"]) (u := []) firing (by decide) (by decide)
      (by rw [Detach, ite_eq_right (by decide)])
  have again : Reach reviewed 1 active :=
    .poll (ds := [3]) (t := ["lock"]) (u := []) busy (by decide) (by decide)
      (by rw [Detach, ite_eq_right (by decide)])
  exact .poll (ds := [1,2,3]) (t := ["lock","detach","disable"]) (u := [])
    (.finish again) (by decide) (by decide) (by
      rw [Detach, ite_eq_left (by decide)]
      exact ⟨[10], by decide⟩)

theorem cancelled : Reach reviewed 2 drained :=
  .poll (ds := [1,2,3]) (t := ["lock","detach","disable"]) (u := unlinked)
    (.start true) (by decide) (by decide) (by
      rw [Detach, ite_eq_left (by decide)]
      exact ⟨[1,2,6,7,8,9,10], by decide⟩)

/-- Reversing just the second sign test can return during the callback. -/
theorem reversed_retry :
    Reach {reviewed with retry := (2,1)} 2 active ∧ active ≠ drained := by
  let bad := {reviewed with retry := (2,1)}
  have started : Reach bad 0 active :=
    .fire (ds := [25,26,27,29]) (t := dispatched) (.start true) (by decide)
  have busy : Reach bad 1 active :=
    .poll (ds := [3]) (t := ["lock"]) (u := []) started (by decide) (by decide)
      (by rw [Detach, ite_eq_right (by decide)])
  exact ⟨.poll (ds := [3]) (t := ["lock"]) (u := []) busy (by decide) (by decide)
    (by rw [Detach, ite_eq_right (by decide)]), by decide⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``locks, ``handoff, ``callback, ``detached, ``attempted, ``step, ``returned,
                ``firing, ``contended, ``cancelled, ``reversed_retry]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} timer statements)"

end Timer
