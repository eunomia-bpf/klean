import Snapshot

/-! The singleton proc_ioctl_arg case of proc_reg_unlocked_ioctl.
    replay.py checks the SSA operands and phi inputs. The graph alone
    cannot distinguish the two successors of a conditional branch. -/
namespace Buffer
open Snapshot Klean.Flow

structure Routing where
  graph : Cfg
  trueEdges : List (Nat × Nat)
  deriving DecidableEq

def reviewed : Routing :=
  ⟨dispatch, [(5,6), (7,8), (9,12), (13,18), (14,28), (15,18),
              (22,23), (23,26), (24,25), (26,28)]⟩

structure Tests where
  found : Bool
  allocated : Bool
  nonnegative : Bool
  complete : Bool

def observe (e : Evidence) (cmd : BitVec 32) (allocated : Bool)
    (rv left : BitVec 64) : Tests :=
  ⟨cmd.toNat == e.cmd, allocated, decide (0 ≤ rv.toInt), left.toNat == 0⟩

/-- Keep both outcomes of either pin attempt, including all retry edges.
    The first scan increment reaches the end of a one-element table.
    A successful allocation returns a non-null, non-error pointer. -/
def enabled (r : Routing) (input output : Nat) (q : Tests) (b d : Nat) : Bool :=
  let yes := r.trueEdges.contains (b,d)
  match b with
  | 5 => !yes
  | 7 => yes == q.found
  | 9 => yes
  | 13 => yes == decide (max input output = 0)
  | 14 => yes == !q.allocated
  | 15 => yes == (input == 0)
  | 22 => yes == (q.nonnegative && decide (output ≠ 0))
  | 23 => yes == decide (2^31 ≤ output)
  | 24 => yes == q.complete
  | 26 => !yes
  | _ => true

inductive Result where
  | pending | enotty | enomem | efault | callback
  deriving DecidableEq

/-- Record the successful allocation, invocation, outbound copy and free
    in execution order. The second component follows the two return phis. -/
abbrev State := List Nat × Result

def advance (b d : Nat) (s : State) : State :=
  let events := if [15,22,24,27].contains b then s.1 ++ [b] else s.1
  let ret := match d with
    | 26 => match b with
      | 25 => Result.callback
      | 19 | 21 => .enotty
      | _ => .efault
    | 28 => match b with
      | 26 | 27 => s.2
      | 14 => .enomem
      | _ => .enotty
    | _ => s.2
  (events, ret)

inductive Reach (r : Routing) (e : Evidence) (q : Tests) : Nat → State → Prop where
  | start : Reach r e q r.graph.entry ([], .pending)
  | step {b d s} : Reach r e q b s → (b,d) ∈ r.graph.edges →
      enabled r e.input e.output q b d = true → Reach r e q d (advance b d s)

/-- After a successful allocation the second pin can fail. A negative
    callback result skips the copy. A short copy overrides the result. -/
def cleanup (q : Tests) : List State :=
  if q.found && q.allocated then
    [([15], .enotty),
     if q.nonnegative then ([15,22,24], if q.complete then .callback else .efault)
     else ([15,22], .callback)]
  else []

def returns (q : Tests) : List State :=
  [([], .enotty)] ++ (if q.found && !q.allocated then [([], .enomem)] else []) ++
  (cleanup q).map (fun s => (s.1 ++ [27], s.2))

def states (q : Tests) (b : Nat) : List State :=
  let live := q.found && q.allocated
  let here := fun (ok : Bool) (events : List Nat) =>
    if ok then [(events, Result.pending)] else []
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 => here true []
  | 8 | 13 | 14 => here q.found []
  | 9 | 12 => here (!q.found) []
  | 15 => here live []
  | 18 | 19 | 20 | 21 | 22 => here live [15]
  | 23 | 24 => here (live && q.nonnegative) [15,22]
  | 25 => here (live && (!q.nonnegative || q.complete))
                (if q.nonnegative then [15,22,24] else [15,22])
  | 26 | 27 => cleanup q
  | 28 => returns q
  | _ => []

set_option maxHeartbeats 5000000 in
theorem closed (q : Tests) :
    ∀ edge ∈ dispatch.edges, ∀ s ∈ states q edge.1,
      enabled reviewed 0 8 q edge.1 edge.2 = true →
      advance edge.1 edge.2 s ∈ states q edge.2 := by
  rcases q with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The command's 14-bit length bounds both the allocation and the signed
    copy guard. Thus all accepted output-only descriptors use the same edges. -/
theorem sizes {e : Evidence} (ok : accept e = true) :
    e.input = 0 ∧ e.output ≠ 0 ∧ e.output < 2^31 := by
  simp only [accept, copyOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨_, ⟨⟨⟨⟨hin, hout⟩, _⟩, hsize⟩, _⟩, _⟩ := ok
  have := Nat.mod_lt (e.cmd / 2^16) (by decide : 0 < 2^14)
  exact ⟨hin, hout, by omega⟩

theorem same_edges {e : Evidence} (ok : accept e = true) (q b d) :
    enabled reviewed e.input e.output q b d = enabled reviewed 0 8 q b d := by
  obtain ⟨hin, hout, small⟩ := sizes ok
  simp [enabled, hin, hout, Nat.not_le.mpr small]

theorem invariant {e : Evidence} (ok : accept e = true)
    {q b s} (path : Reach reviewed e q b s) : s ∈ states q b := by
  induction path with
  | start => exact List.mem_cons_self
  | @step b d s _ edge guard ih =>
    rw [same_edges ok] at guard
    exact closed q (b,d) edge s ih guard

theorem returned {e : Evidence} (ok : accept e = true)
    {q s} (path : Reach reviewed e q 28 s) : s ∈ returns q :=
  invariant ok path

/-- Count the matching free, including when pinning fails after allocation.
    The return value for a partial copy must override the callback result. -/
theorem cleanup_safe {e : Evidence} (ok : accept e = true)
    {q s} (path : Reach reviewed e q 28 s) :
    s.1.count 15 = s.1.count 27 ∧ s.1.count 27 ≤ 1 ∧
    (15 ∈ s.1 → s.1.getLast? = some 27) ∧
    (24 ∈ s.1 → s.2 = if q.complete then .callback else .efault) := by
  have checked : ∀ t ∈ returns q,
      t.1.count 15 = t.1.count 27 ∧ t.1.count 27 ≤ 1 ∧
      (15 ∈ t.1 → t.1.getLast? = some 27) ∧
      (24 ∈ t.1 → t.2 = if q.complete then .callback else .efault) := by
    clear path
    rcases q with ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact checked s (returned ok path)

theorem no_input {e : Evidence} (ok : accept e = true) (q s) :
    ¬Reach reviewed e q 17 s := by
  intro path
  exact List.not_mem_nil (invariant ok path)

theorem copy_safe {e : Evidence} (ok : accept e = true)
    {q s} (path : Reach reviewed e q 24 s) :
    q.found = true ∧ q.allocated = true ∧ q.nonnegative = true ∧
    s = ([15,22], .pending) ∧ e.output < 2^31 ∧
    (∀ w ∈ e.writes, w.1 + w.2 ≤ max e.input e.output) ∧
    ∀ i < e.output, ∃ w ∈ e.writes, w.1 ≤ i ∧ i < w.1 + w.2 := by
  have h := invariant ok path
  simp [states, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2, (sizes ok).2.2,
    all_bytes (Bool.and_eq_true_iff.mp ok).2⟩

/-- Finite witnesses for both copy outcomes, with successful removable-entry
    pin attempts. Reversing just the residue branch hides a short copy. -/
def follow (r : Routing) (e : Evidence) (q : Tests) (b : Nat) (s : State) :
    List Nat → Option (Nat × State)
  | [] => some (b,s)
  | d :: ds =>
    if (b,d) ∈ r.graph.edges ∧ enabled r e.input e.output q b d = true then
      follow r e q d (advance b d s) ds
    else none

theorem follow_sound {r e q b s d t ds} (path : Reach r e q b s)
    (run : follow r e q b s ds = some (d,t)) : Reach r e q d t := by
  induction ds generalizing b s with
  | nil =>
    simp [follow] at run
    obtain ⟨rfl,rfl⟩ := run
    exact path
  | cons _ _ ih =>
    rw [follow] at run
    split at run
    · rename_i h
      exact ih (path.step h.1 h.2) run
    · contradiction

def exampleData : Evidence :=
  ⟨failed, initOK, unload, reset, reset, ioctl, 0x80087301, 0, 8, fields⟩

def toCopy := [1,2,3,5,7,8,13,14,15,18,19,20,22,23,24]

def swapped := { reviewed with trueEdges := reviewed.trueEdges.set 8 (24,26) }

theorem copy_outcomes :
    Reach reviewed exampleData ⟨true,true,true,true⟩ 28 ([15,22,24,27], .callback) ∧
    Reach reviewed exampleData ⟨true,true,true,false⟩ 28 ([15,22,24,27], .efault) ∧
    Reach swapped exampleData ⟨true,true,true,false⟩ 28 ([15,22,24,27], .callback) := by
  exact ⟨follow_sound (ds := toCopy ++ [25,26,27,28]) .start (by decide),
    follow_sound (ds := toCopy ++ [26,27,28]) .start (by decide),
    follow_sound (ds := toCopy ++ [25,26,27,28]) .start (by decide)⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``closed, ``sizes, ``same_edges, ``invariant, ``returned, ``cleanup_safe, ``no_input,
                ``copy_safe, ``follow_sound, ``copy_outcomes]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} buffer statements)"

end Buffer
