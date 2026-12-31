import Entry

/-! x86-64 exported IRQ save and restore helpers used by the timer and
    module. The preemption counter's high bit may change under the lock. -/
namespace Spin
open Entry Klean.Flow

structure Protocol where
  save : Route
  restore : Route
  mask : BitVec 64
  deriving DecidableEq

def reviewed : Protocol := {
  save := {
    graph := {
      n := 3, entry := 0, edges := [(0,1),(0,2),(1,2)]
      actions := [(0,"save"),(0,"cli"),(0,"inc"),(0,"cas"),(1,"slow"),(2,"saved")] }
    yes := [(0,2)] }
  restore := {
    graph := {
      n := 5, entry := 0, edges := [(0,1),(0,2),(1,2),(2,3),(2,4),(3,4)]
      actions := [(0,"unlock"),(1,"sti"),(2,"dec"),(3,"preempt"),(4,"ret")] }
    yes := [(0,2),(2,3)] }
  mask := 512 }

def fast (won : Bool) : Guard
  | 0 => some won
  | _ => none

def saving (won : Bool) : Trace :=
  ["save","cli","inc","cas"] ++ if won then [] else ["slow"]

def taking (won : Bool) : Nat → List Trace
  | 0 => [[]]
  | 1 => if won then [] else [saving true]
  | 2 => [saving won]
  | _ => []

theorem saved {won ds t}
    (path : run reviewed.save (fast won) 0 [] ds = some (2,t)) :
    t = saving won ∧ actionsAt reviewed.save.graph 2 = ["saved"] := by
  have closed : Closed reviewed.save (fast won) (taking won) := by
    unfold Closed
    cases won <;> decide
  exact ⟨by simpa [taking] using invariant closed (by simp [taking]) path, by decide⟩

def guards (disabled zero : Bool) : Guard
  | 0 => some disabled
  | 2 => some zero
  | _ => none

def released (disabled : Bool) : Trace := if disabled then ["unlock"] else ["unlock","sti"]
def restored (disabled : Bool) := released disabled ++ ["dec"]
def finish (disabled zero : Bool) := restored disabled ++ if zero then ["preempt"] else []

def restoring (disabled zero : Bool) : Nat → List Trace
  | 0 => [[]]
  | 1 => if disabled then [] else [["unlock"]]
  | 2 => [released disabled]
  | 3 => if zero then [restored disabled] else []
  | 4 => [finish disabled zero]
  | _ => []

theorem restore {disabled zero ds t}
    (path : run reviewed.restore (guards disabled zero) 0 [] ds = some (4,t)) :
    t = finish disabled zero ∧ ("sti" ∈ t ↔ disabled = false) ∧
    ("preempt" ∈ t ↔ zero = true) := by
  have closed : Closed reviewed.restore (guards disabled zero) (restoring disabled zero) := by
    unfold Closed
    cases disabled <;> cases zero <;> decide
  have eq : t = finish disabled zero := by
    simpa [restoring] using invariant closed (by simp [restoring]) path
  subst t
  cases disabled <;> cases zero <;> decide

def word (depth : Nat) (high : Bool) : BitVec 64 :=
  BitVec.ofNat 64 ((if high then 2^63 else 0) + depth)

theorem inc (d h) : word d h + 1 = word (d+1) h := by
  unfold word
  rw [← Nat.add_assoc, BitVec.ofNat_add _ 1]
  rfl

theorem dec (d h) : word (d+1) h - 1 = word d h := by
  rw [← inc, BitVec.add_sub_cancel]

/-- Even if the inverted reschedule flag changes, a live outer
    preemption count prevents the decrement from setting ZF. -/
theorem nested {d : Nat} (live : 0 < d) (room : d + 1 < 2^63)
    {h : Bool} {flags : BitVec 64} {ds t}
    (path : run reviewed.restore
      (guards (flags &&& reviewed.mask == 0) (word (d+1) h - 1 == 0)) 0 [] ds = some (4,t)) :
    t = restored (flags &&& 512 == 0) ∧ ("sti" ∈ t ↔ flags &&& 512 ≠ 0) ∧
    "preempt" ∉ t := by
  have nz : word d h ≠ 0 := by
    intro eq
    have eq' := congrArg BitVec.toNat eq
    cases h <;> simp [word] at eq' <;> omega
  rw [dec, show (word d h == 0) = false from
    Bool.eq_false_iff.mpr (fun eq => nz (eq_of_beq eq))] at path
  obtain ⟨eq, sti, thunk⟩ := restore path
  exact ⟨by simpa [finish, reviewed] using eq, by simpa [reviewed] using sti, by simp [thunk]⟩

theorem examples :
    run reviewed.save (fast false) 0 [] [1,2] = some (2,saving false) ∧
    run reviewed.restore (guards true (word 2 false - 1 == 0)) 0 [] [2,4] =
      some (4,["unlock","dec"]) ∧
    run reviewed.restore (guards false (word 1 false - 1 == 0)) 0 [] [1,2,3,4] =
      some (4,["unlock","sti","dec","preempt"]) ∧
    run {reviewed.restore with yes := [(0,2),(2,4)]}
      (guards true (word 2 false - 1 == 0)) 0 [] [2,3,4] =
      some (4,["unlock","dec","preempt"]) := by decide

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := [``saved, ``restore, ``inc, ``dec, ``nested, ``examples]
  for n in names do
    unless Klean.constantOk env n do throwError "AxiomGate failed for {n}"
  IO.println s!"AxiomGate ok ({names.length} IRQ statements)"

end Spin
