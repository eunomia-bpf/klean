import Solver.EndToEnd.Semantic

/-! Remove software contracts from the premises of a set of certificates.

A `Discharge` proves one ledger slot from the slots it names. The checker
accepts discharges only in dependency order, starting from the active slots
that are not software contracts, so a circular argument proves nothing. The
resulting theorem has only those boundary slots as premises. It says nothing
about whether the boundary propositions are consistent or true of hardware. -/
namespace Solver.EndToEnd
open Solver.Core

def Holds (slots : Array Assumption) (i : Nat) : Prop :=
  ∃ a : Assumption, slots[i]? = some a ∧ a.proposition

structure Discharge (slots : Array Assumption) where
  index : Nat
  needs : List Nat
  proof : (∀ i ∈ needs, Holds slots i) → Holds slots index

/-- The usual case: the proposition of one slot is proved from other slots. -/
def Discharge.ofProof {slots : Array Assumption} (index : Nat) (needs : List Nat)
    (a : Assumption) (present : slots[index]? = some a)
    (proof : (∀ i ∈ needs, Holds slots i) → a.proposition) : Discharge slots :=
  ⟨index, needs, fun h => ⟨a, present, proof h⟩⟩

def TcbLedger.isBoundary (l : TcbLedger) (i : Nat) : Bool :=
  match l.lookup i with
  | some a => decide (a.kind ≠ .softwareContract)
  | none => false

/-- The premises that remain after every software contract is proved. -/
def TcbLedger.boundary (l : TcbLedger) : List Assumption :=
  l.residual.filter fun a => decide (a.kind ≠ .softwareContract)

def TcbLedger.boundaryMask (l : TcbLedger) : Nat :=
  (List.range l.slots.size).foldr
    (fun i mask => if l.isBoundary i then mask ||| (1 <<< i) else mask) 0

def Known (slots : Array Assumption) (mask : Nat) : Prop :=
  ∀ i, mask.testBit i = true → Holds slots i

private theorem known_insert {slots : Array Assumption} {mask j : Nat}
    (known : Known slots mask) (holds : Holds slots j) :
    Known slots (mask ||| (1 <<< j)) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with old | new
  · exact known i old
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at new
    exact new ▸ holds

private theorem boundary_holds {xs : List Assumption} {p : Assumption → Bool}
    (h : AllAssumptionsHold (xs.filter p)) {a : Assumption}
    (mem : a ∈ xs) (keep : p a = true) : a.proposition := by
  have filtered : a ∈ xs.filter p := List.mem_filter.mpr ⟨mem, keep⟩
  revert h filtered
  generalize xs.filter p = ys
  intro h filtered
  induction ys with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp filtered with rfl | tail
    · exact h.1
    · exact ih h.2 tail

theorem boundaryMask_known (l : TcbLedger) (h : AllAssumptionsHold l.boundary) :
    Known l.slots l.boundaryMask := by
  unfold TcbLedger.boundaryMask
  have bounded : ∀ i ∈ List.range l.slots.size, i < l.slots.size :=
    fun _ => List.mem_range.mp
  suffices ∀ xs : List Nat, (∀ i ∈ xs, i < l.slots.size) →
      Known l.slots (xs.foldr
        (fun i mask => if l.isBoundary i then mask ||| (1 <<< i) else mask) 0) from
    this _ bounded
  intro xs inside
  induction xs with
  | nil =>
    intro i hi
    rw [List.foldr_nil, Nat.zero_testBit] at hi
    contradiction
  | cons j js ih =>
    have rest := ih fun i mem => inside i (List.mem_cons_of_mem _ mem)
    rw [List.foldr_cons]
    split
    · rename_i keep
      refine known_insert rest ?_
      unfold TcbLedger.isBoundary at keep
      split at keep
      · rename_i a found
        have raw : l.slots[j]? = some a := by
          unfold TcbLedger.lookup at found
          split at found
          · exact found
          · contradiction
        have mem : a ∈ l.residual :=
          List.mem_filterMap.mpr
            ⟨j, List.mem_range.mpr (inside j List.mem_cons_self), found⟩
        exact ⟨a, raw, boundary_holds h mem keep⟩
      · contradiction
    · exact rest

/-- Process discharges in order. Fails on the first one whose needs are not
yet established. Slot sets are `Nat` bit masks. -/
def establish {slots : Array Assumption} :
    Nat → List (Discharge slots) → Option Nat
  | mask, [] => some mask
  | mask, d :: ds =>
    if d.needs.all mask.testBit then establish (mask ||| (1 <<< d.index)) ds
    else none

theorem establish_known {slots : Array Assumption} {ds : List (Discharge slots)}
    {mask out : Nat} (ok : establish mask ds = some out)
    (known : Known slots mask) : Known slots out := by
  induction ds generalizing mask with
  | nil => exact Option.some.inj ok ▸ known
  | cons d ds ih =>
    unfold establish at ok
    split at ok
    · rename_i ready
      exact ih ok (known_insert known (d.proof fun i mem =>
        known i (List.all_eq_true.mp ready i mem)))
    · contradiction

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}

def checkClosed (l : TcbLedger) (ds : List (Discharge l.slots))
    (cs : List (Certificate M init l.slots)) : Bool :=
  match establish l.boundaryMask ds with
  | some known => cs.all fun c => c.checked && c.needs.all known.testBit
  | none => false

theorem checkClosed_sound {l : TcbLedger} {ds : List (Discharge l.slots)}
    {cs : List (Certificate M init l.slots)}
    (ok : checkClosed l ds cs = true) (boundary : AllAssumptionsHold l.boundary) :
    ∀ s, Reachable M init s → ∀ c ∈ cs, c.safe s := by
  intro s reach c mem
  unfold checkClosed at ok
  split at ok
  · rename_i out done
    have known := establish_known done (boundaryMask_known l boundary)
    obtain ⟨checked, deps⟩ :=
      Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok c mem)
    obtain ⟨inv, start, step, safe⟩ := c.sound checked fun i need =>
      known i (List.all_eq_true.mp deps i need)
    exact c.view.sound_reachable c.represents start step safe s reach
  · contradiction

/-- Needs of the certificates that the accepted discharges do not establish.
`none` means the discharge list itself is out of order or circular. -/
def openNeeds (l : TcbLedger) (ds : List (Discharge l.slots))
    (cs : List (Certificate M init l.slots)) : Option (List Nat) :=
  (establish l.boundaryMask ds).map fun known =>
    (cs.flatMap fun c => c.needs.filter fun i => !known.testBit i).eraseDups

end Solver.EndToEnd
