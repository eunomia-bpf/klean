import Solver.Core.Contract

/-! Reflective closure of certificates for one machine and initial state.
Slots carry actual propositions. A deletion check establishes inclusion only.
Removing a premise from an existing proof also requires its discharge. -/
namespace Solver.EndToEnd
open Solver.Core

structure TcbLedger where
  slots : Array Assumption
  active : Array Nat

def TcbLedger.lookup (l : TcbLedger) (i : Nat) : Option Assumption :=
  if (l.active[i / 64]?.getD 0).testBit (i % 64) then l.slots[i]? else none

def TcbLedger.residual (l : TcbLedger) : List Assumption :=
  (List.range l.slots.size).filterMap l.lookup

def checkMonotonic (words : List (Nat × Nat)) : Bool :=
  words.all fun (before, after) => before &&& after == after

/-- Every surviving assumption occupies the same slot with the same proposition.
The slots themselves are shared, including each contract and artifact revision. -/
theorem checkMonotonic_sound {words : List (Nat × Nat)}
    (h : checkMonotonic words = true) (slots : Array Assumption)
    {i : Nat} {a : Assumption}
    (present : (TcbLedger.mk slots (words.map Prod.snd).toArray).lookup i = some a) :
    (TcbLedger.mk slots (words.map Prod.fst).toArray).lookup i = some a := by
  simp only [TcbLedger.lookup, List.getElem?_toArray, List.getElem?_map] at present ⊢
  cases hw : words[i / 64]? with
  | none => simp [hw] at present
  | some pair =>
    have mask : pair.1 &&& pair.2 = pair.2 :=
      beq_iff_eq.mp (List.all_eq_true.mp h pair (List.mem_of_getElem? hw))
    have bit := congrArg (fun n : Nat => n.testBit (i % 64)) mask
    simp only [Nat.testBit_and] at bit
    simp only [hw, Option.map_some, Option.getD_some] at present ⊢
    split at present
    · rename_i on
      have both := bit.trans on
      rw [ite_eq_left (Bool.and_eq_true_iff.mp both).1]
      exact present
    · contradiction

private theorem holds_of_mem {a : Assumption} {xs : List Assumption}
    (h : AllAssumptionsHold xs) (mem : a ∈ xs) : a.proposition := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact h.1
    · exact ih h.2 tail

theorem lookup_holds {l : TcbLedger} (h : AllAssumptionsHold l.residual)
    {i : Nat} {a : Assumption} (present : l.lookup i = some a) : a.proposition := by
  apply holds_of_mem h
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr ?_, present⟩
  unfold TcbLedger.lookup at present
  split at present
  · exact (Array.getElem?_eq_some_iff.mp present).choose
  · contradiction

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}

/-- A local checker supplies a sound view and enumerates its premise indices.
Any implementation proof used in place of a premise belongs in `sound`. -/
structure Certificate (M : MachineSemantics P) (init : MachineState P)
    (slots : Array Assumption) where
  view : View M
  start : view.AbsState
  represents : view.represents start init
  safe : MachineState P → Prop
  checked : Bool
  needs : List Nat
  sound : checked = true →
    (∀ i ∈ needs, ∃ a : Assumption, slots[i]? = some a ∧ a.proposition) →
    ∃ inv : view.AbsState → Prop, inv start ∧
      (∀ a l b, inv a → view.transfer a l b → inv b) ∧
      (∀ a s, inv a → view.represents a s → safe s)

/-- One pass over the certificates and their dependency indices. -/
def checkClosure (l : TcbLedger) (cs : List (Certificate M init l.slots)) : Bool :=
  cs.all fun c => c.checked && c.needs.all fun i => (l.lookup i).isSome

theorem checkClosure_sound {l : TcbLedger} {cs : List (Certificate M init l.slots)}
    (h : checkClosure l cs = true) (assumptions : AllAssumptionsHold l.residual) :
    ∀ s, Reachable M init s → ∀ c ∈ cs, c.safe s := by
  intro s reach c mem
  obtain ⟨ok, deps⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c mem)
  have need : ∀ i ∈ c.needs, ∃ a : Assumption, l.slots[i]? = some a ∧ a.proposition := by
    intro i hi
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp deps i hi)
    refine ⟨a, ?_, lookup_holds assumptions ha⟩
    unfold TcbLedger.lookup at ha
    split at ha
    · exact ha
    · contradiction
  obtain ⟨inv, start, step, safe⟩ := c.sound ok need
  exact c.view.sound_reachable c.represents start step safe s reach

end Solver.EndToEnd
