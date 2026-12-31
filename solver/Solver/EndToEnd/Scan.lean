import Solver.EndToEnd.Closure

/-! Sequential replay avoids repeatedly reducing indexed program and selection
arrays in the kernel. The resulting theorem has the original closure statement.
The explicit size is checked once and used directly at each dependency. -/
namespace Solver.EndToEnd

def checkFullDependency (size : Nat) (ledger : TcbLedger) : Dependency → Bool
  | .function i => decide (i < size)
  | .assumption i => (ledger.lookup i).isSome

def checkFullClosure (size : Nat) (nodes : List Node) (ledger : TcbLedger) : Bool :=
  decide (nodes.length = size) && nodes.all fun node =>
    node.localChecked && node.dependencies.toList.all (checkFullDependency size ledger)

/-- Full selection is represented compactly during replay. This theorem
recovers the indexed certificate checked by the general closure checker. -/
theorem checkFullClosure_sound {size : Nat} {nodes : List Node} {ledger : TcbLedger}
    (h : checkFullClosure size nodes ledger = true) :
    checkClosure nodes.toArray ⟨Array.replicate size true, ledger⟩ = true := by
  obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h
  have lengthEq : nodes.length = size := of_decide_eq_true hlen
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp [lengthEq]
  · apply List.all_eq_true.mpr
    intro i hi
    have bound : i < size := by simpa [lengthEq] using List.mem_range.mp hi
    have arrayBound : i < nodes.toArray.size := by simpa [lengthEq] using bound
    have row := List.all_eq_true.mp hall nodes.toArray[i]
      (by simp)
    have selected : (Certificate.mk (Array.replicate size true) ledger).selected i = true := by
      simp [Certificate.selected, bound]
    simp only [checkNode, selected, Bool.not_true, Bool.false_or,
      Array.getElem?_eq_getElem arrayBound]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(Bool.and_eq_true_iff.mp row).1, ?_⟩
    apply Array.all_eq_true.mpr
    intro j hj
    have dep := List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).2
      nodes.toArray[i].dependencies[j] (by simp)
    cases hd : nodes.toArray[i].dependencies[j] with
    | function k =>
        rw [hd] at dep
        have kb : k < size := of_decide_eq_true dep
        simp [checkDependency, Certificate.selected, kb, lengthEq]
    | assumption k =>
        rw [hd] at dep
        exact dep

/-- Sequential comparison preserves stable slots, including holes. -/
def checkLedgerScan : List (Option Leaf) → List (Option Leaf) → Bool
  | _, [] => true
  | [], new :: after => new.isNone && checkLedgerScan [] after
  | old :: before, new :: after =>
      (new.isNone || new == old) && checkLedgerScan before after

private theorem ledgerScan_lookup {before after : List (Option Leaf)}
    (h : checkLedgerScan before after = true) {i : Nat} {leaf : Leaf}
    (present : after[i]?.join = some leaf) : before[i]?.join = some leaf := by
  induction after generalizing before i with
  | nil => simp at present
  | cons new after ih =>
      cases before with
      | nil =>
          obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.join_some] at present
              simp [present] at head
          | succ i =>
              simp only [List.getElem?_cons_succ] at present
              exact ih (i := i) tail present
      | cons old before =>
          obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.join_some] at present ⊢
              rw [present] at head
              have eq : some leaf = old := by simpa using head
              exact eq.symm
          | succ i =>
              simp only [List.getElem?_cons_succ] at present ⊢
              exact ih tail present

theorem checkLedgerScan_sound {before after : List (Option Leaf)}
    (h : checkLedgerScan before after = true) :
    checkMonotonic before.toArray after.toArray = true := by
  apply List.all_eq_true.mpr
  intro i _
  unfold TcbLedger.lookup
  simp only [List.getElem?_toArray]
  split
  · rfl
  · rename_i leaf present
    exact beq_iff_eq.mpr (by
      simpa only [TcbLedger.lookup, List.getElem?_toArray] using ledgerScan_lookup h present)

end Solver.EndToEnd
