import Lean

/-! Linear certificate checking for finite call walks. Local facts and hardware
contracts are supplied by their respective sound checkers. This module proves
composition and records every remaining assumption; it does not infer local
semantic facts from names, hashes, or successful build-cache receipts. -/
namespace Solver.EndToEnd

inductive LeafKind where
  | external | hardware | localGap | unresolvedCall
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- Identity includes the contract revision, so changing an assumption is an
addition rather than a silent replacement. -/
structure Leaf where
  kind : LeafKind
  key : String
  revision : String
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- Stable slots permit removal without renumbering surviving assumptions. -/
abbrev TcbLedger := Array (Option Leaf)

def TcbLedger.lookup (ledger : TcbLedger) (i : Nat) : Option Leaf :=
  ledger[i]?.join

inductive Dependency where
  | function (index : Nat)
  | assumption (slot : Nat)
  deriving Repr, Inhabited

structure Node where
  localChecked : Bool
  dependencies : Array Dependency
  deriving Repr, Inhabited

structure Certificate where
  included : Array Bool
  ledger : TcbLedger
  deriving Repr, Inhabited

def Certificate.selected (cert : Certificate) (i : Nat) : Bool :=
  cert.included[i]?.getD false

/-- Each index is visited once; all indexed accesses below are array accesses. -/
def checkAll (n : Nat) (p : Nat → Bool) : Bool :=
  (List.range n).all p

theorem checkAll_sound {n : Nat} {p : Nat → Bool} (h : checkAll n p = true)
    {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private theorem all_mem {α : Type} {xs : Array α} {p : α → Bool}
    (h : xs.all p = true) {x : α} (hx : x ∈ xs) : p x = true := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  exact Array.all_eq_true.mp h i hi

def checkDependency (program : Array Node) (cert : Certificate) : Dependency → Bool
  | .function i => decide (i < program.size) && cert.selected i
  | .assumption i => (cert.ledger.lookup i).isSome

def checkNode (program : Array Node) (cert : Certificate) (i : Nat) : Bool :=
  !cert.selected i || match program[i]? with
    | none => false
    | some node => node.localChecked && node.dependencies.all (checkDependency program cert)

/-- O(functions + dependencies), with no fixed-point search. Cycles are
permitted: the claim concerns all finite call walks, not termination of
recursion. Every selected node must pass its local checks. -/
def checkClosure (program : Array Node) (cert : Certificate) : Bool :=
  cert.included.size == program.size && checkAll program.size (checkNode program cert)

def DependencyCovered (program : Array Node) (cert : Certificate) : Dependency → Prop
  | .function i => i < program.size ∧ cert.selected i = true
  | .assumption i => ∃ leaf, cert.ledger.lookup i = some leaf

private theorem dependency_sound {program : Array Node} {cert : Certificate}
    {dep : Dependency} (h : checkDependency program cert dep = true) :
    DependencyCovered program cert dep := by
  cases dep with
  | function i => simpa [checkDependency, DependencyCovered] using h
  | assumption i =>
      simpa [checkDependency, DependencyCovered, Option.isSome_iff_exists] using h

/-- Local closure is the reusable interface to independently proved local
Flow, abstract interpretation, termination, stack and ISA checkers. -/
theorem checkClosure_sound {program : Array Node} {cert : Certificate}
    (h : checkClosure program cert = true) {i : Nat} {node : Node}
    (hi : program[i]? = some node) (selected : cert.selected i = true) :
    node.localChecked = true ∧
      ∀ dep ∈ node.dependencies, DependencyCovered program cert dep := by
  have bound : i < program.size := (Array.getElem?_eq_some_iff.mp hi).choose
  have row := checkAll_sound (Bool.and_eq_true_iff.mp h).2 bound
  simp only [checkNode, selected, Bool.not_true, Bool.false_or, hi] at row
  obtain ⟨localOk, deps⟩ := Bool.and_eq_true_iff.mp row
  exact ⟨localOk, fun _ hd => dependency_sound (all_mem deps hd)⟩

/-- A finite call walk follows the original indexed graph, including cycles. -/
inductive Reach (program : Array Node) (root : Nat) : Nat → Prop where
  | root : Reach program root root
  | call {i j : Nat} {node : Node} : Reach program root i →
      program[i]? = some node → .function j ∈ node.dependencies → Reach program root j

theorem reachable_selected {program : Array Node} {cert : Certificate}
    (h : checkClosure program cert = true) {root i : Nat}
    (hr : cert.selected root = true) (walk : Reach program root i) :
    cert.selected i = true := by
  induction walk with
  | root => exact hr
  | call _ hn edge ih => exact ((checkClosure_sound h hn ih).2 _ edge).2

/-- Bind local checker results to arbitrary semantic facts. No Boolean flag
alone establishes a semantic property: callers must supply local soundness. -/
theorem reachable_safe {program : Array Node} {cert : Certificate}
    (h : checkClosure program cert = true) (LocalSafe : Nat → Prop)
    (localSound : ∀ i node, program[i]? = some node → node.localChecked = true → LocalSafe i)
    {root i : Nat} (hr : cert.selected root = true) (walk : Reach program root i)
    {node : Node} (hn : program[i]? = some node) : LocalSafe i :=
  localSound i node hn (checkClosure_sound h hn (reachable_selected h hr walk)).1

/-- Every assumption encountered along any finite walk has an explicit slot. -/
theorem reachable_assumption {program : Array Node} {cert : Certificate}
    (h : checkClosure program cert = true) {root i slot : Nat}
    (hr : cert.selected root = true) (walk : Reach program root i)
    {node : Node} (hn : program[i]? = some node)
    (edge : .assumption slot ∈ node.dependencies) :
    ∃ leaf, cert.ledger.lookup slot = some leaf :=
  (checkClosure_sound h hn (reachable_selected h hr walk)).2 _ edge

/-- Monotonicity compares full typed identities, including contract revisions.
It permits only deletion; a new or changed leaf must fail this check. -/
def checkMonotonic (before after : TcbLedger) : Bool :=
  checkAll after.size fun i => match after.lookup i with
    | none => true
    | some leaf => before.lookup i == some leaf

theorem checkMonotonic_sound {before after : TcbLedger}
    (h : checkMonotonic before after = true) {i : Nat} {leaf : Leaf}
    (present : after.lookup i = some leaf) : before.lookup i = some leaf := by
  have bound : i < after.size := by
    by_cases hi : i < after.size
    · exact hi
    · simp [TcbLedger.lookup, Array.getElem?_eq_none (Nat.le_of_not_gt hi)] at present
  have row := checkAll_sound h bound
  simpa only [present, beq_iff_eq] using row

theorem monotonic_trans {a b c : TcbLedger}
    (hab : ∀ i leaf, b.lookup i = some leaf → a.lookup i = some leaf)
    (hbc : ∀ i leaf, c.lookup i = some leaf → b.lookup i = some leaf) :
    ∀ i leaf, c.lookup i = some leaf → a.lookup i = some leaf :=
  fun i leaf h => hab i leaf (hbc i leaf h)

end Solver.EndToEnd
