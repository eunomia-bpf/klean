import Solver.Core.Projection

/-! Reflective precedence certificates. Every machine step must have a
label-preserving representative. Histories are proof data only. -/
namespace Solver.EndToEnd.Order
open Solver.Core

variable {X A : Type} {P : Platform}
  (next : X → List (A × X)) (prior : A → List A) (required : X → List A)

/-- Check all prefixes, including terminal states. The history is stored
newest first. Exhaustion never counts as a successful leaf. -/
def check [BEq A] : Nat → X → List A → Bool
  | 0, _, _ => false
  | n+1, x, hist =>
    (required x).reverse.isSublist hist && (next x).all fun (a, y) =>
      (prior a).reverse.isSublist hist && check n y (a :: hist)

variable (M : MachineSemantics P) (init : MachineState P)
  (read : MachineState P → X) (start : X) (label : A → Label)

/-- The abstraction must cover every possible label between the same
endpoints, even when two actions have the same visible effect. -/
def coverage : Contract P where
  pre s := read s = start
  post _ := True
  rely _ _ := True
  guarantee s t := ∀ l, M.step s l t →
    ∃ a, (a, read t) ∈ next (read s) ∧ label a = l
  traceSafe _ := True

/-- Keep the action witnesses even for silent or indistinguishable labels. -/
inductive Walk (next : X → List (A × X)) (start : X) : List A → X → Prop where
  | nil : Walk next start [] start
  | snoc {xs x a y} : Walk next start xs x → (a, y) ∈ next x →
      Walk next start (xs ++ [a]) y

def contains (tr : Trace) (x : X) (events : List A) : Prop :=
  ∃ acts, Walk next start acts x ∧ acts.map label = tr ∧ events.Sublist acts

/-- The required events occur in order in the actual Core trace. The
prerequisites of the next event must already occur in its strict prefix. -/
def ordering : Contract P where
  pre s := read s = start
  post s := ∀ tr, Steps M init tr s → contains next start label tr (read s) (required (read s))
  rely _ _ := True
  guarantee _ _ := True
  traceSafe tr := ∀ s, Steps M init tr s → ∀ l t, M.step s l t →
    ∃ a, (a, read t) ∈ next (read s) ∧ label a = l ∧ contains next start label tr (read s) (prior a)

variable [BEq A] [LawfulBEq A]

theorem satisfied {n : Nat} (ok : check next prior required n start [] = true)
    (impl : ContractSatisfied M init (coverage next M read start label)) :
    ContractSatisfied M init (ordering next prior required M init read start label) := by
  have lift : ∀ {s tr t}, Reachable M init s → Steps M s tr t →
      ∀ k hist, check next prior required k (read s) hist = true →
      Walk next start hist.reverse (read s) →
      ∃ j ys, check next prior required j (read t) ys = true ∧
        Walk next start ys.reverse (read t) ∧
        ys.reverse.map label = hist.reverse.map label ++ tr := by
    intro s tr t hr path
    induction path with
    | refl => exact fun k hist h w => ⟨k, hist, h, w, by simp⟩
    | @step s u t l tr hs _ ih =>
      rintro (_ | k) hist pass walk
      · contradiction
      obtain ⟨a, mem, rfl⟩ := impl.stepGuar s l u hr hs l hs
      have edge := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 (a, read u) mem
      obtain ⟨j, ys, good, last, eq⟩ :=
        ih (hr.step hs) k (a :: hist) (Bool.and_eq_true_iff.mp edge).2
          (by simpa using walk.snoc mem)
      exact ⟨j, ys, good, last, by simpa using eq⟩
  have initial : check next prior required n (read init) [] = true := by
    rw [show read init = start from impl.initPre]
    exact ok
  have history : ∀ {tr s}, Steps M init tr s →
      ∃ k ys, check next prior required (k+1) (read s) ys = true ∧
        Walk next start ys.reverse (read s) ∧ ys.reverse.map label = tr := by
    intro tr s path
    have walk : Walk next start [] (read init) := by
      rw [show read init = start from impl.initPre]
      exact .nil
    obtain ⟨_|k, ys, pass, last, eq⟩ := lift (.refl _) path n [] initial walk
    · contradiction
    exact ⟨k, ys, pass, last, by simpa using eq⟩
  have priorEvents {xs ys : List A} (h : xs.reverse.isSublist ys = true) :
      xs.Sublist ys.reverse := by
    simpa using (List.isSublist_iff_sublist.mp h).reverse
  refine ⟨impl.initPre, fun _ _ _ _ _ => trivial, ?_, ?_⟩
  · intro s _ tr path
    obtain ⟨_, ys, pass, last, eqs⟩ := history path
    exact ⟨_, last, eqs, priorEvents (Bool.and_eq_true_iff.mp pass).1⟩
  · intro tr _ _ s path l t hs
    obtain ⟨_, ys, pass, last, eqs⟩ := history path
    obtain ⟨a, mem, eq⟩ := impl.stepGuar s l t ⟨_, path⟩ hs l hs
    have edge := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 (a, read t) mem
    exact ⟨a, mem, eq, _, last, eqs, priorEvents (Bool.and_eq_true_iff.mp edge).1⟩

end Solver.EndToEnd.Order

namespace Solver.EndToEnd
open Solver.Core

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}

/-- Intersection on a shared execution. The caller must respect both
rely relations. Neither trace obligation is lost during composition. -/
def joint (a b : Contract P) : Contract P where
  pre s := a.pre s ∧ b.pre s
  post s := a.post s ∧ b.post s
  rely s t := a.rely s t ∧ b.rely s t
  guarantee s t := a.guarantee s t ∧ b.guarantee s t
  traceSafe tr := a.traceSafe tr ∧ b.traceSafe tr

theorem joint_satisfied {a b : Contract P} :
    ContractSatisfied M init (joint a b) ↔
      ContractSatisfied M init a ∧ ContractSatisfied M init b := by
  constructor
  · intro h
    exact ⟨⟨h.initPre.1, fun s l t r e => (h.stepGuar s l t r e).1,
              fun s r => (h.reachPost s r).1, fun tr s path => (h.traceOk tr s path).1⟩,
           ⟨h.initPre.2, fun s l t r e => (h.stepGuar s l t r e).2,
              fun s r => (h.reachPost s r).2, fun tr s path => (h.traceOk tr s path).2⟩⟩
  · rintro ⟨x, y⟩
    exact ⟨⟨x.initPre, y.initPre⟩,
           fun s l t r e => ⟨x.stepGuar s l t r e, y.stepGuar s l t r e⟩,
           fun s r => ⟨x.reachPost s r, y.reachPost s r⟩,
           fun tr s path => ⟨x.traceOk tr s path, y.traceOk tr s path⟩⟩

/-- A caller expecting the combined contract can use separate proofs.
Dependencies are explicit, including any external device specification. -/
theorem dischargeJoint {a b : Contract P} {name : String} {deps rest : List Assumption}
    {goal : Prop}
    (caller : AllAssumptionsHold (requiresContract M init name (joint a b) :: rest) → goal)
    (left : AllAssumptionsHold deps → ContractSatisfied M init a)
    (right : AllAssumptionsHold deps → ContractSatisfied M init b) :
    AllAssumptionsHold (deps ++ rest) → goal :=
  dischargeWith caller (fun h => joint_satisfied.mpr ⟨left h, right h⟩)

end Solver.EndToEnd

/-! A label-preserving projection transports the entire contract, including
trace obligations. All implementation dependencies stay in the ledger. -/
namespace Solver.EndToEnd
open Solver.Core

variable {P Q : Platform} {M : MachineSemantics P} {N : MachineSemantics Q}
  {init : MachineState P} (f : MachineState P → MachineState Q)

def pullback (c : Contract Q) : Contract P where
  pre s := c.pre (f s)
  post s := c.post (f s)
  rely s t := c.rely (f s) (f t)
  guarantee s t := c.guarantee (f s) (f t)
  traceSafe := c.traceSafe

def PreservesSteps (M : MachineSemantics P) (N : MachineSemantics Q) : Prop :=
  ∀ ⦃s l t⦄, M.step s l t → N.step (f s) l (f t)

variable {f}

theorem PreservesSteps.trace (h : PreservesSteps f M N) {tr s}
    (run : Steps M init tr s) : Steps N (f init) tr (f s) := by
  induction run with
  | refl => exact .refl _
  | step first _ ih => exact .step (h first) ih

theorem PreservesSteps.reaches (h : PreservesSteps f M N) {s}
    (hr : Reachable M init s) : Reachable N (f init) (f s) :=
  hr.imp fun _ run => h.trace run

theorem PreservesSteps.satisfied (h : PreservesSteps f M N) {c : Contract Q}
    (impl : ContractSatisfied N (f init) c) : ContractSatisfied M init (pullback f c) where
  initPre := impl.initPre
  stepGuar _ _ _ hr step := impl.stepGuar _ _ _ (h.reaches hr) (h step)
  reachPost _ hr := impl.reachPost _ (h.reaches hr)
  traceOk _ _ run := impl.traceOk _ _ (h.trace run)

theorem PreservesSteps.discharge {name : String} {goal : Prop} {c : Contract Q}
    {deps rest : List Assumption} (h : PreservesSteps f M N)
    (caller : AllAssumptionsHold (requiresContract M init name (pullback f c) :: rest) → goal)
    (callee : AllAssumptionsHold deps → ContractSatisfied N (f init) c)
    (ledger : AllAssumptionsHold (deps ++ rest)) : goal :=
  dischargeWith caller (fun a => h.satisfied (callee a)) ledger

/-- Discharge an intersection across a projection. The local implementation
can observe information erased by the projection. Neither dependency list
is allowed to justify the other implementation. -/
theorem PreservesSteps.dischargeJoint {name : String} {goal : Prop}
    {outer : Contract Q} {inner : Contract P} {left right rest : List Assumption}
    (h : PreservesSteps f M N)
    (caller : AllAssumptionsHold
      (requiresContract M init name (joint (pullback f outer) inner) :: rest) → goal)
    (projected : AllAssumptionsHold left → ContractSatisfied N (f init) outer)
    (concrete : AllAssumptionsHold right → ContractSatisfied M init inner)
    (ledger : AllAssumptionsHold (left ++ (right ++ rest))) : goal := by
  refine h.discharge (name := name) (rest := right ++ rest) ?_ projected ledger
  intro a
  refine dischargeWith (name := name) (rest := rest) ?_ concrete a.2
  intro b
  exact caller ⟨joint_satisfied.mpr ⟨a.1, b.1⟩, b.2⟩

end Solver.EndToEnd
