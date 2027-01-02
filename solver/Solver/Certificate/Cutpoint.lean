import Solver.Flow.StepBound
import Solver.Flow.Dispatch
import Solver.Flow.DefinedStores
import Solver.Flow.AccessOrder

namespace Solver.Core.View
variable {P : Platform} {M : MachineSemantics P}

/-- A reduction can exchange facts between components but must preserve
every concrete state in the intersection of their concretizations. -/
def reducedProduct (v w : View M)
    (reduce : (v.product w).AbsState → (v.product w).AbsState)
    (sound : ∀ a s, (v.product w).represents a s → (v.product w).represents (reduce a) s) :
    View M where
  AbsState := (v.product w).AbsState
  represents := (v.product w).represents
  transfer a l b := ∃ raw, (v.product w).transfer a l raw ∧ b = reduce raw
  sim a s l t rep edge := by
    obtain ⟨raw, move, after⟩ := (v.product w).sim a s l t rep edge
    exact ⟨reduce raw, ⟨raw, move, rfl⟩, sound raw t after⟩

theorem reducedProduct_sound (v w : View M)
    (reduce : (v.product w).AbsState → (v.product w).AbsState)
    (sound : ∀ a s, (v.product w).represents a s → (v.product w).represents (reduce a) s)
    {init : MachineState P} {a : (v.product w).AbsState}
    {inv : (v.product w).AbsState → Prop} {safe : MachineState P → Prop}
    (rep : (v.product w).represents a init) (entry : inv (reduce a))
    (edge : ∀ x l y, inv x → (v.product w).transfer x l y → inv (reduce y))
    (exit : ∀ x s, inv x → (v.product w).represents x s → safe s) :
    ∀ s, Reachable M init s → safe s := by
  refine (v.reducedProduct w reduce sound).sound_reachable
    (Inv := inv) (a₀ := reduce a) (sound a init rep) entry ?_ exit
  rintro x l _ h ⟨y, step, rfl⟩
  exact edge x l y h step

end Solver.Core.View

namespace Solver.Certificate.Cutpoint
open Solver.Core Solver.EndToEnd Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

/-! Combine a checked rank and a state property on a single invocation.
A state view keeps the concrete witness for a transfer. The budget view
can forget its credit (none). Reduction recovers the exact credit from
the successor block, before the edge inclusion check. -/
variable {P : Platform} {M : MachineSemantics P}

private def states (M : MachineSemantics P) : View M where
  AbsState := MachineState P
  represents a s := a = s
  transfer := M.step
  sim _ _ _ t rep step := ⟨t, rep.symm ▸ step, rfl⟩

private def budgets (M : MachineSemantics P) (rank : MachineState P → Nat) : View M where
  AbsState := Option Nat
  represents a s := ∀ n, a = some n → rank s = n
  transfer _ _ _ := True
  sim _ _ _ _ _ _ := ⟨none, trivial, by simp⟩

theorem bounded {init : MachineState P} (rank : MachineState P → Nat)
    {c : Contract P} (sat : ContractSatisfied M init c)
    (decreases : ∀ s l t, Reachable M init s → M.step s l t → rank t ≤ rank s) :
    ∀ s, Reachable M init s → c.post s ∧ rank s ≤ rank init := by
  let reduce : MachineState P × Option Nat → MachineState P × Option Nat :=
    fun x => (x.1, some (rank x.1))
  let inv : MachineState P × Option Nat → Prop :=
    fun x => Reachable M init x.1 ∧ ∃ n, x.2 = some n ∧ rank x.1 = n ∧ n ≤ rank init
  refine View.reducedProduct_sound (states M) (budgets M rank) reduce ?_
    (a := (init, none)) (inv := inv) ⟨rfl, by simp [budgets]⟩
    ⟨.refl _, _, rfl, rfl, Nat.le_refl _⟩ ?_ ?_
  · rintro ⟨a, _⟩ s ⟨rfl, _⟩
    exact ⟨rfl, fun n eq => Option.some.inj eq⟩
  · rintro ⟨s, _⟩ l ⟨t, _⟩ ⟨reach, n, _, eq, le⟩ ⟨step, _⟩
    exact ⟨reach.step step, _, rfl, rfl, Nat.le_trans (decreases s l t reach step) (eq.symm ▸ le)⟩
  · rintro ⟨s, _⟩ _ ⟨reach, n, _, eq, le⟩ ⟨rfl, _⟩
    exact ⟨sat.reachPost s reach, eq.symm ▸ le⟩

variable {f : Fn} {r : StepBound.Ranks} {limit : Nat}

/-- Refuse bounds obtained by getting stuck at an external call. -/
def internalBody (fn : Fn) : Bool :=
  fn.blocks.all fun block => localTerm block.term && block.body.all fun st =>
    match st.body with
    | .call c => (scalarCall c).isSome || (lifetimeMarker c).isSome
    | .extram .. => false
    | _ => true

def Ranked (f : Fn) (r : StepBound.Ranks) (limit : Nat) : Prop :=
  internalBody f = true ∧ StepBound.Verified f r limit ∧
    ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (cpu : CpuId)
      (init : System p d) (args : List Word) (rt : Rt),
      enter f args rt = some (init.cpus cpu).control →
      ∀ c, ContractSatisfied (Hardware.machine p d b) init c →
      ∀ s, Reachable (Hardware.machine p d b) init s →
        c.post s ∧ StepBound.remaining r (s.cpus cpu).control ≤ limit

theorem ranked (ok : (internalBody f && StepBound.check f r limit) = true) : Ranked f r limit := by
  obtain ⟨inside, budgetOK⟩ := Bool.and_eq_true_iff.mp ok
  have proof := StepBound.verified budgetOK
  refine ⟨inside, proof, ?_⟩
  intro p d b cpu init args rt entry c sat
  have budget := proof.satisfied (b := b) entry
  have initial : StepBound.remaining r (init.cpus cpu).control = limit := budget.initPre
  rw [← initial]
  exact bounded (M := Hardware.machine p d b) (fun s : System p d => StepBound.remaining r (s.cpus cpu).control) sat
    (fun s l t reach step => budget.stepGuar s l t reach step)

end Solver.Certificate.Cutpoint
