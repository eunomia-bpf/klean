import Solver.Flow
import Solver.EndToEnd.Projection

/-! Lift resource certificates through a block-boundary observation of a
machine execution. A failed release is observable, never a blocked step. -/
namespace Solver.EndToEnd.Flow
open Solver.Core Klean.Flow

structure Point where
  /-- No successor after return. -/
  pc : Option Nat
  /-- Failure of the effect interpreter is distinct from an empty holding. -/
  held : Option (List String)

def control (cfg : Cfg) (x y : Point) : Prop :=
  ∃ b, x.pc = some b ∧ match y.pc with
    | some dst => (b, dst) ∈ cfg.edges
    | none => isExit cfg b = true

def update (cfg : Cfg) (x y : Point) : Prop :=
  ∀ b, x.pc = some b →
    y.held = x.held.bind fun h => blockEffect h (actionsAt cfg b)

def safe (cfg : Cfg) (post : List String) (x : Point) : Prop :=
  match x.pc with
  | none => x.held = some post
  | some b => ∃ h, x.held = some h ∧ excludesList h (actionsAt cfg b) = true ∧
      (∃ out, blockEffect h (actionsAt cfg b) = some out) ∧
      (isExit cfg b = true → blockEffect h (actionsAt cfg b) = some post)

private def valid (cfg : Cfg) (inv : Inv) (post : List String) (x : Point) : Prop :=
  match x.pc with
  | none => x.held = some post
  | some b => b < cfg.n ∧ ∃ h, x.held = some h ∧ invAt inv b = some h

variable {cfg : Cfg} {inv : Inv} {entry post : List String}

private theorem preserve (ok : checkInvE cfg inv entry post = true)
    {x y : Point} (hx : valid cfg inv post x) (edge : control cfg x y)
    (step : update cfg x y) : valid cfg inv post y := by
  obtain ⟨b, pc, move⟩ := edge
  simp only [valid, pc] at hx
  obtain ⟨bound, h, held, atBlock⟩ := hx
  have effect := step b pc
  simp only [held, Option.bind_some] at effect
  unfold valid
  cases dest : y.pc with
  | none =>
    rw [dest] at move
    exact effect.trans (checkInvE_exit _ _ _ _ ok b bound atBlock move)
  | some d =>
    rw [dest] at move
    obtain ⟨_, out, done, next⟩ := checkInvE_step _ _ _ _ ok b d bound atBlock move
    exact ⟨shape_bounds cfg (checkInvE_mem _ _ _ _ ok b bound).2.2.2 move,
      out, effect.trans done, next⟩

variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point)

/-- This contract specifies effects even when they fail. It assumes neither
exclusion safety nor an entry invariant or a balanced return. -/
def effects (cfg : Cfg) (read : MachineState P → Point) : Contract P where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := read t ≠ read s → update cfg (read s) (read t)
  traceSafe _ := True

def residual (cfg : Cfg) (entry : List String) : List Assumption :=
  [⟨"entry and control-flow binding", .binaryBinding,
    read init = ⟨some cfg.entry, some entry⟩ ∧
    ∀ s l t, M.step s l t → read t ≠ read s → control cfg (read s) (read t)⟩,
   requiresContract M init "block effects including calls" (effects cfg read)]

def balance (cfg : Cfg) (entry post : List String) (read : MachineState P → Point) :
    Contract P where
  pre s := read s = ⟨some cfg.entry, some entry⟩
  post s := safe cfg post (read s)
  rely _ _ := True
  guarantee s t := read t = read s ∨
    (control cfg (read s) (read t) ∧ update cfg (read s) (read t))
  traceSafe _ := True

/-- Restrict frame obligations to reachable sources, exactly the domain
of the implementation guarantee. Every original run is preserved. -/
private def restricted : MachineSemantics P where
  step s l t := Reachable M init s ∧ M.step s l t

private theorem restrictRun {s : MachineState P} (hr : Reachable M init s) :
    Reachable (restricted M init) init s := by
  have both := Reachable.invariant_induction (M := M) (init := init)
    (Inv := fun t => Reachable M init t ∧ Reachable (restricted M init) init t)
    ⟨.refl _, .refl _⟩ (fun _ _ _ h step => ⟨h.1.step step, h.2.step ⟨h.1, step⟩⟩) s hr
  exact both.2

def Verified (cfg : Cfg) (entry post : List String) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point), AllAssumptionsHold (residual M init read cfg entry) →
      ContractSatisfied M init (balance cfg entry post read)

theorem verified (bound : cfg.entry < cfg.n) (ok : checkInvE cfg inv entry post = true) :
    Verified cfg entry post := by
  intro P M init read ledger
  have start : read init = ⟨some cfg.entry, some entry⟩ := ledger.1.1
  have impl : ContractSatisfied M init (effects cfg read) := ledger.2.1
  have frame : ∀ s l t, Reachable M init s → M.step s l t →
      (balance cfg entry post read).guarantee s t := by
    intro s l t hr edge
    by_cases eq : read t = read s
    · exact Or.inl eq
    exact Or.inr ⟨ledger.1.2 s l t edge eq, impl.stepGuar s l t hr edge eq⟩
  refine ⟨start, frame, ?_, fun _ _ _ => trivial⟩
  intro s hr
  have initial : valid cfg inv post (read init) := by
    rw [start]
    exact ⟨bound, entry, rfl, checkInvE_entry _ _ _ _ ok⟩
  have hx := View.frameLift_sound (M := restricted M init) (Inv := valid cfg inv post)
    read (fun x _ y => control cfg x y ∧ update cfg x y)
    (fun a l b h => frame a l b h.1 h.2) initial
    (fun _ _ _ h step => preserve ok h step.1 step.2) s (restrictRun M init hr)
  change safe cfg post (read s)
  unfold valid at hx
  unfold safe
  cases pc : (read s).pc <;> rw [pc] at hx
  · exact hx
  · obtain ⟨hn, h, held, atBlock⟩ := hx
    have good := blockOk_effect _ _ _ _ atBlock (checkInvE_mem _ _ _ _ ok _ hn).1
    exact ⟨h, held, good.1, good.2, checkInvE_exit _ _ _ _ ok _ hn atBlock⟩

/-- A caller may consume precisely the proved balance contract. Its own
premises and both obligations of this projection remain visible. -/
theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : Verified cfg entry post)
    (caller : AllAssumptionsHold
      (requiresContract M init name (balance cfg entry post read) :: rest) → goal)
    (h : AllAssumptionsHold (residual M init read cfg entry ++ rest)) : goal :=
  dischargeWith caller (proof M init read) h

end Solver.EndToEnd.Flow
