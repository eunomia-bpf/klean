import Solver.Flow

/-! A teardown trace projected onto one callback source. Registration is
initially open with arbitrarily many readers. A synchronous removal expands
to close followed by drain. Only drain waits for zero, free has no guard. -/
namespace Klean.Lifecycle.Drain

inductive Event where
  | close | drain | free
  deriving DecidableEq, Repr

/-- Any number of starts and finishes may interleave with the control thread.
The indices are its remaining operations, registration, reader count and
whether storage has been reclaimed. -/
inductive Reach (script : List Event) : List Event → Bool → Nat → Bool → Prop where
  | start (n) : Reach script script true n false
  | enter {xs n f} : Reach script xs true n f → Reach script xs true (n+1) f
  | leave {xs a n f} : Reach script xs a (n+1) f → Reach script xs a n f
  | close {xs a n f} : Reach script (.close :: xs) a n f → Reach script xs false n f
  | drain {xs a f} : Reach script (.drain :: xs) a 0 f → Reach script xs a 0 f
  | free {xs a n f} : Reach script (.free :: xs) a n f → Reach script xs a n true

def check (script : List Event) : Bool :=
  decide (script = [.close, .drain, .free])

/-- No reader can still be active at reclamation or start afterwards.
This is a safety property, with no fairness or progress premise. -/
theorem check_sound {script : List Event} (h : check script = true)
    {xs a n f} (r : Reach script xs a n f) :
    f = true → a = false ∧ n = 0 := by
  have inv : (xs = [.close, .drain, .free] ∧ a = true ∧ f = false) ∨
      (xs = [.drain, .free] ∧ a = false ∧ f = false) ∨
      (xs = [.free] ∧ a = false ∧ n = 0 ∧ f = false) ∨
      (xs = [] ∧ a = false ∧ n = 0 ∧ f = true) := by
    induction r with
    | start => exact .inl ⟨of_decide_eq_true h, rfl, rfl⟩
    | _ => grind
  grind

end Klean.Lifecycle.Drain

namespace Klean.Flow

/-- A bound on intraprocedural block visits, assuming each block completes. -/
def checkRank (cfg : Cfg) (rank : Nat → Nat) : Bool :=
  cfg.edges.all fun (a, b) => decide (rank b < rank a)

theorem checkRank_sound {cfg : Cfg} {rank : Nat → Nat}
    (h : checkRank cfg rank = true) {b path} (walk : WalkFrom cfg b path) :
    path.length ≤ rank b + 1 := by
  induction walk with
  | here => simp
  | @step a b rest edge _ ih =>
    have lt : rank b < rank a := of_decide_eq_true (List.all_eq_true.mp h _ edge)
    simp only [List.length_cons] at ih ⊢
    omega

end Klean.Flow
