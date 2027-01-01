import Solver.EndToEnd.Flow

/-!
# Resource effects that depend on the outcome of a transfer

A conditional acquisition takes effect only on some outcomes of a branch.
`Program` records such effects on individual transfers. A certificate is an
ordinary `checkInvE` certificate over any graph which routes each effectful
transfer through a block of its own. `covers` checks that relation, so the
search which builds the graph needs no trust.

Which successor carries the effect is part of `Program`. It reaches the
theorem premises through the binding between the machine and the program.
-/
namespace Solver.Flow.Edge
open Solver.Core Klean.Flow Solver.EndToEnd Solver.EndToEnd.Flow

/-- One transfer from `src` to `dst` which performs `actions`. The block
`via` carries these actions in the certificate graph. -/
structure Arm where
  src : Nat
  via : Nat
  dst : Nat
  actions : List String

/-- `cfg.edges` are transfers without effects. A pair of blocks may occur
both there and in `arms`, and then either outcome is possible. -/
structure Program where
  cfg : Cfg
  arms : List Arm

/-- The certificate graph keeps every original block and transfer. Blocks
past `p.cfg.n` are free for the effects of the arms. -/
def covers (p : Program) (low : Cfg) : Bool :=
  decide (low.entry = p.cfg.entry) && decide (p.cfg.entry < p.cfg.n) &&
  decide (p.cfg.n ≤ low.n) &&
  decide (low.actions.filter (fun a => decide (a.1 < p.cfg.n)) = p.cfg.actions) &&
  p.cfg.edges.all (fun e => decide (e ∈ low.edges) && decide (e.2 < p.cfg.n)) &&
  p.arms.all (fun a => decide ((a.src, a.via) ∈ low.edges) &&
    decide ((a.via, a.dst) ∈ low.edges) && decide (actionsAt low a.via = a.actions) &&
    decide (a.dst < p.cfg.n))

/-- The effect of one arm, taken after the effect of its source block. -/
def Taken (p : Program) (x y : Point) : Prop :=
  ∃ a ∈ p.arms, x.pc = some a.src ∧ y.pc = some a.dst ∧
    y.held = (x.held.bind fun h => blockEffect h (actionsAt p.cfg a.src)).bind
      (fun h => blockEffect h a.actions)

/-- A block boundary of the original program. -/
def Move (p : Program) (x y : Point) : Prop :=
  (control p.cfg x y ∧ update p.cfg x y) ∨ Taken p x y

/-- `guard` is a further per-block check over the held state, for example a
required resource. Use `fun _ _ => true` for balance and exclusion only. -/
def Safe (p : Program) (post : List String) (guard : List String → List String → Bool)
    (x : Point) : Prop :=
  safe p.cfg post x ∧
    ∀ b h, x.pc = some b → x.held = some h → guard h (actionsAt p.cfg b) = true

private def valid (p : Program) (inv : Inv) (post : List String) (x : Point) : Prop :=
  match x.pc with
  | none => x.held = some post
  | some b => b < p.cfg.n ∧ ∃ h, x.held = some h ∧ invAt inv b = some h

private structure Covered (p : Program) (low : Cfg) : Prop where
  entry : low.entry = p.cfg.entry
  bound : p.cfg.entry < p.cfg.n
  size : p.cfg.n ≤ low.n
  acts : ∀ b, b < p.cfg.n → actionsAt low b = actionsAt p.cfg b
  edge : ∀ b d, (b, d) ∈ p.cfg.edges → (b, d) ∈ low.edges ∧ d < p.cfg.n
  arm : ∀ a ∈ p.arms, (a.src, a.via) ∈ low.edges ∧ (a.via, a.dst) ∈ low.edges ∧
    actionsAt low a.via = a.actions ∧ a.dst < p.cfg.n

private theorem covered {p : Program} {low : Cfg} (ok : covers p low = true) :
    Covered p low := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨entry, bound⟩, size⟩, acts⟩, edges⟩, arms⟩ := ok
  refine ⟨entry, bound, size, fun b hb => ?_, fun b d h => edges (b, d) h, fun a h => ?_⟩
  · unfold actionsAt
    rw [← acts, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x _
    by_cases eq : x.1 = b <;> simp [eq, hb]
  · obtain ⟨⟨⟨enter, leave⟩, effect⟩, dst⟩ := arms a h
    exact ⟨enter, leave, effect, dst⟩

variable {p : Program} {low : Cfg} {inv : Inv} {entry post : List String}

private theorem preserve (ok : checkInvE low inv entry post = true)
    (c : Covered p low) {x y : Point} (hx : valid p inv post x) (move : Move p x y) :
    valid p inv post y := by
  rcases move with ⟨⟨b, pc, edge⟩, effect⟩ | ⟨a, mem, pc, dest, effect⟩
  · simp only [valid, pc] at hx
    obtain ⟨bound, h, held, atBlock⟩ := hx
    have bn : b < low.n := Nat.lt_of_lt_of_le bound c.size
    have eff := effect b pc
    simp only [held, Option.bind_some] at eff
    unfold valid
    cases dest : y.pc with
    | none =>
      rw [dest] at edge
      have exit : isExit low b = true := by
        simpa only [isExit, c.acts b bound] using edge
      have done := checkInvE_exit _ _ _ _ ok b bn atBlock exit
      rw [c.acts b bound] at done
      exact eff.trans done
    | some d =>
      rw [dest] at edge
      obtain ⟨through, dn⟩ := c.edge b d edge
      obtain ⟨_, out, done, next⟩ := checkInvE_step _ _ _ _ ok b d bn atBlock through
      rw [c.acts b bound] at done
      exact ⟨dn, out, eff.trans done, next⟩
  · simp only [valid, pc] at hx
    obtain ⟨bound, h, held, atBlock⟩ := hx
    have bn : a.src < low.n := Nat.lt_of_lt_of_le bound c.size
    obtain ⟨enter, leave, acts, dn⟩ := c.arm a mem
    obtain ⟨_, mid, first, atVia⟩ :=
      checkInvE_step _ _ _ _ ok a.src a.via bn atBlock enter
    have vn : a.via < low.n :=
      shape_bounds low (checkInvE_mem _ _ _ _ ok a.src bn).2.2.2 enter
    obtain ⟨_, out, second, next⟩ :=
      checkInvE_step _ _ _ _ ok a.via a.dst vn atVia leave
    rw [c.acts a.src bound] at first
    rw [acts] at second
    simp only [held, Option.bind_some, first, second] at effect
    simp only [valid, dest]
    exact ⟨dn, out, effect, next⟩

private theorem safe_of_valid {guard : List String → List String → Bool}
    (ok : checkInvE low inv entry post = true) (c : Covered p low)
    (guards : ∀ b, b < low.n → ∀ h, invAt inv b = some h →
      guard h (actionsAt low b) = true)
    {x : Point} (hx : valid p inv post x) : Safe p post guard x := by
  unfold valid at hx
  unfold Safe safe
  cases pc : x.pc with
  | none =>
    rw [pc] at hx
    exact ⟨hx, fun _ _ h => by cases h⟩
  | some b =>
    rw [pc] at hx
    obtain ⟨bound, h, held, atBlock⟩ := hx
    have bn : b < low.n := Nat.lt_of_lt_of_le bound c.size
    have good := blockOk_effect _ _ _ _ atBlock (checkInvE_mem _ _ _ _ ok b bn).1
    rw [c.acts b bound] at good
    refine ⟨⟨h, held, good.1, good.2, fun exit => ?_⟩, fun b' h' eq same => ?_⟩
    · have exit' : isExit low b = true := by
        simpa only [isExit, c.acts b bound] using exit
      have done := checkInvE_exit _ _ _ _ ok b bn atBlock exit'
      rwa [c.acts b bound] at done
    · cases eq
      obtain rfl : h = h' := Option.some.inj (held.symm.trans same)
      rw [← c.acts b bound]
      exact guards b bn h atBlock

variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point)

/-- The observed effects of the implementation, calls included. No safety of
the held state is assumed, and a failed release remains observable. -/
def effects (p : Program) (read : MachineState P → Point) : Contract P where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := read t = read s ∨ Move p (read s) (read t)
  traceSafe _ := True

def residual (p : Program) (entry : List String) : List Assumption :=
  [⟨"entry binding", .binaryBinding, read init = ⟨some p.cfg.entry, some entry⟩⟩,
   requiresContract M init "control flow, outcome effects and calls" (effects p read)]

def balance (p : Program) (entry post : List String)
    (guard : List String → List String → Bool) (read : MachineState P → Point) :
    Contract P where
  pre s := read s = ⟨some p.cfg.entry, some entry⟩
  post s := Safe p post guard (read s)
  rely _ _ := True
  guarantee s t := read t = read s ∨ Move p (read s) (read t)
  traceSafe _ := True

/-- One certificate over the covering graph gives balance, exclusion and the
chosen guard at every reachable block boundary of the original program. -/
theorem verified {guard : List String → List String → Bool}
    (ok : checkInvE low inv entry post = true) (cov : covers p low = true)
    (guards : ∀ b, b < low.n → ∀ h, invAt inv b = some h →
      guard h (actionsAt low b) = true)
    (ledger : AllAssumptionsHold (residual M init read p entry)) :
    ContractSatisfied M init (balance p entry post guard read) := by
  have c := covered cov
  have start : read init = ⟨some p.cfg.entry, some entry⟩ := ledger.1
  have impl : ContractSatisfied M init (effects p read) := ledger.2.1
  refine ⟨start, impl.stepGuar, fun s hr => safe_of_valid ok c guards ?_,
    fun _ _ _ => trivial⟩
  refine Reachable.invariant_induction (Inv := fun s => Reachable M init s ∧
    valid p inv post (read s)) ⟨.refl _, ?_⟩ (fun s l t h step => ?_) s hr |>.2
  · have atEntry := checkInvE_entry _ _ _ _ ok
    rw [c.entry] at atEntry
    rw [start]
    exact ⟨c.bound, entry, rfl, atEntry⟩
  · refine ⟨h.1.step step, ?_⟩
    rcases impl.stepGuar s l t h.1 step with same | move
    · rw [same]
      exact h.2
    · exact preserve ok c h.2 move

end Solver.Flow.Edge
