import Solver.Flow
import Solver.EndToEnd.Projection

/-! Resource safety of recursive call graphs whose functions hold and release
resources. Each row is one function body specialised to one incoming resource
list, with a per-block annotation and an exact resource list at return. A call
site names the callee row, so lock wrappers, release helpers and exclusion
guards that depend on a caller's holdings are all checked exactly. The
certificate is local to each row, while the theorem covers executions of any
length and recursion of any depth. Termination is not claimed. -/
namespace Solver.EndToEnd.CallResource
open Solver.Core Klean.Flow

structure Row where
  cfg : Cfg
  inv : Inv
  entry : List String
  post : List String
  /-- `(source block, callee row, return block)`. -/
  calls : List (Nat × Nat × Nat)
  openEffects : Nat

abbrev Table := List Row

/-- A call must be entered with the holdings the callee row assumes, and the
return block must expect what that row leaves behind. -/
def checkCall (t : Table) (r : Row) (out : List String) (j d : Nat) : Bool :=
  match t[j]? with
  | none => false
  | some c => decide (c.entry = out) && decide (d < r.cfg.n) &&
      decide (invAt r.inv d = some c.post)

def checkBlock (t : Table) (r : Row) (b : Nat) : Bool :=
  match invAt r.inv b with
  | none => true
  | some h =>
    excludesList h (actionsAt r.cfg b) &&
    match blockEffect h (actionsAt r.cfg b) with
    | none => false
    | some out =>
      (!isExit r.cfg b || decide (out = r.post)) &&
      (succs r.cfg b).all
        (fun d => decide (d < r.cfg.n) && decide (invAt r.inv d = some out)) &&
      r.calls.all (fun c => c.1 != b || checkCall t r out c.2.1 c.2.2)

def checkRow (t : Table) (r : Row) : Bool :=
  r.openEffects == 0 && decide (r.cfg.entry < r.cfg.n) &&
  decide (invAt r.inv r.cfg.entry = some r.entry) &&
  (List.range r.cfg.n).all (checkBlock t r)

def check (t : Table) : Bool := t.all (checkRow t)

/-- A suspended or running activation: a row and the block it executes next. -/
structure Frame where
  row : Nat
  block : Nat
  deriving DecidableEq

structure Point where
  stack : List Frame
  /-- `none` records a failed release; it is a state, never a blocked step. -/
  held : Option (List String)
  deriving DecidableEq

def after (r : Row) (b : Nat) (h : Option (List String)) : Option (List String) :=
  h.bind fun h => blockEffect h (actionsAt r.cfg b)

/-- Each move runs the actions of the current block, then branches, calls or
returns. A row with unmodelled effects may do anything. -/
inductive Move (t : Table) : Point → Point → Prop where
  | branch {i b d tail h r} : t[i]? = some r → (b, d) ∈ r.cfg.edges →
      Move t ⟨⟨i, b⟩ :: tail, h⟩ ⟨⟨i, d⟩ :: tail, after r b h⟩
  | call {i b j d tail h r c} : t[i]? = some r → (b, j, d) ∈ r.calls → t[j]? = some c →
      Move t ⟨⟨i, b⟩ :: tail, h⟩ ⟨⟨j, c.cfg.entry⟩ :: ⟨i, d⟩ :: tail, after r b h⟩
  | ret {i b tail h r} : t[i]? = some r → isExit r.cfg b = true →
      Move t ⟨⟨i, b⟩ :: tail, h⟩ ⟨tail, after r b h⟩
  | unknown {i b tail h r y} : t[i]? = some r → r.openEffects ≠ 0 →
      Move t ⟨⟨i, b⟩ :: tail, h⟩ y

/-- Every suspended caller expects exactly what its callee will leave. -/
def Chain (t : Table) (last : List String) : List String → List Frame → Prop
  | out, [] => out = last
  | out, f :: tail => ∃ r, t[f.row]? = some r ∧ f.block < r.cfg.n ∧
      invAt r.inv f.block = some out ∧ Chain t last r.post tail

def Valid (t : Table) (last : List String) (x : Point) : Prop :=
  match x.stack with
  | [] => x.held = some last
  | f :: tail => ∃ r h, t[f.row]? = some r ∧ f.block < r.cfg.n ∧
      x.held = some h ∧ invAt r.inv f.block = some h ∧ Chain t last r.post tail

/-- No release has failed, the pending block respects its exclusion guards and
releases only what is held, and a completed root leaves exactly `last`. -/
def Safe (t : Table) (last : List String) (x : Point) : Prop :=
  ∃ h, x.held = some h ∧
    match x.stack with
    | [] => h = last
    | f :: _ => ∃ r, t[f.row]? = some r ∧
        excludesList h (actionsAt r.cfg f.block) = true ∧
        ∃ out, blockEffect h (actionsAt r.cfg f.block) = some out

variable {t : Table} {last : List String}

private theorem row_ok (ok : check t = true) {i : Nat} {r : Row} (found : t[i]? = some r) :
    r.openEffects = 0 ∧ r.cfg.entry < r.cfg.n ∧ invAt r.inv r.cfg.entry = some r.entry ∧
      ∀ b, b < r.cfg.n → checkBlock t r b = true := by
  have row := List.all_eq_true.mp ok r (List.mem_of_getElem? found)
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at row
  exact ⟨row.1.1.1, row.1.1.2, row.1.2, row.2⟩

private theorem block_ok {r : Row} {b : Nat} {h : List String}
    (pass : checkBlock t r b = true) (atBlock : invAt r.inv b = some h) :
    excludesList h (actionsAt r.cfg b) = true ∧
    ∃ out, blockEffect h (actionsAt r.cfg b) = some out ∧
      (isExit r.cfg b = true → out = r.post) ∧
      (∀ d, (b, d) ∈ r.cfg.edges → d < r.cfg.n ∧ invAt r.inv d = some out) ∧
      (∀ j d, (b, j, d) ∈ r.calls → checkCall t r out j d = true) := by
  simp only [checkBlock, atBlock, Bool.and_eq_true] at pass
  refine ⟨pass.1, ?_⟩
  have rest := pass.2
  cases effect : blockEffect h (actionsAt r.cfg b) with
  | none => simp [effect] at rest
  | some out =>
    simp only [effect, Bool.and_eq_true] at rest
    obtain ⟨⟨exit, branches⟩, calls⟩ := rest
    refine ⟨out, rfl, ?_, ?_, ?_⟩
    · intro isRet
      simpa [isRet] using exit
    · intro d edge
      have mem : d ∈ succs r.cfg b := by simp [succs, edge]
      simpa using List.all_eq_true.mp branches d mem
    · intro j d edge
      simpa using List.all_eq_true.mp calls _ edge

theorem preserve (ok : check t = true) {x y : Point}
    (valid : Valid t last x) (move : Move t x y) : Valid t last y := by
  -- All four moves leave a non-empty stack, whose head row is certified.
  have head : ∀ {i b tail h r}, t[i]? = some r → Valid t last ⟨⟨i, b⟩ :: tail, h⟩ →
      ∃ held out, h = some held ∧ after r b h = some out ∧ Chain t last r.post tail ∧
        (isExit r.cfg b = true → out = r.post) ∧
        (∀ d, (b, d) ∈ r.cfg.edges → d < r.cfg.n ∧ invAt r.inv d = some out) ∧
        (∀ j d, (b, j, d) ∈ r.calls → checkCall t r out j d = true) := by
    intro i b tail h r found valid
    obtain ⟨r', held, found', bound, eq, atBlock, chain⟩ := valid
    obtain rfl : r = r' := Option.some.inj (found.symm.trans found')
    obtain ⟨_, out, effect, exit, branches, calls⟩ :=
      block_ok ((row_ok ok found).2.2.2 b bound) atBlock
    refine ⟨held, out, eq, ?_, chain, exit, branches, calls⟩
    have eq' : h = some held := eq
    simp [after, eq', effect]
  cases move with
  | @branch i b d tail h r found edge =>
    obtain ⟨_, out, _, eff, chain, _, branches, _⟩ := head found valid
    exact ⟨r, out, found, (branches d edge).1, eff, (branches d edge).2, chain⟩
  | @call i b j d tail h r c found edge callee =>
    obtain ⟨_, out, _, eff, chain, _, _, calls⟩ := head found valid
    have good := calls j d edge
    simp only [checkCall, callee, Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨pre, bound⟩, resume⟩ := good
    have start := row_ok ok callee
    exact ⟨c, out, callee, start.2.1, eff, pre ▸ start.2.2.1, r, found, bound, resume, chain⟩
  | @ret i b tail h r found isRet =>
    obtain ⟨_, out, _, eff, chain, exit, _, _⟩ := head found valid
    rw [exit isRet] at eff
    cases tail with
    | nil => exact eff.trans (congrArg some chain)
    | cons f rest =>
      obtain ⟨r', found', bound, atBlock, chain'⟩ := chain
      exact ⟨r', r.post, found', bound, eff, atBlock, chain'⟩
  | @unknown i b tail h r y found openRow =>
    exact False.elim (openRow (row_ok ok found).1)

theorem valid_safe (ok : check t = true) {x : Point} (valid : Valid t last x) :
    Safe t last x := by
  obtain ⟨stack, held⟩ := x
  cases stack with
  | nil => exact ⟨last, valid, rfl⟩
  | cons f tail =>
    obtain ⟨r, h, found, bound, eq, atBlock, _⟩ := valid
    obtain ⟨clean, out, effect, _⟩ := block_ok ((row_ok ok found).2.2.2 _ bound) atBlock
    exact ⟨h, eq, r, found, clean, out, effect⟩

def initial (i : Nat) (r : Row) : Point := ⟨[⟨i, r.cfg.entry⟩], some r.entry⟩

variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point)

def contract (t : Table) (i : Nat) (r : Row) : Contract P where
  pre s := read s = initial i r
  post s := Safe t r.post (read s)
  rely _ _ := True
  guarantee s u := read u = read s ∨ Move t (read s) (read u)
  traceSafe _ := True

/-- What remains to be established about the program: the observation starts at
the root and every reachable step is covered by the call-graph moves. -/
def residual (t : Table) (i : Nat) (r : Row) : List Assumption :=
  [⟨"invocation entry and call, return, effect and interference binding", .binaryBinding,
    read init = initial i r ∧ ∀ s l u, Reachable M init s → M.step s l u →
      read u = read s ∨ Move t (read s) (read u)⟩]

def Verified (t : Table) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point) (i : Nat) (r : Row), t[i]? = some r →
    AllAssumptionsHold (residual M init read t i r) →
    ContractSatisfied M init (contract read t i r)

/-- One check of the table covers every root row. -/
theorem verified (ok : check t = true) : Verified t := by
  intro P M init read i r found ledger
  have start : read init = initial i r := ledger.1.1
  have step := ledger.1.2
  have valid : ∀ s, Reachable M init s → Valid t r.post (read s) := by
    intro s reach
    refine (Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun s => Reachable M init s ∧ Valid t r.post (read s))
      ⟨.refl _, ?_⟩ ?_ s reach).2
    · have row := row_ok ok found
      rw [start]
      exact ⟨r, r.entry, found, row.2.1, rfl, row.2.2.1, rfl⟩
    · intro s l u ⟨reach, before⟩ edge
      refine ⟨reach.step edge, ?_⟩
      rcases step s l u reach edge with same | move
      · rw [same]
        exact before
      · exact preserve ok before move
  exact ⟨start, fun s l u reach edge => step s l u reach edge,
    fun s reach => valid_safe ok (valid s reach), fun _ _ _ => trivial⟩

/-- A caller may consume the call-graph contract; the binding premise stays visible. -/
theorem Verified.discharge {t : Table} (proof : Verified t) {i : Nat} {r : Row}
    (found : t[i]? = some r) {name : String} {rest : List Assumption} {goal : Prop}
    (caller : AllAssumptionsHold
      (requiresContract M init name (contract read t i r) :: rest) → goal)
    (h : AllAssumptionsHold (residual M init read t i r ++ rest)) : goal :=
  dischargeWith caller (proof M init read i r found) h

end Solver.EndToEnd.CallResource
