import Solver.Certificate.InductiveBound
open Klean.Llvm
open Klean.Llvm.Effect Solver.Core Solver.Certificate.LoopBound.Direct
namespace Sample

def addr : Resolve := fun _ _ _ => some 0

def advance (v : UInt64) : Control → Option Control
  | .running f => match next addr f with
    | .tau x => some x
    | .ret w => some (.halted w)
    | .vis (.load ..) k => some (k (.word v))
    | .vis (.store ..) k | .vis (.storePoison ..) k => some (k .unit)
    | _ => none
  | _ => none

private theorem advances {x y : Control} {v : UInt64} (h : advance v x = some y) :
    Local x y := by
  cases x with
  | running f =>
    unfold advance at h
    cases eq : next addr f with
    | tau z =>
      simp only [eq, Option.some.injEq] at h
      exact h ▸ Local.tau addr eq
    | ret w =>
      simp only [eq, Option.some.injEq] at h
      exact h ▸ Local.ret addr eq
    | vis req k =>
      cases req <;> simp [eq] at h <;> subst y <;>
        exact Local.effect addr _ eq (by intro _ h; cases h)
  | _ => contradiction

def execute (v : UInt64) : Nat → Control → Option Control
  | 0, x => some x
  | n+1, x => (advance v x).bind (execute v n)

private theorem executes {x y : Control} {v : UInt64} {n : Nat}
    (h : execute v n x = some y) : Steps x n y := by
  induction n generalizing x with
  | zero =>
    simp [execute] at h
    exact h ▸ Steps.stop x
  | succ n ih =>
    obtain ⟨_, step, rest⟩ := Option.bind_eq_some_iff.mp h
    exact .step (advances step) (ih rest)

def base : Rt := { mem := Mem.empty }

/- A site witness supplies registers at a call instruction. The separate
entry proof reconstructs a reachable frame by executing the caller. -/
def site (caller : Fn) (label symbol : String) (seed : Nat) : Option Frame := do
  let block ← caller.blocks.find? (·.label == label)
  let tail := block.body.dropWhile fun st => match st.body with
    | .call c => match c.callee with
      | .fn name => name != symbol
      | _ => true
    | _ => true
  let keys := caller.params.map Prod.fst ++ caller.blocks.flatMap fun b =>
    b.body.filterMap (·.result)
  return ⟨caller, { block with body := tail }, { base with regs := keys.map (·, .word seed) }⟩

def response (w : Nat) : EffectResponse :=
  .word w.toUInt64

def restored (dst : Option String) (w : Nat) (f : Frame) :=
  match dst with
  | none => true
  | some key => decide (f.rt.get key = some (Scalar.word w))

def plays (leaf : Fn) (cut : Option Frame) (args : List Nat) (v : UInt64)
    (m w : Nat) (dst : Option String) : Bool :=
  match cut, enter leaf args base with
  | some f, some x =>
    match next addr f, execute v m x with
    | .vis (.call name) k, some (.halted (.word ret)) =>
      match k (response w) with
      | .running r => name == leaf.name && !isMemName leaf.name && ret == w && restored dst w r &&
          (advance v (.running r)).isSome
      | _ => false
    | _, _ => false
  | _, _ => false

def Played (leaf : Fn) (cut : Option Frame) (args : List Nat) (v : UInt64)
    (m w : Nat) (dst : Option String) :=
  ∃ f x k r y, cut = some f ∧ next addr f = .vis (.call leaf.name) k ∧
    enter leaf args base = some x ∧ Steps x m (.halted (.word w)) ∧
    k (response w) = .running r ∧ restored dst w r = true ∧
    advance v (.running r) = some y ∧ Local (.running r) y ∧
    Prefix leaf (.running f) (m+2+1) ∧
    ∀ other, Pair.Trace leaf other (.running f) (m+2+1)

private theorem played {leaf : Fn} {cut args v m w dst}
    (ok : plays leaf cut args v m w dst = true) : Played leaf cut args v m w dst := by
  unfold plays at ok
  split at ok <;> try contradiction
  rename_i f x enterEq
  split at ok <;> try contradiction
  rename_i name k ret nextEq run
  split at ok <;> try contradiction
  rename_i r reply
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨rfl, ordinary⟩, rfl⟩, saved⟩, y, advanceEq⟩ := ok
  rw [Bool.not_eq_true'] at ordinary
  have step := advances advanceEq
  have path := executes run
  refine ⟨f, x, k, r, y, rfl, nextEq, enterEq, path, reply, saved, advanceEq, step, ?_⟩
  constructor
  · refine Prefix.pop addr ordinary nextEq enterEq path (res := response ret) (Or.inr rfl) ?_
    rw [reply]
    exact Prefix.step step (.stop _)
  · intro other
    refine Pair.Trace.pop addr (Or.inl rfl) ordinary nextEq enterEq path (res := response ret) (Or.inr rfl) ?_
    rw [reply]
    exact Pair.Trace.step step (.stop _)


def reached (fn : Fn) (inputs : List Nat) (load : UInt64) (n : Nat) (label : String) :
    Option Frame := do
  let .running f ← execute load n (← enter fn inputs base) | none
  guard (f.block.label == label)
  return f

private theorem prepend {leaf : Fn} {x y : Control} {m n : Nat}
    (steps : Steps x m y) (rest : Prefix leaf y n) : Prefix leaf x (m+n) := by
  induction steps with
  | stop => simpa using rest
  | step step _ ih =>
    rw [Nat.succ_add]
    exact .step step (ih rest)

private theorem fromEntry {caller leaf : Fn} {inputs load n label args v m w dst}
    (ok : plays leaf (reached caller inputs load n label) args v m w dst = true) :
    ∃ x, enter caller inputs base = some x ∧ Prefix leaf x (n+(m+2+1)) := by
  obtain ⟨f, _, _, _, _, cut, _, _, _, _, _, _, _, path, _⟩ := played ok
  unfold reached at cut
  cases start : enter caller inputs base with
  | none => simp [start] at cut
  | some x =>
    cases run : execute load n x with
    | none => simp [start, run] at cut
    | some y =>
      cases y <;> simp [start, run, guard] at cut
      rename_i g
      split at cut <;> simp [failure] at cut
      subst f
      exact ⟨x, rfl, prepend (executes run) path⟩

/-- Evaluate the actual operands of the call at this cut. The effect
request alone supplies only a symbol. Check arity before zipping. -/
def arguments (leaf : Fn) (f : Frame) : Option (List Word) := do
  let some ⟨_, .call c⟩ := f.block.body.head? | none
  guard (c.args.length == leaf.params.length)
  (c.args.zip leaf.params).mapM fun (v, _, ty) => evalVal f.rt ty.bits v

def bindings (leaf : Fn) (args : List Word) (x : Control) : Bool :=
  match x with
  | .running frame => args.length == leaf.params.length &&
      (leaf.params.zip args).all fun ((name, _), value) =>
        decide (frame.rt.get name = some (.word value))
  | _ => false

def matchesAt (leaf : Fn) (cut : Option Frame) (args : List Word) :=
  match cut, enter leaf args base with
  | some f, some x => arguments leaf f == some args && bindings leaf args x
  | _, _ => false

def Matched (leaf : Fn) (cut : Option Frame) (args : List Word) :=
  ∃ f x, cut = some f ∧ arguments leaf f = some args ∧
    enter leaf args base = some x ∧ bindings leaf args x = true

private theorem matched {leaf cut args} (ok : matchesAt leaf cut args = true) :
    Matched leaf cut args := by
  unfold matchesAt at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨_, _, rfl, ok.1, by assumption, ok.2⟩

def finishes (leaf : Fn) (cut : Option Frame) (args : List Nat) (v : UInt64)
    (m w rest answer : Nat) : Bool :=
  match cut, enter leaf args base with
  | some f, some x =>
    match next addr f, execute v m x with
    | .vis (.call name) k, some (.halted (.word ret)) =>
      match k (response w) with
      | .running r =>
        match execute v rest (.running r) with
        | some (.halted (.word result)) =>
          name == leaf.name && !isMemName leaf.name && ret == w && result == answer
        | _ => false
      | _ => false
    | _, _ => false
  | _, _ => false

private theorem localPrefix {leaf : Fn} {x y n} (path : Steps x n y) : Prefix leaf x n := by
  simpa using prepend (leaf := leaf) path (.stop _)

/-- The same frames witness the parameter transfer, callee return and
caller halt. The global prefix budget is applied to that very path. -/
def Completed (caller leaf : Fn) (inputs : List Nat) (load : UInt64) (n : Nat)
    (label : String) (args : List Nat) (v : UInt64) (m w rest answer limit : Nat) :=
  ∃ start f k x r,
    enter caller inputs base = some start ∧ execute load n start = some (.running f) ∧ Steps start n (.running f) ∧
    f.block.label = label ∧ next addr f = .vis (.call leaf.name) k ∧
    arguments leaf f = some args ∧ enter leaf args base = some x ∧
    bindings leaf args x = true ∧ execute v m x = some (.halted (.word w)) ∧
    Steps x m (.halted (.word w)) ∧ k (response w) = .running r ∧
    Steps (.running r) rest (.halted (.word answer)) ∧
    Prefix leaf start (n+(m+2+rest)) ∧ n+(m+2+rest) ≤ limit

private theorem completed {caller leaf : Fn} {inputs load n label args v m w rest answer limit}
    (budget : Verified caller leaf limit)
    (link : Matched leaf (reached caller inputs load n label) args)
    (ok : finishes leaf (reached caller inputs load n label) args v m w rest answer = true) :
    Completed caller leaf inputs load n label args v m w rest answer limit := by
  obtain ⟨f, x, cut, actual, enterEq, bound⟩ := link
  simp only [finishes, cut, enterEq] at ok
  split at ok <;> try contradiction
  rename_i name k ret nextEq run
  split at ok <;> try contradiction
  rename_i r reply
  split at ok <;> try contradiction
  rename_i result tail
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl, ordinary⟩, rfl⟩, rfl⟩ := ok
  rw [Bool.not_eq_true'] at ordinary
  have callee := executes run
  have suffix := executes tail
  have popped : Prefix leaf (.running f) (m+2+rest) := by
    refine Prefix.pop addr ordinary nextEq enterEq callee (res := response ret) (Or.inr rfl) ?_
    rw [reply]
    exact localPrefix suffix
  obtain ⟨start, init, global⟩ := budget.2.2.2 inputs base
  unfold reached at cut
  rw [init] at cut
  cases path : execute load n start with
  | none => simp [path] at cut
  | some y =>
    cases y <;> simp [path, guard] at cut
    rename_i g
    split at cut <;> simp [failure] at cut
    subst f
    have trace := prepend (executes path) popped
    exact ⟨start, g, k, x, r, init, path, executes path, by assumption, nextEq, actual, enterEq,
      bound, run, callee, reply, suffix, trace, global _ trace⟩

end Sample
