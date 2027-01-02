import Solver.Llvm.Poison
import Solver.Llvm.ReducedProduct

/-! Defined results on the emitted SSA effect interface. A body may fail,
diverge or request arbitrary external data. Only a successful return supplies
a word. An address-to-implementation binding is separate from this check. -/
namespace Solver.CallGraph.Returns
open Klean.Llvm Klean.Llvm.Effect Solver.Core Solver.EndToEnd

structure Body where
  index : Nat
  implementation : Nat
  root : Reduced.Row
  deps : Reduced.Table

def Body.rows (b : Body) := b.root :: b.deps

def Body.check (g : Graph) (b : Body) : Bool :=
  (g.lookup b.index).any (fun r => r.implementation == b.implementation) &&
  b.root.post.isSome && Reduced.checkTable b.rows

/-- Refining the scalar at the point of return cannot change the
defined result, including its range before conversion to an effect word. -/
def Defined (b : Body) : Prop :=
  ∀ n v, Reduced.Prefix b.rows b.root.fn n (.halted v) →
    ∀ w, Poison.Below v w → ∃ x, v = .word x ∧ w = .word x ∧
      Reduced.satisfies (some (.word x)) b.root.post

def Verified (g : Graph) (b : Body) : Prop :=
  (∃ r, g.lookup b.index = some r ∧ r.implementation = b.implementation) ∧ Defined b

variable {g : Graph} {b : Body}

theorem verified (ok : b.check g = true) : Verified g b := by
  obtain ⟨matchBody, checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨key, post⟩ := Bool.and_eq_true_iff.mp matchBody
  obtain ⟨r, found, eq⟩ := (Option.any_eq_true _ _).mp key
  refine ⟨⟨r, found, beq_iff_eq.mp eq⟩, ?_⟩
  intro n v path w refines
  have h : Reduced.satisfies (some v) b.root.post :=
    Reduced.prefixes checked b.root n List.mem_cons_self _ path
  obtain ⟨bound, he⟩ := Option.isSome_iff_exists.mp post
  rw [he] at h
  obtain ⟨x, eq, fits⟩ := h
  cases eq
  refine ⟨x, rfl, refines.word, ?_⟩
  rw [he]
  exact ⟨x, rfl, fits⟩

/-- One common result guarantee must cover every slot, including permitted
replacements. The caller's projected site fixes the ABI and target set. -/
structure Group (g : Graph) where
  caller : Nat
  abi : Nat
  slots : Table
  bodies : List {a : Body // Verified g a}

def Group.lookup (q : Group g) (j : Nat) :=
  (q.bodies.find? (fun a => a.val.index == j)).map Subtype.val

def Group.matchesSite (q : Group g) : Site → Bool
  | .unknown .. => false
  | .known abi t => abi == q.abi && t.initial == q.slots.initial &&
      t.updates == q.slots.updates && t.targets == q.slots.targets

def Group.check (q : Group g) : Bool :=
  (g.lookup q.caller).any (fun r => r.sites.any q.matchesSite) &&
    q.slots.check && q.slots.targets.all fun j =>
      (q.lookup j).isSome && (g.lookup j).any (fun r => r.abi == q.abi)

def Supplies (q : Group g) : Prop :=
  (∃ r, g.lookup q.caller = some r ∧ Site.known q.abi q.slots ∈ r.sites) ∧
  q.slots.check = true ∧ ∀ j ∈ q.slots.targets, ∃ a,
    q.lookup j = some a ∧ a.index = j ∧
    (∃ r, g.lookup j = some r ∧ r.abi = q.abi) ∧ Verified g a

variable {q : Group g}

theorem supplies (ok : q.check = true) : Supplies q := by
  obtain ⟨site, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨member, slots⟩ := Bool.and_eq_true_iff.mp site
  refine ⟨?_, slots, ?_⟩
  · obtain ⟨r, found, anySite⟩ := (Option.any_eq_true _ _).mp member
    obtain ⟨s, mem, eq⟩ := List.any_eq_true.mp anySite
    refine ⟨r, found, ?_⟩
    cases s with
    | unknown => contradiction
    | known abi t =>
      obtain ⟨i, u, ts⟩ := t
      simp [Group.matchesSite] at eq
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := eq
      exact mem
  · intro j mem
    obtain ⟨present, abi⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all j mem)
    obtain ⟨r, row, eq⟩ := (Option.any_eq_true _ _).mp abi
    unfold Group.lookup at present
    cases found : q.bodies.find? (fun a => a.val.index == j) with
    | none => simp [found] at present
    | some a =>
      refine ⟨a.val, by simp [Group.lookup, found], ?_, ⟨r, row, beq_iff_eq.mp eq⟩, a.property⟩
      exact beq_iff_eq.mp (List.find?_some (p := fun a : {b : Body // Verified g b} =>
        a.val.index == j) found)

theorem selected {P : Platform} {M : MachineSemantics P} {init : MachineState P}
    (ok : Supplies q) {read owns} (bound : Binding M init q.slots read owns)
    {actual : MachineState P → Option Nat}
    (dispatch : ∀ s j, Reachable M init s → actual s = some j →
      ∃ i, i < q.slots.initial.length ∧ read s i = j) :
    ∀ s j, Reachable M init s → actual s = some j →
      ∃ a, q.lookup j = some a ∧ a.index = j ∧ Defined a := by
  intro s j reached hit
  obtain ⟨a, found, eq, _, _, result⟩ :=
    ok.2.2 j (included ok.2.1 bound dispatch s j reached hit)
  exact ⟨a, found, eq, result⟩

/-- Keep the hardware dispatch contract, and preserve each reached branch
decision when unknown registers are refined at the selector. -/
def Stable (fn : Fn) (rows : Reduced.Table) (imports : Reduced.Imports := Reduced.noImports) : Prop :=
  Reduced.Certified fn rows imports ∧ ∀ n f, Reduced.Execution rows imports fn n (.running f) →
    f.block.body = [] → ∀ rt, Poison.StateBelow f.rt rt →
      match f.block.term with
      | .cbr v .. => ∃ x, evalVal f.rt 1 v = some x ∧ evalVal rt 1 v = some x
      | .switch v .. => ∃ x, evalVal f.rt 64 v = some x ∧ evalVal rt 64 v = some x
      | _ => True

private theorem ofCertified {fn : Fn} {rows : Reduced.Table} {imports : Reduced.Imports}
    (proof : Reduced.Certified fn rows imports) : Stable fn rows imports := by
  refine ⟨proof, ?_⟩
  intro n f run empty rt refinement
  have safe := proof.2 n _ run empty
  cases term : f.block.term <;> try trivial
  all_goals
    rw [term] at safe
    obtain ⟨x, hx⟩ := safe
    exact ⟨x, hx, Poison.evalVal_below refinement hx⟩

theorem stable {root : Reduced.Row} {rest : Reduced.Table}
    (checked : (root.selectors && Reduced.checkTable (root :: rest)) = true) :
    Stable root.fn (root :: rest) :=
  ofCertified (Reduced.compose checked)

/-- Each indirect SSA register gets its own result interface. -/
structure Route (g : Graph) where
  register : String
  group : Group g
  proof : Supplies group

def port := "#indirect.result"

def portFor (register : String) := port ++ "." ++ register

def linkStmt (routes : List (Route g)) (st : Stmt) : Stmt :=
  match st.body with
  | .call c =>
    match c.callee with
    | .indirect (.reg n) =>
      if routes.any (·.register == n) then
        { st with body := .call { c with callee := .fn (portFor n) } }
      else st
    | _ => st
  | _ => st

def link (routes : List (Route g)) (fn : Fn) : Fn :=
  { fn with blocks := fn.blocks.map fun b => { b with body := b.body.map (linkStmt routes) } }

/-- This row declares a result range for lookup. Only imported executions
can supply a return, and each must come from a checked implementation. -/
def interface (route : Route g) : Reduced.Row where
  fn := { name := portFor route.register, params := [], ret := .i 64,
          blocks := [⟨"entry", [], .unreachable⟩] }
  rank := 0
  post := match route.group.bodies with
    | [] => none
    | b :: bs => bs.foldl (fun acc a => Reduced.joinValues acc a.val.root.post) b.val.root.post
  cuts := []
  selectors := false

def program (routes : List (Route g)) (fn : Fn) (cuts : Reduced.Cert) : Reduced.Table :=
  ⟨link routes fn, cuts, 0, none, true⟩ :: routes.map interface

/-- Repeated calls can independently select any target and return the
actual value from any successful execution of its emitted body. -/
def replies (routes : List (Route g)) : Reduced.Imports := fun name ret v =>
  ∃ route ∈ routes, name = portFor route.register ∧
    ∃ j ∈ route.group.slots.targets, ∃ a, route.group.lookup j = some a ∧ ret = a.root.fn.ret ∧
      ∃ m, Reduced.Prefix a.rows a.root.fn m (.halted v)

/-- Count a separately verified call as one transition at the interface.
The callee's runtime and termination remain outside the selector claim. -/
theorem accepts {routes : List (Route g)} {route : Route g} (mem : route ∈ routes)
    {rows fn n f resolve k j a m v res}
    (run : Reduced.Execution rows (replies routes) fn n (.running f))
    (step : next resolve f = .vis (.call (portFor route.register)) k)
    (target : j ∈ route.group.slots.targets) (found : route.group.lookup j = some a)
    (child : Reduced.Prefix a.rows a.root.fn m (.halted v))
    (fit : Reduced.answer a.root.fn.ret f v = some res) :
    Reduced.Execution rows (replies routes) fn (n + 1) (k res) :=
  .imported run step ⟨route, mem, rfl, j, target, a, found, rfl, m, child⟩ fit

def Route.check (rows : Reduced.Table) (route : Route g) : Bool :=
  (Reduced.target rows (portFor route.register)).any fun row =>
    row.post.any fun bound => route.group.slots.targets.all fun j =>
      (route.group.lookup j).any fun a => Reduced.covers a.root.post bound

theorem implements {routes : List (Route g)} {rows : Reduced.Table}
    (ok : routes.all (Route.check rows) = true) : Reduced.Implements rows (replies routes) := by
  rintro _ _ v ⟨route, mem, rfl, j, target, a, found, -, m, child⟩
  obtain ⟨row, lookup, check⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp ok route mem)
  obtain ⟨bound, post, all⟩ := (Option.any_eq_true _ _).mp check
  have cover := List.all_eq_true.mp all j target
  rw [found] at cover
  change Reduced.covers a.root.post bound = true at cover
  obtain ⟨b, hit, _, _, _, result⟩ := route.proof.2.2 j target
  obtain rfl := Option.some.inj (found.symm.trans hit)
  obtain ⟨x, rfl, _, fits⟩ := result m v child v (.refl _)
  refine ⟨row, lookup, ?_⟩
  rw [post]
  exact Reduced.covers_sound cover fits

def Linked (routes : List (Route g)) (fn : Fn) (cuts : Reduced.Cert) : Prop :=
  Stable (link routes fn) (program routes fn cuts) (replies routes) ∧
    Reduced.Implements (program routes fn cuts) (replies routes)

def checkLinked (routes : List (Route g)) (fn : Fn) (cuts : Reduced.Cert) : Bool :=
  let fresh := fun name => name != port && !routes.any (fun r => portFor r.register == name)
  let rows := program routes fn cuts
  fresh fn.name && fn.blocks.all (fun b => b.body.all fun s =>
    match s.body with
    | .call { callee := .fn name, .. } => fresh name
    | _ => true) && routes.all (Route.check rows) && Reduced.checkTable rows

theorem linked {routes : List (Route g)} {fn : Fn} {cuts : Reduced.Cert}
    (ok : checkLinked routes fn cuts = true) : Linked routes fn cuts := by
  obtain ⟨valid, checked⟩ := Bool.and_eq_true_iff.mp ok
  have impl := implements (Bool.and_eq_true_iff.mp valid).2
  let root : Reduced.Row := ⟨link routes fn, cuts, 0, none, true⟩
  exact ⟨ofCertified (Reduced.composeWith (root := root) (rest := routes.map interface)
    (Bool.and_eq_true_iff.mpr ⟨rfl, checked⟩) impl), impl⟩

end Solver.CallGraph.Returns
