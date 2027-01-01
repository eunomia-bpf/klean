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
def Stable (fn : Fn) (rows : Reduced.Table) : Prop :=
  Reduced.Certified fn rows ∧ ∀ n f, Reduced.Prefix rows fn n (.running f) →
    f.block.body = [] → ∀ rt, Poison.StateBelow f.rt rt →
      match f.block.term with
      | .cbr v .. => ∃ x, evalVal f.rt 1 v = some x ∧ evalVal rt 1 v = some x
      | .switch v .. => ∃ x, evalVal f.rt 64 v = some x ∧ evalVal rt 64 v = some x
      | _ => True

theorem stable {root : Reduced.Row} {rest : Reduced.Table}
    (checked : (root.selectors && Reduced.checkTable (root :: rest)) = true) :
    Stable root.fn (root :: rest) := by
  have proof := Reduced.compose checked
  refine ⟨proof, ?_⟩
  intro n f run empty rt refinement
  have safe := proof.2 n _ run empty
  cases term : f.block.term <;> try trivial
  all_goals
    rw [term] at safe
    obtain ⟨x, hx⟩ := safe
    exact ⟨x, hx, Poison.evalVal_below refinement hx⟩

/-- Symbolic imports for indirect SSA registers. The common interface accepts
every word. A concrete callee has to produce the very same response. -/
structure Route (g : Graph) where
  register : String
  group : Group g
  proof : Supplies group

def port := "#indirect.result"

def linkStmt (routes : List (Route g)) (st : Stmt) : Stmt :=
  match st.body with
  | .call c =>
    match c.callee with
    | .indirect (.reg n) =>
      if routes.any (·.register == n) then
        { st with body := .call { c with callee := .fn port } }
      else st
    | _ => st
  | _ => st

def link (routes : List (Route g)) (fn : Fn) : Fn :=
  { fn with blocks := fn.blocks.map fun b => { b with body := b.body.map (linkStmt routes) } }

def interface : Reduced.Row where
  fn := { name := port, params := [("x", .i 64)], ret := .i 64,
          blocks := [⟨"entry", [], .ret (some (.reg "x"))⟩] }
  rank := 0
  post := some none
  cuts := []
  selectors := false

def program (routes : List (Route g)) (fn : Fn) (cuts : Reduced.Cert) : Reduced.Table :=
  [⟨link routes fn, cuts, 0, none, true⟩, interface]

private theorem anyWord (rows : Reduced.Table) (x : Word) :
    Reduced.Prefix rows interface.fn 1 (.halted (.word x)) := by
  let r : Rt := { mem := Mem.empty }
  let f : Frame := ⟨interface.fn, ⟨"entry", [], .ret (some (.reg "x"))⟩,
                    entryState interface.fn [x] r⟩
  apply Reduced.Prefix.ret (f := f) (resolve := fun _ _ _ => none)
  · exact .start ⟨[x], r, rfl, by simp [enter, f, interface]⟩
  · rfl

/-- Prefix inclusion at a call boundary. The simulated step counts the
interface return, not the time spent in the callee. No termination claim
is needed. Repeated visits may independently choose different slots. -/
def Accepts (fn : Fn) (rows : Reduced.Table) (q : Group g) : Prop :=
  ∀ n f resolve k, Reduced.Prefix rows fn n (.running f) →
    next resolve f = .vis (.call port) k →
    ∀ j ∈ q.slots.targets, ∀ a, q.lookup j = some a →
      ∀ m v, Reduced.Prefix a.rows a.root.fn m (.halted v) →
        Reduced.Prefix rows fn (n + 1 + 1) (k (Reduced.response v))

def Linked (routes : List (Route g)) (fn : Fn) (cuts : Reduced.Cert) : Prop :=
  Stable (link routes fn) (program routes fn cuts) ∧
    ∀ route ∈ routes, Accepts (link routes fn) (program routes fn cuts) route.group

def checkLinked (routes : List (Route g)) (fn : Fn) (cuts : Reduced.Cert) : Bool :=
  fn.name != port && fn.blocks.all (fun b => b.body.all fun s =>
    match s.body with
    | .call { callee := .fn name, .. } => name != port
    | _ => true) && Reduced.checkTable (program routes fn cuts)

theorem linked {routes : List (Route g)} {fn : Fn} {cuts : Reduced.Cert}
    (ok : checkLinked routes fn cuts = true) : Linked routes fn cuts := by
  obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp ok
  have ne := bne_iff_ne.mp (Bool.and_eq_true_iff.mp fresh).1
  let root : Reduced.Row := ⟨link routes fn, cuts, 0, none, true⟩
  refine ⟨stable (root := root) (rest := [interface]) (Bool.and_eq_true_iff.mpr ⟨rfl, checked⟩), ?_⟩
  intro route _ n f resolve k run step j mem a found m v child
  obtain ⟨b, hit, _, _, _, result⟩ := route.proof.2.2 j mem
  have same := Option.some.inj (found.symm.trans hit)
  subst b
  obtain ⟨x, rfl, _⟩ := result m v child v (.refl _)
  have bound : Reduced.target (program routes fn cuts) port = some interface := by
    simp [Reduced.target, program, link, ne, interface]
  exact Reduced.Prefix.call run step bound (anyWord _ x)

end Solver.CallGraph.Returns
