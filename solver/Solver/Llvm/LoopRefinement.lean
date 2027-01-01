import Solver.Llvm.Loop

/-!
Relational loop rule for private LLVM executions, for refactors, patches and
loop transformations whose trip count is an input. `Refines` in `Equiv`
compares both evaluators at one block budget, so it cannot relate functions
that visit different numbers of blocks. Here budgets are independent.

The proof is driven by a successful replay of the old function. Between
related cut points the old side takes at least one block edge and the new side
any number, including none. Each step therefore consumes old budget and no
measure is needed: termination of the old replay gives termination of the new
one. Nothing is required where the old function fails. Shared accesses and
external calls are not covered.
-/
namespace Klean.Llvm.Loop
open Effect

variable {f g h : Fn} {a b a' b' : String} {x y x' y' : Rt}
  {post : Frame → Scalar → Frame → Scalar → Prop}

/-- The replay from this block succeeds within some budget. -/
def Defined (f : Fn) (label : String) (r : Rt) : Prop :=
  Returns f label r fun _ _ => True

theorem Defined.of_run {fuel : Nat} {frame : Frame} {v : Scalar}
    (run : runLocalFrame f fuel x a = some (frame, v)) : Defined f a x :=
  ⟨fuel, frame, v, run, trivial⟩

/-- A block edge strictly consumes the budget of a successful replay. -/
theorem Reaches.run_lt (path : Reaches f a x a' x') {fuel : Nat} {res : Frame × Scalar}
    (run : runLocalFrame f fuel x a = some res) :
    ∃ less < fuel, runLocalFrame f less x' a' = some res := by
  induction path generalizing fuel with
  | edge h =>
    cases fuel with
    | zero => contradiction
    | succ n => exact ⟨n, by omega, by simpa [run_succ, h] using run⟩
  | step h _ ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      obtain ⟨m, less, tail⟩ := ih (by simpa [run_succ, h] using run)
      exact ⟨m, by omega, tail⟩

/-- Zero or more block edges: the new side may wait for the old one. -/
def Follows (f : Fn) (a : String) (x : Rt) (b : String) (y : Rt) : Prop :=
  (b = a ∧ y = x) ∨ Reaches f a x b y

theorem Returns.follows (path : Follows f a x b y) {post : Frame → Scalar → Prop}
    (tail : Returns f b y post) : Returns f a x post := by
  rcases path with ⟨rfl, rfl⟩ | path
  · exact tail
  · exact .reaches path tail

/-- The relational loop rule. From related cut points on which the old side is
defined, either both sides return in related states, or the old side reaches a
further cut point that the new side can follow. -/
theorem Returns.simulation (Inv : String → Rt → String → Rt → Prop)
    (step : ∀ a x b y, Inv a x b y → Defined f a x →
      (∃ frame v, Returns f a x (fun frame' v' => frame' = frame ∧ v' = v) ∧
        Returns g b y (post frame v)) ∨
      ∃ a' x' b' y', Reaches f a x a' x' ∧ Follows g b y b' y' ∧ Inv a' x' b' y')
    (related : Inv a x b y) {fuel : Nat} {frame : Frame} {v : Scalar}
    (run : runLocalFrame f fuel x a = some (frame, v)) :
    Returns g b y (post frame v) := by
  induction fuel using Nat.strongRecOn generalizing a x b y with
  | ind fuel ih =>
    rcases step a x b y related (.of_run run) with
      ⟨frame', v', old, new⟩ | ⟨a', x', b', y', path, follow, next⟩
    · obtain ⟨rfl, rfl⟩ := old.sound run
      exact new
    · obtain ⟨less, lt, tail⟩ := path.run_lt run
      exact .follows follow (ih less lt next tail)

/-- LLVM value refinement: poison may be replaced by any value. -/
def Covers (old new : Scalar) : Prop := old = .poison ∨ new = old

theorem Covers.refl (v : Scalar) : Covers v v := .inr rfl

theorem Covers.trans {u v w : Scalar} (first : Covers u v) (second : Covers v w) :
    Covers u w := by
  rcases first with rfl | rfl
  · exact .inl rfl
  · exact second

/-- Every value that a private replay of `old` returns is covered by a value
that `new` returns on the same arguments and initial state. The two budgets
are unrelated. Final private memory is not observed. -/
def LocallyRefines (old new : Fn) : Prop :=
  ∀ fuel args r frame v,
    runLocalFrame old fuel (entryState old args r) "entry" = some (frame, v) →
    Returns new "entry" (entryState new args r) fun _ w => Covers v w

theorem LocallyRefines.refl (f : Fn) : LocallyRefines f f :=
  fun fuel _ _ frame v run => ⟨fuel, frame, v, run, .refl v⟩

theorem LocallyRefines.trans (first : LocallyRefines f g) (second : LocallyRefines g h) :
    LocallyRefines f h := by
  intro fuel args r frame v run
  obtain ⟨n, mid, w, ran, covers⟩ := first fuel args r frame v run
  obtain ⟨m, last, u, done, more⟩ := second n args r mid w ran
  exact ⟨m, last, u, done, covers.trans more⟩

/-- Refinement of whole functions from a relational invariant over cut points,
established at entry for every argument list and initial state. -/
theorem LocallyRefines.simulation
    (Inv : List Word → Rt → String → Rt → String → Rt → Prop)
    (entry : ∀ args r, Inv args r "entry" (entryState f args r) "entry" (entryState g args r))
    (step : ∀ args r a x b y, Inv args r a x b y → Defined f a x →
      (∃ frame v, Returns f a x (fun frame' v' => frame' = frame ∧ v' = v) ∧
        Returns g b y fun _ w => Covers v w) ∨
      ∃ a' x' b' y', Reaches f a x a' x' ∧ Follows g b y b' y' ∧ Inv args r a' x' b' y') :
    LocallyRefines f g := by
  intro fuel args r frame v run
  exact Returns.simulation (g := g) (post := fun _ v _ w => Covers v w) (Inv args r)
    (step args r) (entry args r) run

/-- The refined function produces the result in the reference evaluator. -/
theorem LocallyRefines.entry_value (refines : LocallyRefines f g)
    {fuel : Nat} {args : List Word} {r : Rt} {frame : Frame} {v : Scalar}
    (run : runLocalFrame f fuel (entryState f args r) "entry" = some (frame, v)) :
    ∃ n w, runEntryValue g n args r = some w ∧ Covers v w := by
  obtain ⟨n, _, w, value, covers⟩ := (refines fuel args r frame v run).entry_value
  exact ⟨n, w, value, covers⟩

end Klean.Llvm.Loop
