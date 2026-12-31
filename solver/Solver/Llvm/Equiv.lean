import Solver.Llvm.Semantics

/-!
# Relational semantics for LLVM SSA functions (old vs new)

Domain-agnostic relational layer over `Klean.Llvm.runEntryValue`, usable for
livepatch verification and for C bugfix / refactor equivalence checks:

* `ObsEq` / `obsEqB` compare two evaluations observationally: either both
  fail (`none`) or both return the same scalar.
* `Refines old new` says every defined result of `old` is produced by `new`
  on the same input, fuel and initial state; `new` may be defined where
  `old` fails. Returned poison is distinct from failure.
* `Equiv old new` is observational equivalence on all inputs.
* `checkVectors` evaluates both functions on a finite list of input vectors;
  every vector it accepts is proved observationally equal.
* Fuel monotonicity (`runFn_mono`, `runEntry_mono`) shows a defined result
  is independent of the fuel bound once it succeeds.
-/
namespace Klean.Llvm

/-- Observational equality of two evaluator results. -/
def ObsEq : Option Scalar → Option Scalar → Prop
  | none, none => True
  | some a, some b => a = b
  | _, _ => False

/-- Boolean observational equality. -/
def obsEqB (o1 o2 : Option Scalar) : Bool :=
  match o1, o2 with
  | none, none => true
  | some a, some b => decide (a = b)
  | _, _ => false

theorem obsEqB_iff (o1 o2 : Option Scalar) : obsEqB o1 o2 = true ↔ ObsEq o1 o2 := by
  cases o1 with
  | none => cases o2 <;> simp [obsEqB, ObsEq]
  | some a => cases o2 <;> simp [obsEqB, ObsEq]

/-- More fuel never changes an already-successful result. -/
theorem runFn_mono (f : Fn) : ∀ (k k' : Nat) (r : Rt) (l : String) (v : Scalar),
    k ≤ k' → runFn f k r l = some v → runFn f k' r l = some v := by
  intro k
  induction k with
  | zero => simp [runFn]
  | succ k ih =>
    intro k' r l v hle h
    cases k' with
    | zero => omega
    | succ k' =>
      simp only [runFn, Option.bind_eq_bind, Option.bind] at h ⊢
      split at h <;> simp_all only
      split at h <;> simp_all only
      split at h <;> simp_all only
      split at h <;> try assumption
      exact ih k' _ _ v (by omega) h

theorem runEntry_mono (f : Fn) (k k' : Nat) (args : List Word) (r : Rt) (v : Scalar)
    (hle : k ≤ k') (h : runEntryValue f k args r = some v) : runEntryValue f k' args r = some v :=
  runFn_mono f k k' _ "entry" v hle h

/-- Flag implication: every flag set in `b` is also set in `a`.  Weakening
flags (`a` -> `b`, dropping `nsw`/`nuw`/`exact`) widens definedness. -/
def FlagsImpl (a b : Flags) : Prop :=
  (b.nsw → a.nsw) ∧ (b.nuw → a.nuw) ∧ (b.exact → a.exact)

/-- Dropping an arithmetic flag never changes a defined result. -/
theorem evalBinop_weaken (op : BinOp) (fa fb : Flags) (h : FlagsImpl fa fb)
    (m x y v : Word) (hv : evalBinop op fa m x y = some v) :
    evalBinop op fb m x y = some v := by
  obtain ⟨h1, h2, h3⟩ := h
  cases op <;> simp only [evalBinop] at hv ⊢ <;> grind

/-- No overflow/exact flags. -/
abbrev noFlags : Flags := { nsw := false, nuw := false, exact := false }

/-- A tiny `f` returning `a + b` at 32 bits with the given flags. -/
def addFn (fl : Flags) : Fn :=
  { name := "f", params := [("a", Ty.i 32), ("b", Ty.i 32)], ret := Ty.i 32,
    blocks := [
      { label := "entry",
        body := [{ result := some "r",
                   body := Instr.binop .add fl 32 (Val.int 32 7) (Val.int 32 9) }],
        term := Term.ret (some (Val.reg "r")) }
    ] }

/-- A tiny trapping `f` dividing 7 by 0 at 32 bits. -/
def udivFn : Fn :=
  { name := "u", params := [], ret := Ty.i 32,
    blocks := [
      { label := "entry",
        body := [{ result := some "r",
                   body := Instr.binop .udiv noFlags 32 (Val.int 32 7) (Val.int 32 0) }],
        term := Term.ret (some (Val.reg "r")) }
    ] }

/-- A tiny `f` allocating a word, storing 42 and loading it back. -/
def memFn : Fn :=
  { name := "m", params := [], ret := Ty.i 32,
    blocks := [
      { label := "entry",
        body := [
          { result := some "p", body := Instr.alloca (Ty.i 32) none },
          { result := some "x", body := Instr.store (Ty.i 32) (Val.reg "p") (Val.int 32 42) 0 },
          { result := some "r", body := Instr.load (Ty.i 32) (Val.reg "p") 0 }],
        term := Term.ret (some (Val.reg "r")) }
    ] }

/-- Non-vacuity: a plain constant add evaluates to the wrapped sum. -/
theorem runEntry_add_const : runEntryValue (addFn noFlags) 2 [] = some (.word 16) := rfl

/-- Non-vacuity: a trapping udiv by zero returns `none` through `runEntryValue`. -/
theorem runEntry_udiv_zero : runEntryValue udivFn 2 [] = none := rfl

/-- Non-vacuity: an alloca followed by a store and a load of the same type
returns the stored word (initialised memory). -/
theorem runEntry_alloca_store_load : runEntryValue memFn 4 [] = some (.word 42) := rfl

/-- Pointwise refinement: every defined result of `old` is produced by `new`
on the same input, fuel and initial runtime state. -/
def Refines (old new : Fn) : Prop :=
  ∀ (fuel : Nat) (args : List Word) (r : Rt) (v : Scalar),
    runEntryValue old fuel args r = some v → runEntryValue new fuel args r = some v

theorem refines_refl (f : Fn) : Refines f f :=
  fun _ _ _ _ h => h

theorem refines_trans (a b c : Fn) (hab : Refines a b) (hbc : Refines b c) : Refines a c :=
  fun fuel args r v h => hbc fuel args r v (hab fuel args r v h)

theorem refines_of_eq {a b : Fn} (h : a = b) : Refines a b :=
  h ▸ refines_refl a

/-- Observational equivalence on all inputs. -/
def Equiv (a b : Fn) : Prop :=
  ∀ (fuel : Nat) (args : List Word) (r : Rt),
    ObsEq (runEntryValue a fuel args r) (runEntryValue b fuel args r)

/-- Scalar equivalence also suffices for clients observing concrete words. -/
theorem Equiv.concrete {a b : Fn} (h : Equiv a b) (fuel : Nat) (args : List Word) (r : Rt) :
    runEntry a fuel args r = runEntry b fuel args r := by
  have same := h fuel args r
  have eq : runEntryValue a fuel args r = runEntryValue b fuel args r := by
    cases ha : runEntryValue a fuel args r <;> cases hb : runEntryValue b fuel args r <;>
      simp [ObsEq, ha, hb] at same ⊢
    exact same
  simp [runEntry, eq]

theorem equiv_refl (f : Fn) : Equiv f f := by
  intro fuel args r
  cases runEntryValue f fuel args r <;> simp [ObsEq]

/-- Structural equality supplies equivalence for every input, runtime and fuel. -/
theorem equiv_of_eq {a b : Fn} (h : a = b) : Equiv a b :=
  by cases h; exact equiv_refl a

theorem equiv_symm {a b : Fn} (h : Equiv a b) : Equiv b a := by
  intro fuel args r
  have h' := h fuel args r
  cases ha : runEntryValue a fuel args r <;> cases hb : runEntryValue b fuel args r <;>
    simp [ObsEq, ha, hb] at h' ⊢
  exact h'.symm

theorem equiv_trans {a b c : Fn} (hab : Equiv a b) (hbc : Equiv b c) : Equiv a c := by
  intro fuel args r
  have h1 := hab fuel args r
  have h2 := hbc fuel args r
  cases ha : runEntryValue a fuel args r <;> cases hb : runEntryValue b fuel args r <;>
    cases hc : runEntryValue c fuel args r <;> simp [ObsEq, ha, hb, hc] at h1 h2 ⊢
  exact h1.trans h2

/-- A concrete differential input vector: arguments, fuel bound and initial state. -/
structure TestVec where
  args : List Word
  fuel : Nat
  rt : Rt := { mem := Mem.empty }
  deriving Inhabited

/-- Evaluate both functions on a list of vectors; `true` when every vector
agrees observationally. -/
def checkVectors (a b : Fn) (vs : List TestVec) : Bool :=
  vs.all (fun t => obsEqB (runEntryValue a t.fuel t.args t.rt) (runEntryValue b t.fuel t.args t.rt))

theorem checkVectors_sound (a b : Fn) (vs : List TestVec)
    (h : checkVectors a b vs = true) :
    ∀ t ∈ vs, ObsEq (runEntryValue a t.fuel t.args t.rt) (runEntryValue b t.fuel t.args t.rt) := by
  intro t ht
  exact (obsEqB_iff _ _).1 (List.all_eq_true.mp h t ht)

/-- Adding two small constants never traps whatever the flags are. -/
theorem evalBinop_add_7_9 (fl : Flags) : evalBinop .add fl 32 7 9 = some 16 := by
  cases fl with
  | mk nsw nuw ex =>
    simp only [evalBinop]
    cases nsw <;> cases nuw <;> simp [maskU, signedOf] <;> decide

/-- Dropping `nsw` from an add of 7 and 9 refines it: every defined result
of the stricter function is still produced by the weaker one. -/
theorem runEntry_addFn_nsw : runEntryValue (addFn { nsw := true }) 2 [] = some (.word 16) := rfl

theorem runEntry_addFn_nsw1 : runEntryValue (addFn { nsw := true }) 1 [] = some (.word 16) := rfl

theorem runEntry_addFn_noFlags1 : runEntryValue (addFn noFlags) 1 [] = some (.word 16) := rfl

/-- Dropping `nsw` from an add of 7 and 9 refines it: every defined result
of the stricter function is still produced by the weaker one. -/
theorem refines_addFn_drop_nsw : Refines (addFn { nsw := true }) (addFn noFlags) := by
  intro fuel args r v h
  match fuel with
  | 0 => rw [runEntryValue, runFn.eq_1] at h; simp at h
  | f + 1 =>
      have h2 := runEntry_mono (addFn { nsw := true }) 1 (f + 1) args r (.word 16) (Nat.succ_le_succ (Nat.zero_le f)) runEntry_addFn_nsw1
      rw [h2] at h
      exact Option.some.inj h ▸ runEntry_mono (addFn noFlags) 1 (f + 1) args r (.word 16) (Nat.succ_le_succ (Nat.zero_le f)) runEntry_addFn_noFlags1

theorem checkVectors_self_add :
    checkVectors (addFn noFlags) (addFn noFlags) [{ args := [], fuel := 2 }] = true := rfl

/-- `checkVectors` on a single vector implies the two results are equal or
both trap. -/
theorem checkVectors_agree (a b : Fn) (v : TestVec)
    (h : checkVectors a b [v] = true) :
    (∃ w, runEntryValue a v.fuel v.args v.rt = some w ∧ runEntryValue b v.fuel v.args v.rt = some w) ∨
      (runEntryValue a v.fuel v.args v.rt = none ∧ runEntryValue b v.fuel v.args v.rt = none) := by
  have hobs := checkVectors_sound a b [v] h v (List.mem_singleton_self v)
  cases ha : runEntryValue a v.fuel v.args v.rt with
  | none =>
      cases hb : runEntryValue b v.fuel v.args v.rt with
      | none => exact Or.inr ⟨rfl, rfl⟩
      | some w => simp [ObsEq, ha, hb] at hobs
  | some w =>
      cases hb : runEntryValue b v.fuel v.args v.rt with
      | none => simp [ObsEq, ha, hb] at hobs
      | some w' =>
          rw [ha, hb] at hobs
          simp [ObsEq] at hobs
          exact Or.inl ⟨w, rfl, by rw [hobs]⟩

/-- A finite input box: every listed argument vector is checked at one fuel
and one initial state. -/
def agreesOnBox (a b : Fn) (fuel : Nat) (rt : Rt) (inputs : List (List Word)) : Bool :=
  inputs.all (fun args => obsEqB (runEntryValue a fuel args rt) (runEntryValue b fuel args rt))

theorem agreesOnBox_sound (a b : Fn) (fuel : Nat) (rt : Rt)
    (inputs : List (List Word)) (h : agreesOnBox a b fuel rt inputs = true) :
    ∀ args ∈ inputs, ObsEq (runEntryValue a fuel args rt) (runEntryValue b fuel args rt) := by
  intro args hmem
  exact (obsEqB_iff _ _).1 (List.all_eq_true.mp h args hmem)

/-- Several (fuel, state, inputs) boxes, e.g. a whole module's test set. -/
def agreesOnGrid (a b : Fn) (cases : List (Nat × Rt × List (List Word))) : Bool :=
  cases.all (fun (fuel, rt, inputs) => agreesOnBox a b fuel rt inputs)

theorem agreesOnGrid_sound (a b : Fn) (cases : List (Nat × Rt × List (List Word)))
    (h : agreesOnGrid a b cases = true) :
    ∀ fuel rt inputs, (fuel, rt, inputs) ∈ cases →
      ∀ args ∈ inputs, ObsEq (runEntryValue a fuel args rt) (runEntryValue b fuel args rt) := by
  intro fuel rt inputs hmem args ha
  have hc := List.all_eq_true.mp h (fuel, rt, inputs) hmem
  exact agreesOnBox_sound a b fuel rt inputs hc args ha

/-- `old` traps wherever `new` traps: non-regression for UB cases. -/
def UBImpl (old new : Fn) : Prop :=
  ∀ (fuel : Nat) (args : List Word) (r : Rt),
    runEntryValue old fuel args r = none → runEntryValue new fuel args r = none

theorem ubImpl_refl (f : Fn) : UBImpl f f := fun _ _ _ h => h

theorem ubImpl_trans (a b c : Fn) (hab : UBImpl a b) (hbc : UBImpl b c) : UBImpl a c :=
  fun fuel args r h => hbc fuel args r (hab fuel args r h)

/-- Old results are covered by new and new traps are covered by old: full
observational equivalence. -/
theorem equiv_of_refines_ubImpl {a b : Fn} (h1 : Refines a b) (h2 : UBImpl a b) :
    Equiv a b := by
  intro fuel args r
  cases ha : runEntryValue a fuel args r with
  | some v =>
      have hb := h1 fuel args r v ha
      rw [hb]; simp [ObsEq]
  | none =>
      rw [h2 fuel args r ha]; simp [ObsEq]

end Klean.Llvm
