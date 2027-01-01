import Solver.Lifecycle.Reception
import Solver.Llvm.Semantics
import Solver.Core
import Solver.Lifecycle.Readback
import Solver.Lifecycle.Snapshot
import Solver.Lifecycle.Cutover
import Solver.Flow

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
flags (`a` -> `b`, dropping `nsw`/`nuw`/`exact`/`disjoint`) widens definedness. -/
def FlagsImpl (a b : Flags) : Prop :=
  (b.nsw → a.nsw) ∧ (b.nuw → a.nuw) ∧ (b.exact → a.exact) ∧ (b.disjoint → a.disjoint)

/-- Dropping an arithmetic flag never changes a defined result. -/
theorem evalBinop_weaken (op : BinOp) (fa fb : Flags) (h : FlagsImpl fa fb)
    (m x y v : Word) (hv : evalBinop op fa m x y = some v) :
    evalBinop op fb m x y = some v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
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
  | mk nsw nuw ex disj =>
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

open Solver.Core

/-- Block order is irrelevant to both evaluators. Compare lookup results,
including all statement operands, flags, predecessor names and terminators. -/
def blockAt (f : Fn) (lbl : String) : Option Block :=
  f.blocks.find? (fun b => b.label == lbl)

structure SameCode (a b : Fn) : Prop where
  params : a.params = b.params
  ret : a.ret = b.ret
  lookup : ∀ lbl, blockAt a lbl = blockAt b lbl

/-- It suffices to replay the finite union of label domains. A label
absent from both lists returns no block in either version. -/
theorem sameCode_of_table {a b : Fn} (params : a.params = b.params) (ret : a.ret = b.ret)
    (table : let labels := (a.blocks ++ b.blocks).map Block.label
             labels.map (blockAt a) = labels.map (blockAt b)) : SameCode a b := by
  refine ⟨params, ret, fun lbl => ?_⟩
  by_cases present : lbl ∈ (a.blocks ++ b.blocks).map Block.label
  · exact List.map_inj_left.mp table lbl present
  · have miss (f : Fn) (sub : ∀ x ∈ f.blocks, x ∈ a.blocks ++ b.blocks) :
        blockAt f lbl = none := by
      apply List.find?_eq_none.mpr
      intro x hx eq
      exact present (List.mem_map.mpr ⟨x, sub x hx, beq_iff_eq.mp eq⟩)
    rw [miss a (by simp_all), miss b (by simp_all)]

theorem SameCode.equiv {a b : Fn} (h : SameCode a b) : Equiv a b := by
  have run (k : Nat) (r : Rt) (lbl : String) : runFn a k r lbl = runFn b k r lbl := by
    induction k generalizing r lbl with
    | zero => rfl
    | succ k ih =>
      have eq := h.lookup lbl
      unfold blockAt at eq
      simp only [runFn, eq, h.ret, ih]
  intro fuel args r
  simp only [runEntryValue, entryState, h.params, run]
  exact equiv_refl b fuel args r

/-- Only operations symmetric even on poison and at signed and unsigned
overflow may exchange operands. Flags, widths and destinations stay visible. -/
def symmetricOp : BinOp → Bool
  | .add | .mul | .and | .or | .xor => true
  | _ => false

theorem symmetric_eval {op : BinOp} (ok : symmetricOp op = true)
    (fl : Flags) (w : Nat) (x y : Scalar) :
    evalBinary op fl w x y = evalBinary op fl w y x := by
  cases op <;> try contradiction
  all_goals
    cases x <;> cases y <;> try rfl
    simp only [evalBinary, deferred, evalBinop, Nat.add_comm, Int.add_comm, Nat.mul_comm, Int.mul_comm,
      Nat.and_comm, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm]

deriving instance Ord for Val

def orderedStmt (s : Stmt) : Stmt :=
  match s.body with
  | .binop op fl w x y =>
    if symmetricOp op && compare x y == .gt then
      { s with body := .binop op fl w y x }
    else s
  | _ => s

theorem ordered_apply (r : Rt) (s : Stmt) :
    applyInstr r (orderedStmt s).result (orderedStmt s).body =
    applyInstr r s.result s.body := by
  obtain ⟨name, inst⟩ := s
  cases inst <;> try rfl
  case binop op fl w x y =>
    simp only [orderedStmt]
    split
    · rename_i test
      simp only [Bool.and_eq_true] at test
      have ok := test.1
      simp only [applyInstr]
      cases evalScalar r (if w == 0 then 32 else w) x <;>
        cases evalScalar r (if w == 0 then 32 else w) y <;> try rfl
      simp only [Option.bind_eq_bind, Option.bind, symmetric_eval ok fl _ _ _]
    · rfl

def orderedBlock (b : Block) : Block := { b with body := b.body.map orderedStmt }

def orderedFn (f : Fn) : Fn := { f with blocks := f.blocks.map orderedBlock }

theorem ordered_runBlock (r : Rt) (b : Block) :
    runBlock r (orderedBlock b) = runBlock r b := by
  simp only [runBlock, orderedBlock, List.foldl_map, ordered_apply]

theorem ordered_lookup (f : Fn) (lbl : String) :
    blockAt (orderedFn f) lbl = (blockAt f lbl).map orderedBlock := by
  simp only [blockAt, orderedFn, List.find?_map, Function.comp_def, orderedBlock]

theorem ordered_run (f : Fn) (fuel : Nat) (r : Rt) (lbl : String) :
    runFn (orderedFn f) fuel r lbl = runFn f fuel r lbl := by
  induction fuel generalizing r lbl with
  | zero => rfl
  | succ k ih =>
    have lookup := ordered_lookup f lbl
    unfold blockAt at lookup
    simp only [runFn, lookup]
    cases f.blocks.find? (fun b => b.label == lbl) with
    | none => rfl
    | some b =>
      simp only [Option.map, Option.bind_eq_bind, Option.bind, ordered_runBlock, ih]
      rfl

theorem ordered_equiv {a b : Fn} (h : SameCode (orderedFn a) (orderedFn b)) : Equiv a b := by
  intro fuel args r
  have result := h.equiv fuel args r
  simp only [runEntryValue, ordered_run] at result
  exact result

/-- A context owns dispatch, version selection, and interleaved environment
steps. The version may differ across CPUs and change on any transition.
The call boundary exposes the evaluator result, including failure or fuel
exhaustion. Internal side effects and interleavings require a separate link. -/
structure CallContext (P : Platform) where
  background : MachineSemantics P
  patched : MachineState P → CpuId → Bool
  invoke : MachineState P → CpuId → Fn × Fn → TestVec → Prop
  resume : MachineState P → CpuId → Fn × Fn → Option Word → Label → MachineState P → Prop

variable {P : Platform}

def dispatch (ctx : CallContext P) (pairs : List (Fn × Fn)) (mixed : Bool) :
    MachineSemantics P where
  step s l t := ctx.background.step s l t ∨
    ∃ c pair v, pair ∈ pairs ∧ ctx.invoke s c pair v ∧
      ctx.resume s c pair (runEntry (if mixed && ctx.patched s c then pair.2 else pair.1)
        v.fuel v.args v.rt) l t

def Matched (pairs : List (Fn × Fn)) : Prop :=
  ∀ p ∈ pairs, Equiv p.1 p.2

theorem matched_cons {a b : Fn} {tail : List (Fn × Fn)}
    (h : Equiv a b) (rest : Matched tail) : Matched ((a,b) :: tail) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | ht
  · exact h
  · exact rest p ht

theorem matched_nil : Matched [] := by simp [Matched]

/-- Identity simulation preserves every label, including faults, IRQ and DMA. -/
def mixedSimulation (ctx : CallContext P) {pairs : List (Fn × Fn)} (h : Matched pairs) :
    ForwardSim (dispatch ctx pairs true) (dispatch ctx pairs false) some where
  rel := Eq
  sim s l t u he hs := by
    subst u
    refine ⟨t, Steps.single ?_, rfl⟩
    rcases hs with hb | ⟨c, pair, v, hp, hi, hr⟩
    · exact Or.inl hb
    refine Or.inr ⟨c, pair, v, hp, hi, ?_⟩
    have eq := h pair hp v.fuel v.args v.rt
    have sameVal :
        runEntryValue pair.1 v.fuel v.args v.rt = runEntryValue pair.2 v.fuel v.args v.rt := by
      cases ha : runEntryValue pair.1 v.fuel v.args v.rt <;>
        cases hb : runEntryValue pair.2 v.fuel v.args v.rt <;>
        simp [ObsEq, ha, hb] at eq ⊢
      exact eq
    have same : runEntry pair.1 v.fuel v.args v.rt = runEntry pair.2 v.fuel v.args v.rt := by
      simp [runEntry, sameVal]
    cases hv : ctx.patched s c <;> simpa [hv, same] using hr

private theorem keep_labels (tr : Trace) : mapTrace some tr = tr := by
  induction tr with
  | nil => rfl
  | cons _ _ ih => simp [mapTrace, ih]

/-- Every finite mixed-version trace has an old-only execution with the
same final state. The context may schedule different pairs on each call. -/
def ContextualRefinement (pairs : List (Fn × Fn)) : Prop :=
  ∀ {Q : Platform} (ctx : CallContext Q) {s t tr},
    Steps (dispatch ctx pairs true) s tr t → Steps (dispatch ctx pairs false) s tr t

theorem contextual_refinement {pairs : List (Fn × Fn)} (h : Matched pairs) :
    ContextualRefinement pairs := by
  intro Q ctx s t tr hs
  obtain ⟨u, hu, eq⟩ := (mixedSimulation ctx h).sound_steps hs (s₂ := s) rfl
  change t = u at eq
  subst u
  rwa [keep_labels] at hu

/-- A safety pack still needs an implementation proof for the old context.
Flow checks alone cannot supply that premise. -/
theorem mixed_contract (ctx : CallContext P) {pairs : List (Fn × Fn)}
    (refines : ContextualRefinement pairs) (start : MachineState P) (spec : Contract P)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (old : AllAssumptionsHold residual → ContractSatisfied (dispatch ctx pairs false) start spec) :
    ContractSatisfied (dispatch ctx pairs true) start spec := by
  have sat := old holds
  have reach : ∀ s, Reachable (dispatch ctx pairs true) start s →
      Reachable (dispatch ctx pairs false) start s := by
    rintro s ⟨tr, ht⟩
    exact ⟨tr, refines ctx ht⟩
  refine ⟨sat.initPre, ?_, fun s h => sat.reachPost s (reach s h),
    fun tr s ht => sat.traceOk tr s (refines ctx ht)⟩
  intro s l t hr hs
  have one := refines ctx (Steps.single hs)
  cases one with
  | step head tail =>
    cases tail
    exact sat.stepGuar s l t (reach s hr) head

/-- A suspended invocation resumes at a block and instruction index.
An instruction exposes its operands as well as its evaluator result. A
handler can therefore distinguish calls with different external effects
even when their return values agree. Terminators remain visible too. -/
inductive Observation where
  | instruction (stmt : Stmt) (result : Option Rt)
  | terminator (term : Term)

def observe (f : Fn) (label : String) (pc : Nat) (r : Rt) : Option Observation := do
  let block ← f.blocks.find? (fun b => b.label == label)
  match block.body[pc]? with
  | some stmt => return .instruction stmt (applyInstr r stmt.result stmt.body)
  | none => if pc = block.body.length then return .terminator block.term else none

/-- The context supplies the scheduler, saved continuations, external
effects and terminator semantics. It can take environment steps between
any two instructions. Version selection can change even on resumption. -/
structure InstructionContext (P : Platform) where
  background : MachineSemantics P
  patched : MachineState P → CpuId → Bool
  current : MachineState P → CpuId → Fn × Fn → String → Nat → Rt → Prop
  commit : MachineState P → CpuId → Fn × Fn → Rt → Option Observation →
    Label → MachineState P → Prop

/-- Change only the statement shown to the effect handler. In particular
the evaluator still runs the original instruction, including all flags. -/
def Observation.expose (showStmt : Stmt → Stmt) : Observation → Observation
  | .instruction stmt result => .instruction (showStmt stmt) result
  | .terminator term => .terminator term

def interleaveWith (showStmt : Stmt → Stmt) (ctx : InstructionContext P)
    (pairs : List (Fn × Fn)) (mixed : Bool) : MachineSemantics P where
  step s l t := ctx.background.step s l t ∨
    ∃ c pair block pc r, pair ∈ pairs ∧ ctx.current s c pair block pc r ∧
      ctx.commit s c pair r ((observe (if mixed && ctx.patched s c then pair.2 else pair.1)
        block pc r).map (Observation.expose showStmt)) l t

/-- Raw observations are the default. A weaker observation must be
selected explicitly, including in hardware and contract certificates. -/
abbrev interleave (ctx : InstructionContext P) := interleaveWith id ctx

def StepRefinement (showStmt : Stmt → Stmt) (pairs : List (Fn × Fn)) : Prop :=
  ∀ {Q : Platform} (ctx : InstructionContext Q) {s l t},
    (interleaveWith showStmt ctx pairs true).step s l t →
      (interleaveWith showStmt ctx pairs false).step s l t

abbrev InterleavedRefinement := StepRefinement id

def Aligned (pairs : List (Fn × Fn)) : Prop :=
  ∀ p ∈ pairs, SameCode p.1 p.2

theorem aligned_cons {a b : Fn} {tail : List (Fn × Fn)}
    (h : SameCode a b) (rest : Aligned tail) : Aligned ((a,b) :: tail) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | ht
  · exact h
  · exact rest p ht

theorem aligned_nil : Aligned [] := by simp [Aligned]

/-- Exact alignment still works for arbitrary handlers observing raw
syntax (take showStmt = id), with no arithmetic abstraction. -/
theorem aligned_steps {pairs : List (Fn × Fn)} (same : Aligned pairs) (showStmt : Stmt → Stmt) :
    StepRefinement showStmt pairs := by
  intro Q ctx s l t step
  rcases step with bg | ⟨c, pair, block, pc, r, hp, active, effect⟩
  · exact Or.inl bg
  refine Or.inr ⟨c, pair, block, pc, r, hp, active, ?_⟩
  have eq := (same pair hp).lookup block
  unfold blockAt at eq
  cases hv : ctx.patched s c <;> simpa [hv, observe, eq] using effect

theorem aligned_refinement {pairs : List (Fn × Fn)} (same : Aligned pairs) :
    InterleavedRefinement pairs := aligned_steps same id

theorem ordered_observe (f : Fn) (lbl : String) (pc : Nat) (r : Rt) :
    observe (orderedFn f) lbl pc r =
      (observe f lbl pc r).map (Observation.expose orderedStmt) := by
  have lookup := ordered_lookup f lbl
  unfold blockAt at lookup
  simp only [observe, lookup]
  cases f.blocks.find? (fun b => b.label == lbl) with
  | none => rfl
  | some b =>
    simp only [Option.map, Option.bind_eq_bind, Option.bind, orderedBlock,
      List.getElem?_map, List.length_map]
    cases b.body[pc]? <;> simp [Observation.expose, ordered_apply]
    split <;> rfl

def Ordered (pairs : List (Fn × Fn)) : Prop :=
  ∀ p ∈ pairs, SameCode (orderedFn p.1) (orderedFn p.2)

theorem SameCode.ordered {a b : Fn} (h : SameCode a b) :
    SameCode (orderedFn a) (orderedFn b) :=
  ⟨h.params, h.ret, fun lbl => by rw [ordered_lookup, ordered_lookup, h.lookup]⟩

theorem ordered_cons {a b : Fn} {tail : List (Fn × Fn)}
    (h : SameCode (orderedFn a) (orderedFn b)) (rest : Ordered tail) :
    Ordered ((a,b) :: tail) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | ht
  · exact h
  · exact rest p ht

theorem ordered_refinement {pairs : List (Fn × Fn)} (same : Ordered pairs) :
    StepRefinement orderedStmt pairs := by
  intro Q ctx s l t step
  rcases step with bg | ⟨c, pair, block, pc, r, hp, active, effect⟩
  · exact Or.inl bg
  refine Or.inr ⟨c, pair, block, pc, r, hp, active, ?_⟩
  have eq := (same pair hp).lookup block
  unfold blockAt at eq
  have sameObs : observe (orderedFn pair.1) block pc r = observe (orderedFn pair.2) block pc r := by
    simp only [observe, eq]
  rw [ordered_observe, ordered_observe] at sameObs
  cases hv : ctx.patched s c <;> simpa [hv, sameObs] using effect

theorem interleaved_refinement {pairs : List (Fn × Fn)}
    (equal : pairs.map Prod.fst = pairs.map Prod.snd) : InterleavedRefinement pairs := by
  have same : ∀ p ∈ pairs, p.1 = p.2 := by
    induction pairs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.cons.injEq] at equal
      intro q hq
      rcases List.mem_cons.mp hq with rfl | ht
      · exact equal.1
      · exact ih equal.2 q ht
  intro Q ctx s l t step
  apply aligned_refinement (pairs := pairs) _ ctx step
  intro p hp
  rw [same p hp]
  exact ⟨rfl, rfl, fun _ => rfl⟩

/-- The same state and every label survive version selection, including
background delivery, queue propagation, and autonomous completions. -/
def StepRefinement.simulation {view pairs} (h : StepRefinement view pairs)
    (ctx : InstructionContext P) :
    ForwardSim (interleaveWith view ctx pairs true) (interleaveWith view ctx pairs false) some where
  rel := Eq
  sim _ _ t u eq hs := by
    subst u
    exact ⟨t, Steps.single (h ctx hs), rfl⟩

theorem interleaved_trace {view pairs} (h : StepRefinement view pairs)
    (ctx : InstructionContext P) {s t tr}
    (hs : Steps (interleaveWith view ctx pairs true) s tr t) :
    Steps (interleaveWith view ctx pairs false) s tr t := by
  obtain ⟨u, run, eq⟩ := (h.simulation ctx).sound_steps hs (s₂ := s) rfl
  change t = u at eq
  subst u
  rwa [keep_labels] at run

/-- An implementation proof and a lifecycle projection for the same
unpatched machine transfer together. No local pair check supplies either
premise, even when both Flow summaries agree. -/
def ModuleRefinement (view : Stmt → Stmt) (pairs : List (Fn × Fn)) : Prop :=
  ∀ {Q : Platform} {N : Nat} (ctx : InstructionContext Q)
    (a : Lifecycle.Accounting Q N) (start : MachineState Q) (spec : Contract Q)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual →
      ContractSatisfied (interleaveWith view ctx pairs false) start spec ∧
      Lifecycle.Link (interleaveWith view ctx pairs false) a) →
    a.project start = Lifecycle.init N →
    ContractSatisfied (interleaveWith view ctx pairs true) start spec ∧
    ∀ s, Reachable (interleaveWith view ctx pairs true) start s →
      ∀ i, a.slot s i = .freed →
        a.cpu s i = 0 ∧ a.irq s i = 0 ∧ a.dma s i = 0 ∧
        ∀ l t, (interleaveWith view ctx pairs true).step s l t → ¬ a.access i l

theorem module_refinement {view pairs} (h : StepRefinement view pairs) :
    ModuleRefinement view pairs := by
  intro Q N ctx a start spec residual holds old initial
  have sat := (old holds).1
  have reach {s} : Reachable (interleaveWith view ctx pairs true) start s →
      Reachable (interleaveWith view ctx pairs false) start s :=
    fun ⟨tr, run⟩ => ⟨tr, interleaved_trace h ctx run⟩
  refine ⟨⟨sat.initPre, fun s l t hr hs => sat.stepGuar s l t (reach hr) (h ctx hs),
    fun s hr => sat.reachPost s (reach hr),
    fun tr s run => sat.traceOk tr s (interleaved_trace h ctx run)⟩, ?_⟩
  intro s hr i dead
  exact Lifecycle.refined_no_access_after_free (h.simulation ctx) a a
    (fun _ _ eq => congrArg a.project eq) (fun _ l hit => ⟨l, rfl, hit⟩)
    residual holds (fun facts => (old facts).2) (entry := start) rfl initial hr i dead

namespace Handoff
open Solver.Machine hiding Action
open Memory.Handoff

structure Policy where
  profile : Memory.MemoryModel
  fences : List (String × MemOrder)
  readback : Option (String × List Val) := none

inductive Channel where
  | cpu
  | posted

def advance (p : Policy) : Channel → Bool → Action → Bool
  | .cpu => update p.profile
  | .posted => postedUpdate

/-- Only direct zero-argument calls can implement declared barriers.
Readback must match every operand. Any other call may write to either
queue, including calls outside the Flow projection. -/
def effect (policy : Policy) (stmt : Stmt) : Option Action :=
  match stmt.body with
  | .call { callee := .fn sym, args := args, .. } =>
    if policy.readback == some (sym, args) then some .readback
    else if args.isEmpty then some (((policy.fences.lookup sym).map Action.fence).getD .write)
    else some .write
  | .call _ | .store .. => some .write
  | _ => none

def successors : Term → List String
  | .br dst => [dst]
  | .cbr _ t f => [t, f]
  | .switch _ d cs => d :: cs.map Case.target
  | _ => []

/-- Both versions share the same reachable block and queue states.
A back edge may revisit a label with a different queue state. -/
abbrev Table := List (String × Bool)

def closeBlock (p : Policy) (q : Channel) (table : Table) (dirty : Bool) (b : Block) : Bool :=
  let out := (b.body.filterMap (effect p)).foldl (advance p q) dirty
  match b.term with
  | .ret _ => !out
  | .callbr .. => false
  | term => (successors term).all fun dst => decide ((dst, out) ∈ table)

def check (p : Policy) (q : Channel) (pair : Fn × Fn) (table : Table) : Bool :=
  decide (("entry", true) ∈ table) && table.all fun point =>
    [pair.1, pair.2].all fun f =>
      match blockAt f point.1 with
      | none => false
      | some b => closeBlock p q table point.2 b

/-- Selection is local to each block, including after an interrupt. -/
inductive Walk (p : Policy) (pair : Fn × Fn) : String → List Action → Prop where
  | done {f : Fn} {b : Block} (side : f ∈ [pair.1, pair.2]) (atBlock : blockAt f lbl = some b)
      (ret : b.term = .ret val) : Walk p pair lbl (b.body.filterMap (effect p))
  | next {f : Fn} {b : Block} (side : f ∈ [pair.1, pair.2]) (atBlock : blockAt f lbl = some b)
      (edge : dst ∈ successors b.term) (rest : Walk p pair dst xs) :
      Walk p pair lbl (b.body.filterMap (effect p) ++ xs)

def Safe (p : Policy) (q : Channel) (pair : Fn × Fn) : Prop :=
  ∀ xs, Walk p pair "entry" xs → xs.foldl (advance p q) true = false

theorem walk_drained {p q pair table lbl xs} (ok : check p q pair table = true)
    (walk : Walk p pair lbl xs) {dirty : Bool} (mem : (lbl, dirty) ∈ table) :
    xs.foldl (advance p q) dirty = false := by
  have closed {label flag f b} (pt : (label, flag) ∈ table)
      (side : f ∈ [pair.1, pair.2]) (atBlock : blockAt f label = some b) :
      closeBlock p q table flag b = true := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
      (label, flag) pt) f side
    simpa [atBlock] using h
  induction walk generalizing dirty with
  | done side atBlock ret =>
    simpa [closeBlock, ret] using closed mem side atBlock
  | @next _ _ _ f b side atBlock edge _ ih =>
    rw [List.foldl_append]
    apply ih
    have h := closed mem side atBlock
    cases ht : b.term <;> simp [closeBlock, ht, successors, List.all_eq_true] at h edge ⊢ <;> grind

theorem check_sound {p q pair table} (ok : check p q pair table = true) : Safe p q pair :=
  fun _ walk => walk_drained ok walk (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)

def Checked (p : Policy) (q : Channel) (pairs : List (Fn × Fn)) : Prop :=
  ∀ pair ∈ pairs, Safe p q pair

theorem checked_cons {p q a b pairs table}
    (ok : check p q (a,b) table = true)
    (tail : Checked p q pairs) : Checked p q ((a,b) :: pairs) := by
  intro pair mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact check_sound ok
  · exact tail pair rest

def Channel.fence (q : Channel) (o : MemOrder) (ys : List Action) : List Action :=
  match q with
  | .cpu => .fence o :: ys
  | .posted => ys

def Channel.readback (q : Channel) (extra ys : List Action) : List Action :=
  match q with
  | .cpu => ys
  | .posted => extra ++ .readback :: ys

/-- Relate a path to CPU-local stores or to bus traffic across all CPUs.
Remote writes can interpose before a readback. Unclassified calls may
expand arbitrarily. An interrupt may interpose a complete mixed-version
invocation at any cut, including after the final barrier. -/
inductive Covers (p : Policy) (q : Channel) (pairs : List (Fn × Fn)) :
    List Action → List Action → Prop where
  | nil : Covers p q pairs [] []
  | write (chunk : List Action) (tail : Covers p q pairs xs ys) :
      Covers p q pairs (.write :: xs) (chunk ++ ys)
  | fence (o : MemOrder) (tail : Covers p q pairs xs ys) :
      Covers p q pairs (.fence o :: xs) (q.fence o ys)
  | readback (extra : List Action) (tail : Covers p q pairs xs ys) :
      Covers p q pairs (.readback :: xs) (q.readback extra ys)
  | interrupt {pair : Fn × Fn} (member : pair ∈ pairs)
      (walk : Walk p pair "entry" body)
      (inner : Covers p q pairs body actual) (tail : Covers p q pairs xs ys) :
      Covers p q pairs xs (actual ++ ys)

theorem covers_sound {p q pairs xs ys} (ok : Checked p q pairs) (h : Covers p q pairs xs ys)
    {a b : Bool} (bound : a ≤ b) :
    ys.foldl (advance p q) a ≤ xs.foldl (advance p q) b := by
  induction h generalizing a b with
  | nil => exact bound
  | write _ _ ih =>
    rw [List.foldl_append]
    cases q <;> exact ih (Bool.le_true _)
  | fence o _ ih =>
    cases q with
    | cpu =>
      apply ih
      by_cases dev : p.profile = .device <;> cases o <;> simp [advance, update, dev, bound]
    | posted => exact ih bound
  | readback extra _ ih =>
    cases q with
    | cpu => exact ih bound
    | posted =>
      simp only [Channel.readback, List.foldl_append, List.foldl_cons]
      exact ih (Bool.le_refl false)
  | @interrupt body actual xs ys pair mem walk _ _ inner tail =>
    rw [List.foldl_append]
    apply tail
    have clean := inner (Bool.le_true a)
    rw [ok pair mem body walk] at clean
    exact Bool.le_trans clean (Bool.false_le _)

/-- Both ends of the interval belong to the same mixed execution.
The old context supplies the controller and memory projections. Binding
the path to actual calls and implementing fences remain obligations. -/
def Returns (p : Policy) (pairs : List (Fn × Fn))
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} (ctx : InstructionContext (Memory.platform (Interrupt.platform Q) p.profile))
    (ports : Interrupt.Ports (Memory.platform Q p.profile))
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual →
      Interrupt.Frame ports (interleaveWith view ctx pairs false) ∧
      Memory.QueueFrame (P := Interrupt.platform Q) (m := p.profile) (interleaveWith view ctx pairs false)) →
    ∀ {before start s t tr c v pair body},
      (interleaveWith view ctx pairs true).step before (.vis (.irqDeliver c v)) start →
      Steps (interleaveWith view ctx pairs true) start tr s →
      tr.foldlM (Interrupt.track c) [] = some [] →
      (interleaveWith view ctx pairs true).step s (.vis (.irqReturn c v)) t →
      pair ∈ pairs → Walk p pair "entry" body →
      Covers p .cpu pairs body (tr.filterMap (project c)) →
      ∀ x : PhysAddr, (p.profile ≠ .device → x ∉ start.memorySys.dirty c) →
        Lifecycle.Resumed (P := Q) (m := p.profile) before s t c v x

theorem returns {p pairs} (ok : Checked p .cpu pairs) (refine : StepRefinement view pairs) :
    Returns p pairs view := by
  intro Q ctx ports residual holds old before start s t tr c v pair body
    enter run balanced leave mem walk covers
  obtain ⟨controller, queues⟩ := old holds
  have bound := covers_sound ok covers (Bool.le_refl true)
  rw [ok pair mem body walk] at bound
  exact Lifecycle.handler_return ports controller queues (refine ctx enter)
    (interleaved_trace refine ctx run) balanced (refine ctx leave) (Bool.eq_false_of_le_false bound)

/-- A CPU can run zero or more complete callbacks. A prefix that ends
inside one must supply separate evidence. This discharges the trace
check in RetirementRefinement for every byte simultaneously. -/
theorem retirement_drain {p pairs} (ok : Checked p .cpu pairs) {tr : Trace}
    (binding : ∀ c, Covers p .cpu pairs [] (tr.filterMap (project c))) (x : PhysAddr) :
    Memory.checkDrained p.profile x tr = true := by
  unfold Memory.checkDrained
  rw [all_drained (fun c => Bool.eq_false_of_le_false
    (covers_sound ok (binding c) (Bool.le_refl false)))]
  rfl

end Handoff

/-- Transfer both the lifecycle projection and access coverage. The old
implementation proof must account for background IRQ and DMA actions. -/
theorem interleaved_link {pairs : List (Fn × Fn)} (h : StepRefinement view pairs)
    (ctx : InstructionContext P) {N : Nat} (a : Lifecycle.Accounting P N)
    (residual : List Assumption) (holds : AllAssumptionsHold residual)
    (old : AllAssumptionsHold residual → Lifecycle.Link (interleaveWith view ctx pairs false) a) :
    Lifecycle.Link (interleaveWith view ctx pairs true) a where
  frame s l t hs := (old holds).frame s l t (h ctx hs)
  covered s l t hs := (old holds).covered s l t (h ctx hs)

namespace Handoff
open Solver.Machine hiding Action
open Memory.Handoff

/-- Both projections refer to one walk, one delivery and one shared trace.
The device and register are supplied by the implementation binding. -/
def PostedReturns (p : Policy) (pairs : List (Fn × Fn))
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat}
    (ctx : InstructionContext (Memory.platform (Interrupt.platform Q) p.profile))
    (ports : Interrupt.Ports (Memory.platform Q p.profile))
    (a : Lifecycle.Accounting (Memory.platform (Interrupt.platform Q) p.profile) N)
    (emptyQ : Memory.State (Interrupt.platform Q) p.profile → Prop)
    (dev : DeviceId) (reg : PhysAddr) (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual →
      Lifecycle.Link (interleaveWith view ctx pairs false) a ∧ Interrupt.Frame ports (interleaveWith view ctx pairs false) ∧
      Memory.QueueFrame (P := Interrupt.platform Q) (m := p.profile) (interleaveWith view ctx pairs false) ∧
      Memory.Posted.Frame (interleaveWith view ctx pairs false) emptyQ dev reg) →
    ∀ {origin before start s t tr c v pair body},
      a.project origin = Lifecycle.init N → Reachable (interleaveWith view ctx pairs true) origin before →
      (interleaveWith view ctx pairs true).step before (.vis (.irqDeliver c v)) start →
      Steps (interleaveWith view ctx pairs true) start tr s →
      tr.foldlM (Interrupt.track c) [] = some [] →
      (interleaveWith view ctx pairs true).step s (.vis (.irqReturn c v)) t →
      pair ∈ pairs → Walk p pair "entry" body →
      Covers p .cpu pairs body (tr.filterMap (project c)) →
      Covers p .posted pairs body ((tr.filterMap (Memory.Posted.project dev reg)).map busAction) →
      Lifecycle.HandoffSafe (P := Q) (m := p.profile) (interleaveWith view ctx pairs true)
        a emptyQ before start s t tr c v

theorem posted_returns {p pairs} (cpu : Checked p .cpu pairs) (bus : Checked p .posted pairs)
    (refine : StepRefinement view pairs) : PostedReturns p pairs view := by
  intro Q N ctx ports a emptyQ dev reg residual holds old origin before start s t tr c v pair body
    initial prior enter run balanced leave mem walk localTrace busTrace
  have localBound := covers_sound cpu localTrace (Bool.le_refl true)
  have busBound := covers_sound bus busTrace (Bool.le_refl true)
  rw [cpu pair mem body walk] at localBound
  rw [bus pair mem body walk] at busBound
  apply Lifecycle.posted_handler_return ports a emptyQ dev reg residual holds _
    initial prior enter run balanced leave (Bool.eq_false_of_le_false localBound)
    (posted_check (Bool.eq_false_of_le_false busBound))
  intro facts
  obtain ⟨_, irq, queues, io⟩ := old facts
  exact ⟨interleaved_link refine ctx a residual facts (fun h => (old h).1),
    fun x l y h => irq x l y (refine ctx h),
    fun x l y h => queues x l y (refine ctx h),
    fun x l y h => io x l y (refine ctx h)⟩

end Handoff

open Solver.Machine.Memory.Posted in
/-- Either teardown can run under per-instruction version changes.
Its effect binding includes interleaved I/O through the free boundary.
A local resource certificate cannot establish this binding. -/
def PostedRefinement (pairs : List (Fn × Fn)) (old new : List Effect)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat} (ctx : InstructionContext Q)
    (a : Lifecycle.Accounting Q N) (emptyQ : MachineState Q → Prop)
    (dev : DeviceId) (reg : PhysAddr) (residual : List Assumption),
    AllAssumptionsHold residual →
    (AllAssumptionsHold residual → Lifecycle.Link (interleaveWith view ctx pairs false) a ∧
      Frame (interleaveWith view ctx pairs false) emptyQ dev reg) →
    ∀ {start s tr}, a.project start = Lifecycle.init N →
      Steps (interleaveWith view ctx pairs true) start tr s →
      ∀ (i : Fin N), a.slot s i = .freed →
      ∀ (patched : Bool), Lifecycle.Interspersed (if patched then new else old)
        (tr.filterMap (project dev reg)) →
      emptyQ s ∧ ∀ t, Reachable (interleaveWith view ctx pairs true) s t →
        a.cpu t i = 0 ∧ a.irq t i = 0 ∧ a.dma t i = 0 ∧
          ∀ l u, (interleaveWith view ctx pairs true).step t l u → ¬ a.access i l

open Solver.Machine.Memory.Posted in
theorem posted_refinement {pairs : List (Fn × Fn)} {old new : List Effect}
    (h : StepRefinement view pairs) (left : check old = true) (right : check new = true) :
    PostedRefinement pairs old new view := by
  intro Q N ctx a emptyQ dev reg residual holds impl start s tr initial run i dead patched binding
  have checked : check (if patched then new else old) = true := by cases patched <;> assumption
  apply Lifecycle.posted_retirement a emptyQ dev reg residual holds _ initial run i dead checked binding
  intro ok
  exact ⟨interleaved_link h ctx a residual ok (fun facts => (impl facts).1),
    fun x l y step => (impl ok).2 x l y (h ctx step)⟩

open Solver.Machine in
/-- The old implementation supplies the protocol and hardware proofs.
A mixed prefix may change versions on any CPU. The suffix can include
resumptions of earlier calls as well as independent device actions. -/
def RetirementWith (pairs : List (Fn × Fn))
    (drain : Memory.MemoryModel → PhysAddr → Trace → Prop)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {m : Memory.MemoryModel} {N : Nat}
    (ctx : InstructionContext (Memory.platform (Interrupt.platform Q) m))
    (ports : Interrupt.Ports (Memory.platform Q m))
    (a : Lifecycle.Accounting (Memory.platform (Interrupt.platform Q) m) N)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual →
      Lifecycle.Link (interleaveWith view ctx pairs false) a ∧
      Lifecycle.HardwareFrame ports (interleaveWith view ctx pairs false) a ∧
      Lifecycle.OrderFrame ports (interleaveWith view ctx pairs false)) →
    ∀ {start s t before after}, a.project start = Lifecycle.init N →
      Interrupt.Nested start.irq →
      Steps (interleaveWith view ctx pairs true) start before s →
      Steps (interleaveWith view ctx pairs true) s after t →
      ∀ (i : Fin N), a.slot s i = .freed →
      ∀ (x : PhysAddr), a.overlaps i x 1 → Memory.DrainedAt start.memorySys x →
      drain m x before →
      Interrupt.Nested t.irq ∧ (∀ l ∈ after, ¬ a.access i l) ∧
        Memory.Stable t x (s.memory x) (Memory.dmaView s x)

def RetirementRefinement (pairs : List (Fn × Fn))
    (view : Stmt → Stmt := id) : Prop :=
  RetirementWith (view := view) pairs (fun m x tr => Solver.Machine.Memory.checkDrained m x tr = true)

namespace Handoff
open Solver.Machine hiding Action
open Memory.Handoff

def Retires (p : Policy) (pairs : List (Fn × Fn))
    (view : Stmt → Stmt := id) : Prop :=
  RetirementWith (view := view) pairs fun m _ tr =>
    m = p.profile ∧ ∀ c, Covers p .cpu pairs [] (tr.filterMap (project c))

/-- Replace the whole-prefix queue check with per-CPU callback coverage.
The original implementation, access and hardware premises still apply. -/
theorem retires {p pairs} (ok : Checked p .cpu pairs) (base : RetirementRefinement pairs view) :
    Retires p pairs view := by
  intro Q m N ctx ports a residual holds old start s t before after initial nested prior later
    i dead x inside clean binding
  apply base ctx ports a residual holds old initial nested prior later i dead x inside clean
  rw [binding.1]
  exact retirement_drain ok binding.2 x

end Handoff

theorem retirement_refinement {pairs : List (Fn × Fn)} (h : StepRefinement view pairs) :
    RetirementRefinement pairs view := by
  intro Q m N ctx ports a residual holds old start s t before after initial nested prior later
  exact Lifecycle.checked_retirement ports a residual holds old initial nested
    (interleaved_trace h ctx prior) (interleaved_trace h ctx later)

open Solver.Machine in
/-- Check the actual interrupt controller and the implementation's
outstanding transfer list on the same mixed-version execution. -/
def QuiescenceRefinement (pairs : List (Fn × Fn))
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat} (ctx : InstructionContext (Interrupt.platform Q))
    (ports : Interrupt.Ports Q) (a : Lifecycle.Accounting (Interrupt.platform Q) N)
    (pending : MachineState (Interrupt.platform Q) → List Transfer)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual →
      Lifecycle.Link (interleaveWith view ctx pairs false) a ∧
      Interrupt.Frame ports (interleaveWith view ctx pairs false) ∧
      Memory.TransferFrame (interleaveWith view ctx pairs false) pending) →
    ∀ {start s tr}, a.project start = Lifecycle.init N → Interrupt.Nested start.irq →
      Steps (interleaveWith view ctx pairs true) start tr s →
      ∀ (i : Fin N), a.slot s i = .freed →
      ∀ (v : Nat) (dev : DeviceId), Interrupt.Quiescent start.irq v →
      (∀ tx ∈ pending start, tx.dev ≠ dev) →
      Interrupt.checkQuiet v tr = true → Memory.checkDmaDrained dev tr = true →
      Interrupt.Quiescent s.irq v ∧
        ∀ t, Reachable (interleaveWith view ctx pairs true) s t → Lifecycle.NoPinned a i dev (pending t)

theorem quiescence_refinement {pairs : List (Fn × Fn)} (h : StepRefinement view pairs) :
    QuiescenceRefinement pairs view := by
  intro Q N ctx ports a pending residual holds old start s tr initial nested prior i dead v d
    quiet idle irqs dma
  obtain ⟨boundary, later⟩ := Lifecycle.checked_quiescence ports a pending residual holds old
    initial nested (interleaved_trace h ctx prior) i dead v d quiet idle irqs dma
  exact ⟨boundary, fun t ⟨_, run⟩ => later t ⟨_, interleaved_trace h ctx run⟩⟩

open Solver.Machine in
/-- Specialize to checked hardware projections. The implementation must
bind all three to the actual mixed run, including interrupted continuations. -/
def ProjectedQuiescence (pairs : List (Fn × Fn)) (q : Lifecycle.QuiescenceScript)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat} (ctx : InstructionContext (Interrupt.platform Q))
    (ports : Interrupt.Ports Q) (a : Lifecycle.Accounting (Interrupt.platform Q) N)
    (pending : MachineState (Interrupt.platform Q) → List Transfer)
    (emptyQ : MachineState (Interrupt.platform Q) → Prop)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual → Lifecycle.Link (interleaveWith view ctx pairs false) a ∧
      Interrupt.Frame ports (interleaveWith view ctx pairs false) ∧
      Memory.TransferFrame (interleaveWith view ctx pairs false) pending ∧
      Memory.Posted.Frame (interleaveWith view ctx pairs false) emptyQ q.device q.register) →
    ∀ {start s tr}, a.project start = Lifecycle.init N → Interrupt.Nested start.irq →
      Steps (interleaveWith view ctx pairs true) start tr s →
      ∀ (i : Fin N), a.slot s i = .freed → Interrupt.Quiescent start.irq q.vector →
      (∀ tx ∈ pending start, tx.dev ≠ q.device) → q.Binds tr →
      emptyQ s ∧ Lifecycle.QuietRetirement (interleaveWith view ctx pairs true) a pending q s i

theorem projected_quiescence {pairs : List (Fn × Fn)} {q : Lifecycle.QuiescenceScript}
    (h : StepRefinement view pairs) (ok : q.check = true) :
    ProjectedQuiescence pairs q view := by
  intro Q N ctx ports a pending emptyQ residual holds old start s tr initial nested prior
  apply q.sound ok ports a pending emptyQ residual holds _ initial nested prior
  intro facts
  obtain ⟨link, controller, transfers, io⟩ := old facts
  exact ⟨interleaved_link h ctx a residual facts (fun _ => link),
    fun u l w hs => controller u l w (h ctx hs),
    fun u l w hs => transfers u l w (h ctx hs),
    fun u l w hs => io u l w (h ctx hs)⟩

open Lifecycle.Drain in
/-- A checked removal script on each side suffices for both populations
under the old implementation's shared registration and wait contract. -/
def DrainRefinement (pairs : List (Fn × Fn)) (old new : List Lifecycle.Drain.Event)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} (ctx : InstructionContext Q) (proj : MachineState Q → Mixed)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual → ∀ s l t, (interleaveWith view ctx pairs false).step s l t →
      proj t = proj s ∨ MixedStep (proj s) (proj t)) →
    ∀ (patched : Bool) (i j : Nat) (start : MachineState Q),
      proj start = ⟨if patched then new else old, true, i, j, false⟩ →
      ∀ s, Reachable (interleaveWith view ctx pairs true) start s → (proj s).freed = true →
        (proj s).accepting = false ∧ (proj s).previous = 0 ∧ (proj s).replacement = 0

theorem drain_refinement {pairs : List (Fn × Fn)} (h : StepRefinement view pairs)
    {old new} (safe : Lifecycle.Drain.MixedSafe old new) : DrainRefinement pairs old new view := by
  intro Q ctx proj residual holds frame patched i j start initial s reach dead
  exact safe (interleaveWith view ctx pairs true) proj residual holds
    (fun ha u l w step => frame ha u l w (h ctx step)) patched i j start initial s reach dead

open Solver.Machine in
/-- The same projected prefix witnesses both handler exit and publication
queue drain. The old implementation must account for the entire region,
including background steps that occur while an invocation is suspended. -/
def RegionRefinement (pairs : List (Fn × Fn)) (m : Memory.MemoryModel)
    (r : Memory.Region) (script : Trace)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat}
    (ctx : InstructionContext (Memory.platform (Interrupt.platform Q) m))
    (ports : Interrupt.Ports (Memory.platform Q m))
    (a : Lifecycle.Accounting (Memory.platform (Interrupt.platform Q) m) N)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual → Lifecycle.RegionLink ports (interleaveWith view ctx pairs false) a) →
    ∀ {start s t before after}, a.project start = Lifecycle.init N →
      (∀ c, start.irq.inService c = []) →
      Steps (interleaveWith view ctx pairs true) start before s →
      before.filter Memory.Region.relevant = script →
      Steps (interleaveWith view ctx pairs true) s after t →
      ∀ (i : Fin N), a.slot s i = .freed →
      (∀ x, r.contains x = true → a.overlaps i x 1) →
      (∀ x, r.contains x = true → Memory.DrainedAt start.memorySys x) →
      Lifecycle.RegionSafe a i r s t after

theorem region_refinement {pairs : List (Fn × Fn)} {m : Solver.Machine.Memory.MemoryModel}
    {r : Solver.Machine.Memory.Region} {script : Trace}
    (h : StepRefinement view pairs) (checked : r.check m script = true) :
    RegionRefinement pairs m r script view := by
  intro Q N ctx ports a residual holds old start s t before after initial idle prior binding later
  exact Lifecycle.region_retirement checked residual holds old initial idle
    (interleaved_trace h ctx prior) binding (interleaved_trace h ctx later)

open Solver.Machine Lifecycle.Reception in
/-- Preserve one physical reclamation boundary across instruction-level
version changes. Controller, DMA and CPU events share the same prefix. -/
def ReclamationRefinement (pairs : List (Fn × Fn)) (m : Memory.MemoryModel)
    (r : Memory.Region) (vectors : List Nat) (script : Trace)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat} (ctx : InstructionContext (System Q m))
    (ports : Interrupt.Ports (Memory.platform Q m)) (a : Lifecycle.Accounting (System Q m) N)
    (pending : MachineState (System Q m) → List Transfer)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual → Implementation (interleaveWith view ctx pairs false) ports a pending ∧
      Memory.TransferFrame (interleaveWith view ctx pairs false) pending) →
    Lifecycle.Reclamation.Verified (interleaveWith view ctx pairs true) a pending r vectors script

open Solver.Machine Lifecycle.Reception in
theorem interleaved_hardware {pairs : List (Fn × Fn)} {Q : Platform} {N : Nat} {m}
    (h : StepRefinement view pairs) (ctx : InstructionContext (System Q m))
    {ports : Interrupt.Ports (Memory.platform Q m)} {a : Lifecycle.Accounting (System Q m) N}
    {pending : MachineState (System Q m) → List Transfer}
    {residual : List Assumption} (facts : AllAssumptionsHold residual)
    (old : AllAssumptionsHold residual → Implementation (interleaveWith view ctx pairs false) ports a pending ∧
      Memory.TransferFrame (interleaveWith view ctx pairs false) pending) :
    Implementation (interleaveWith view ctx pairs true) ports a pending ∧
      Memory.TransferFrame (interleaveWith view ctx pairs true) pending := by
  obtain ⟨impl, transfers⟩ := old facts
  exact ⟨⟨interleaved_link h ctx a residual facts (fun _ => impl.link),
    fun s l t step => impl.irq s l t (h ctx step),
    fun s l t step => impl.memory s l t (h ctx step)⟩,
    fun s l t step => transfers s l t (h ctx step)⟩

theorem reclamation_refinement {pairs : List (Fn × Fn)} {m r vectors script}
    (h : StepRefinement view pairs) (ok : Lifecycle.Reclamation.check m r vectors script = true) :
    ReclamationRefinement pairs m r vectors script view := by
  intro Q N ctx ports a pending residual holds old
  apply Lifecycle.Reclamation.sound (ports := ports) ok residual holds
  intro facts
  exact interleaved_hardware h ctx facts old

open Solver.Machine Lifecycle.Reception Lifecycle.Readback in
def ReadbackRefinement (pairs : List (Fn × Fn)) (m : Memory.MemoryModel)
    (r : Memory.Region) (vs : List Nat) (targets : Targets) (script : Trace)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat} (ctx : InstructionContext (System Q m))
    (ports : Interrupt.Ports (Memory.platform Q m)) (a : Lifecycle.Accounting (System Q m) N)
    (pending : MachineState (System Q m) → List Transfer)
    (empty : DeviceId → MachineState (System Q m) → Prop)
    (spec : DeviceId → DeviceSpec)
    (actual : ∀ d, (spec d).State → DeviceEvent → (spec d).State → Prop)
    (residual : List Assumption),
    let debt := targets.map (fun t => (spec t.1).assumption (actual t.1)) ++ residual
    AllAssumptionsHold debt →
    (AllAssumptionsHold debt → Implementation (interleaveWith view ctx pairs false) ports a pending ∧
      Memory.TransferFrame (interleaveWith view ctx pairs false) pending ∧
      Frames (interleaveWith view ctx pairs false) empty targets) →
    Verified (interleaveWith view ctx pairs true) a pending empty r vs targets script

theorem readback_refinement {pairs : List (Fn × Fn)} {m r vs targets script}
    (h : StepRefinement view pairs)
    (retire : ReclamationRefinement pairs m r vs
      (script.filter Solver.Machine.Memory.Region.observed) view)
    (ok : Lifecycle.Readback.check targets vs script = true) :
    ReadbackRefinement pairs m r vs targets script view := by
  intro Q N ctx ports a pending empty spec actual residual debt holds old
  refine Lifecycle.Readback.sound (empty := empty) ok ?_
    (retire ctx ports a pending debt holds fun facts => ⟨(old facts).1, (old facts).2.1⟩)
  intro d reg mem s l t step
  exact (old holds).2.2 d reg mem s l t (h ctx step)

open Solver.Machine Lifecycle.Reception in
def SnapshotRefinement (pairs : List (Fn × Fn)) (m : Memory.MemoryModel)
    (r : Memory.Region) (vectors vs : List Nat) (script : Trace)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat} (ctx : InstructionContext (System Q m))
    (ports : Interrupt.Ports (Memory.platform Q m)) (a : Lifecycle.Accounting (System Q m) N)
    (pending : MachineState (System Q m) → List Transfer)
    (spec : DeviceSpec) (actual : spec.State → DeviceEvent → spec.State → Prop)
    (residual : List Assumption), AllAssumptionsHold (spec.assumption actual :: residual) →
    (AllAssumptionsHold (spec.assumption actual :: residual) →
      Implementation (interleaveWith view ctx pairs false) ports a pending ∧
      Memory.TransferFrame (interleaveWith view ctx pairs false) pending) →
    Lifecycle.Snapshot.Verified (interleaveWith view ctx pairs true) ports a pending r vectors vs script

theorem snapshot_refinement {pairs : List (Fn × Fn)} {m r vectors vs script}
    (h : StepRefinement view pairs) (retire : ReclamationRefinement pairs m r vectors script view)
    (subset : vs.all (vectors.contains ·) = true) (hit : r.contains r.base = true)
    (ok : Solver.Machine.Memory.Snapshot.check r m vs script = true) :
    SnapshotRefinement pairs m r vectors vs script view := by
  intro Q N ctx ports a pending spec actual residual holds old
  apply Lifecycle.Snapshot.sound ok _ hit (retire ctx ports a pending _ holds old) _ holds
  · exact fun facts => interleaved_hardware h ctx facts old
  · intro v selected
    simpa using List.all_eq_true.mp subset v selected

namespace Cutover
open Solver.Machine Lifecycle.Cutover

/-- Keep scheduling, continuations and background effects intact, but
dispatch every selected instruction to the replacement body. -/
def replacement (view : Stmt → Stmt) (ctx : InstructionContext P) (pairs : List (Fn × Fn)) : MachineSemantics P :=
  interleaveWith view { ctx with patched := fun _ _ => true } pairs true

def Covers (ctx : InstructionContext P) (cpus : List CpuId) : Prop :=
  ∀ s c pair block pc r, ctx.current s c pair block pc r → c ∈ cpus

variable {ctx : InstructionContext P} {cpus : List CpuId} {pairs : List (Fn × Fn)}

def Switched (ctx : InstructionContext P) (cpus : List CpuId) (s : MachineState P) : Prop :=
  ∀ c ∈ cpus, ctx.patched s c = true

theorem step_iff (covered : Covers ctx cpus) {s l t} (ready : Switched ctx cpus s) :
    (interleaveWith view ctx pairs true).step s l t ↔ (replacement view ctx pairs).step s l t := by
  constructor <;> intro step <;>
    rcases step with bg | ⟨c, p, block, pc, r, member, current, effect⟩
  all_goals first | exact .inl bg | refine .inr ⟨c, p, block, pc, r, member, current, ?_⟩
  all_goals simpa only [ready c (covered _ _ _ _ _ _ current)] using effect

/-- Both directions preserve the exact intermediate machine states. A CPU
may be resuming a suspended instruction at the time of dispatch. -/
theorem suffix_iff (covered : Covers ctx cpus)
    (sticky : ∀ s l t, (interleaveWith view ctx pairs true).step s l t →
      Switched ctx cpus s → Switched ctx cpus t)
    {s tr t} (ready : Switched ctx cpus s) :
    Steps (interleaveWith view ctx pairs true) s tr t ↔ Steps (replacement view ctx pairs) s tr t := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl _
    | step first _ ih =>
      exact .step ((step_iff (view := view) covered ready).mp first) (ih (sticky _ _ _ first ready))
  · intro run
    induction run with
    | refl => exact .refl _
    | step first _ ih =>
      have mixed := (step_iff (view := view) covered ready).mpr first
      exact .step mixed (ih (sticky _ _ _ mixed ready))

/-- A single mixed prefix covers every participating CPU. The old
implementation discharges neither dispatch coverage nor the meaning
of a checkpoint by structural equality alone. -/
def Refinement (pairs : List (Fn × Fn)) (m : Memory.MemoryModel)
    (name : String) (cpus : List CpuId) (script : Trace)
    (view : Stmt → Stmt := id) : Prop :=
  ∀ {Q : Platform} {N : Nat} (ctx : InstructionContext (System Q m))
    (ports : Interrupt.Ports (Memory.platform Q m)) (a : Lifecycle.Accounting (System Q m) N)
    (residual : List Assumption), AllAssumptionsHold residual →
    (AllAssumptionsHold residual → Covers ctx cpus ∧
      Implementation (interleaveWith view ctx pairs false) ports a ctx.patched name) →
    ∀ {start cut before}, a.project start = Lifecycle.init N →
    (∀ c ∈ cpus, start.irq.inService c = []) →
    (m ≠ .device → ∀ c ∈ cpus, start.memorySys.dirty c = []) →
    Steps (interleaveWith view ctx pairs true) start before cut →
    before.filter (relevant name) = script →
    ∀ after t, (Steps (interleaveWith view ctx pairs true) cut after t ↔
      Steps (replacement view ctx pairs) cut after t) ∧
    (Steps (replacement view ctx pairs) cut after t →
      Switched ctx cpus t ∧ ∀ i : Fin N, a.slot t i = .freed →
      a.cpu t i = 0 ∧ a.irq t i = 0 ∧ a.dma t i = 0 ∧
        ∀ l u, (replacement view ctx pairs).step t l u → ¬ a.access i l)

theorem refinement {m : Memory.MemoryModel} {name : String} {script : Trace}
    (sim : StepRefinement view pairs) (ok : check m name cpus script = true) :
    Refinement pairs m name cpus script view := by
  intro Q N context ports a residual holds old start cut before initial idle off run binding after t
  obtain ⟨covered, impl⟩ := old holds
  have prior := interleaved_trace sim context run
  have ready := check_sound impl ok prior binding idle off
  have sticky : ∀ s l u, (interleaveWith view context pairs true).step s l u →
      Switched context cpus s → Switched context cpus u :=
    fun s l u step active c hc => impl.persist s l u (sim context step) c (active c hc)
  have eq := suffix_iff (tr := after) (t := t) covered sticky ready
  refine ⟨eq, ?_⟩
  intro replacementRun
  have mixed := eq.mpr replacementRun
  have active := Steps.invariant_induction (Inv := Switched context cpus)
    (fun s l u h step => sticky s l u step h) mixed ready
  refine ⟨active, ?_⟩
  intro i dead
  have safe := Lifecycle.driver_no_access_after_free a residual
    (fun h => (old h).2.protocol) holds initial
    ⟨_, prior.trans (interleaved_trace sim context mixed)⟩ i dead
  exact ⟨safe.1, safe.2.1, safe.2.2.1, fun l u step =>
    safe.2.2.2 l u (sim context ((step_iff (view := view) covered active).mpr step))⟩

end Cutover

open Klean.Flow

/-- Resource handoff at callback boundaries. Each completed walk can use
either version. This is local to the projected CFGs, with no assumption
that the binary satisfies the projection or the external contracts. -/
def Repeatable (old new : Cfg) (held : List String) : Prop :=
  ∀ calls : List (Bool × List Nat),
    (∀ call ∈ calls, let cfg := if call.1 then new else old
      cfg.entry < cfg.n ∧ WalkFrom cfg cfg.entry call.2 ∧ isExit cfg call.2.getLast! = true) →
    calls.foldlM (fun h call => foldEffects (if call.1 then new else old) call.2 h) held =
      some held

theorem mixed_returns {old new : Cfg} {left right : Inv} {held : List String}
    (ho : checkInvE old left held held = true)
    (hn : checkInvE new right held held = true) : Repeatable old new held := by
  have returns (cfg : Cfg) (inv : Inv) (ok : checkInvE cfg inv held held = true)
      (bs : List Nat) (h : cfg.entry < cfg.n ∧ WalkFrom cfg cfg.entry bs ∧
        isExit cfg bs.getLast! = true) : foldEffects cfg bs held = some held := by
    obtain ⟨_, eq, rfl⟩ := (checkInvE_sound cfg inv held held ok _ _ _ h.2.1 h.1
      (checkInvE_entry _ _ _ _ ok)).2.2 h.2.2
    exact eq
  intro calls
  induction calls with
  | nil => intros; rfl
  | cons call calls ih =>
    intro hall
    have first := hall call (List.mem_cons_self ..)
    have rest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    obtain ⟨version, bs⟩ := call
    cases version
    · simpa [List.foldlM_cons, returns old left ho bs first] using rest
    · simpa [List.foldlM_cons, returns new right hn bs first] using rest

namespace MixedIO

/-- Both versions share the same finite block-entry invariant. The policy
specifies the projected actions, entry state, bad state and normal exit. -/
structure Policy (α σ : Type) where
  effect : Stmt → Option α
  advance : σ → α → σ
  initial : σ
  rejected : σ
  final : σ

abbrev Table (σ : Type) := List (String × σ)

def successors : Term → List String
  | .br dst => [dst]
  | .cbr _ yes no => [yes, no]
  | .switch _ fallback cases => fallback :: cases.map Case.target
  | _ => []

variable {α σ : Type}

inductive Path (pair : Fn × Fn) (project : Stmt → Option α) : String → List α → Prop where
  | entry : Path pair project "entry" []
  | edge : Path pair project lbl xs → f ∈ [pair.1, pair.2] → blockAt f lbl = some b →
      dst ∈ successors b.term → Path pair project dst (xs ++ b.body.filterMap project)

variable [DecidableEq σ]

def closeBlock (p : Policy α σ) (table : Table σ) (ph : σ) (b : Block) : Bool :=
  let out := (b.body.filterMap p.effect).foldl p.advance ph
  decide (out ≠ p.rejected) &&
    match b.term with
    | .ret _ => decide (out = p.final)
    | .unreachable | .callbr .. => false
    | term => (successors term).all fun dst => decide ((dst, out) ∈ table)

def verify (pair : Fn × Fn) (p : Policy α σ) (table : Table σ) : Bool :=
  decide (("entry", p.initial) ∈ table) && table.all fun point =>
    [pair.1, pair.2].all fun fn =>
      match blockAt fn point.1 with
      | none => false
      | some b => closeBlock p table point.2 b

variable {pair : Fn × Fn} {p : Policy α σ} {table : Table σ} {lbl : String}
  {xs : List α} {f : Fn} {b : Block}

private theorem closed (ok : verify pair p table = true)
    {ph : σ} (mem : (lbl, ph) ∈ table)
    (side : f ∈ [pair.1, pair.2]) (atBlock : blockAt f lbl = some b) :
    let out := (b.body.filterMap p.effect).foldl p.advance ph
    out ≠ p.rejected ∧ (∀ v, b.term = .ret v → out = p.final) ∧
      ∀ dst ∈ successors b.term, (dst, out) ∈ table := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem) f side
  simp only [atBlock, closeBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  cases ht : b.term <;> simp [ht, List.all_eq_true, successors] at h ⊢ <;> grind

theorem path_sound (ok : verify pair p table = true) (path : Path pair p.effect lbl xs) :
    (lbl, xs.foldl p.advance p.initial) ∈ table := by
  induction path with
  | entry => exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  | edge _ side atBlock edge ih =>
    rw [List.foldl_append]
    exact (closed ok ih side atBlock).2.2 _ edge

theorem block_sound (ok : verify pair p table = true) (path : Path pair p.effect lbl xs)
    (side : f ∈ [pair.1, pair.2]) (atBlock : blockAt f lbl = some b) :
    let out := (xs ++ b.body.filterMap p.effect).foldl p.advance p.initial
    out ≠ p.rejected ∧ (∀ v, b.term = .ret v → out = p.final) := by
  have h := closed ok (path_sound ok path) side atBlock
  rw [List.foldl_append]
  exact ⟨h.1, h.2.1⟩

end MixedIO

namespace Publication
open Solver.Machine Memory.Publication

abbrev Pattern := String × List Val

/-- External effects are conditional on lowering the declared direct calls.
Unrelated calls still require their own contracts and frame proofs. -/
structure Rules where
  write : Pattern
  barrier : Pattern
  notify : Pattern
  siblings : List Pattern := []

def effect (r : Rules) (stmt : Stmt) : Option Memory.Publication.Action := do
  let .call call := stmt.body | none
  let .fn name := call.callee | return .conflict
  let actual := (name, call.args)
  if actual == r.notify then return .notify
  if actual == r.write then return .write
  if actual == r.barrier then return .barrier
  if r.siblings.contains actual then none
  if [r.write.1, r.barrier.1, r.notify.1].contains name then return .conflict
  none

abbrev Table := MixedIO.Table Phase
abbrev Path (pair : Fn × Fn) (r : Rules) := MixedIO.Path pair (effect r)

def policy (r : Rules) : MixedIO.Policy Memory.Publication.Action Phase :=
  ⟨effect r, advance, .initial, .rejected, .sent⟩

abbrev verify (pair : Fn × Fn) (r : Rules) := MixedIO.verify pair (policy r)

variable {pair : Fn × Fn} {r : Rules} {table : Table}

theorem path_sound {lbl xs} (ok : verify pair r table = true) (path : Path pair r lbl xs) :
    (lbl, xs.foldl advance .initial) ∈ table :=
  MixedIO.path_sound ok path

/-- A return must have published. A notification must be ordered even
on a path that never returns. -/
def Safe (pair : Fn × Fn) (r : Rules) : Prop :=
  ∀ {lbl xs f b}, Path pair r lbl xs → f ∈ [pair.1, pair.2] → blockAt f lbl = some b →
    let full := xs ++ b.body.filterMap (effect r)
    (∀ v, b.term = .ret v → check full = true) ∧
    ∀ pre rest, full = pre ++ .notify :: rest → check (pre ++ [.notify]) = true

theorem verify_sound (ok : verify pair r table = true) : Safe pair r := by
  intro lbl xs f b path side atBlock
  have h := MixedIO.block_sound ok path side atBlock
  refine ⟨fun v ret => decide_eq_true (h.2 v ret), ?_⟩
  intro pre rest eq
  exact notify_prefix h.1 eq

def Refinement (pairs : List (Fn × Fn)) (pair : Fn × Fn) (r : Rules)
    (view : Stmt → Stmt := id) : Prop :=
  pair ∈ pairs ∧ Safe pair r ∧
  ∀ {lbl xs f b pre rest}, Path pair r lbl xs → f ∈ [pair.1, pair.2] →
    blockAt f lbl = some b → xs ++ b.body.filterMap (effect r) = pre ++ .notify :: rest →
    ∀ {Q : Platform} {N : Nat}
      (ctx : InstructionContext (Memory.platform (Interrupt.platform Q) .device))
      (ports : Interrupt.Ports (Memory.platform Q .device))
      (a : Lifecycle.Accounting (Memory.platform (Interrupt.platform Q) .device) N)
      (k : Target) (residual : List Assumption), AllAssumptionsHold residual →
      (AllAssumptionsHold residual → Lifecycle.Link (interleaveWith view ctx pairs false) a ∧
        Frame ports (interleaveWith view ctx pairs false) k) →
      Lifecycle.PublishedRead (interleaveWith view ctx pairs true) a k (pre ++ [.notify])

theorem refinement {pairs : List (Fn × Fn)}
    (h : StepRefinement view pairs) (member : pair ∈ pairs)
    (ok : verify pair r table = true) : Refinement pairs pair r view := by
  have safe : Safe pair r := verify_sound ok
  refine ⟨member, safe, ?_⟩
  intro lbl xs f b pre rest path side atBlock eq Q N ctx ports a k residual holds old
  refine Lifecycle.published_read ports a k residual holds ?_
    ((safe path side atBlock).2 pre rest eq)
  intro valid
  exact ⟨interleaved_link h ctx a residual valid (fun hs => (old hs).1),
    fun s l t step => (old valid).2 s l t (h ctx step)⟩

/-- One constant-size phase per field avoids enumerating combinations
of ready and pending fields at joins. Only exact sibling calls are skipped. -/
structure Descriptor where
  writes : List Pattern
  barrier : Pattern
  notify : Pattern

def Descriptor.focus (d : Descriptor) (x : Pattern) : Rules :=
  ⟨x, d.barrier, d.notify, d.writes⟩

def verifyDescriptor (pair : Fn × Fn) (d : Descriptor) (tables : List Table) : Bool :=
  !d.writes.isEmpty && d.writes.length == tables.length &&
    (d.writes.zip tables).all fun (x, t) => verify pair (d.focus x) t

/-- Keep the actual mixed walk until the notification site is fixed.
Different fields cannot use different predecessors to justify a doorbell. -/
inductive Walk (pair : Fn × Fn) : String → List Stmt → Prop where
  | entry : Walk pair "entry" []
  | edge {lbl : String} {f : Fn} {b : Block} :
      Walk pair lbl body → f ∈ [pair.1, pair.2] → blockAt f lbl = some b →
      dst ∈ MixedIO.successors b.term → Walk pair dst (body ++ b.body)

theorem Walk.project {body : List Stmt} (walk : Walk pair lbl body) (r : Rules) :
    Path pair r lbl (body.filterMap (effect r)) := by
  induction walk with
  | entry => exact .entry
  | edge _ side atBlock edge ih =>
    rw [List.filterMap_append]
    exact .edge ih side atBlock edge

def Descriptor.script (d : Descriptor) (prefixBody : List Stmt) (x : Pattern) :=
  prefixBody.filterMap (effect (d.focus x)) ++ [.notify]

def Descriptor.isNotify (d : Descriptor) (stmt : Stmt) : Bool :=
  match stmt.body with
  | .call call => match call.callee with
    | .fn name => (name, call.args) == d.notify
    | _ => false
  | _ => false

private theorem Descriptor.notify_effect {d : Descriptor} {stmt : Stmt}
    (hit : d.isNotify stmt = true) (x : Pattern) : effect (d.focus x) stmt = some .notify := by
  unfold isNotify at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  simp_all [effect, focus]

def DescriptorRefinement (pairs : List (Fn × Fn)) (pair : Fn × Fn) (d : Descriptor)
    (view : Stmt → Stmt := id) : Prop :=
  d.writes ≠ [] ∧ pair ∈ pairs ∧ (∀ x ∈ d.writes, Safe pair (d.focus x)) ∧
  ∀ {lbl body f b pre bell rest}, Walk pair lbl body → f ∈ [pair.1, pair.2] →
    blockAt f lbl = some b → b.body = pre ++ bell :: rest →
    d.isNotify bell = true →
    ∀ {Q : Platform} {N : Nat}
      (ctx : InstructionContext (Memory.platform (Interrupt.platform Q) .device))
      (ports : Interrupt.Ports (Memory.platform Q .device))
      (a : Lifecycle.Accounting (Memory.platform (Interrupt.platform Q) .device) N)
      (target : Pattern → Target) (residual : List Assumption), AllAssumptionsHold residual →
      (AllAssumptionsHold residual → Lifecycle.Link (interleaveWith view ctx pairs false) a ∧
        ∀ x ∈ d.writes, Frame ports (interleaveWith view ctx pairs false) (target x)) →
      Lifecycle.DescriptorSafe (interleaveWith view ctx pairs true) a d.writes target (d.script (body ++ pre))

theorem descriptor_refinement {pairs : List (Fn × Fn)} {d : Descriptor} {tables : List Table}
    (h : StepRefinement view pairs) (member : pair ∈ pairs)
    (ok : verifyDescriptor pair d tables = true) : DescriptorRefinement pairs pair d view := by
  simp only [verifyDescriptor, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, List.all_eq_true] at ok
  have safe : ∀ x ∈ d.writes, Safe pair (d.focus x) := by
    intro x hx
    rw [← List.map_fst_zip (Nat.le_of_eq ok.1.2)] at hx
    obtain ⟨⟨y, t⟩, mem, rfl⟩ := List.mem_map.mp hx
    exact verify_sound (ok.2 _ mem)
  refine ⟨by simpa using ok.1.1, member, safe, ?_⟩
  intro lbl body f b pre bell rest walk side atBlock splitAt hit Q N ctx ports a target residual holds old
  refine Lifecycle.descriptor_safe ports a residual holds ?_ ?_
  · intro valid
    exact ⟨interleaved_link h ctx a residual valid (fun hs => (old hs).1),
      fun x hx s l t step => (old valid).2 x hx s l t (h ctx step)⟩
  intro x hx
  apply (safe x hx (walk.project _) side atBlock).2
    ((body ++ pre).filterMap (effect (d.focus x))) (rest.filterMap (effect (d.focus x)))
  simp [splitAt, List.filterMap_append, Descriptor.notify_effect hit x]

end Publication

namespace Reception
open Solver.Machine Lifecycle.Reception

structure Rules where
  barrier : String × List Val
  read : String × List Val

def effect (r : Rules) (stmt : Stmt) : Option Op := do
  let .call call := stmt.body | none
  let .fn name := call.callee | return .conflict
  let actual := (name, call.args)
  if actual == r.barrier then return .barrier
  if actual == r.read then return .read
  if name == r.barrier.1 || name == r.read.1 then return .conflict
  none

inductive Phase where
  | initial | ready | rejected
  deriving DecidableEq

/-- Each selected load consumes its barrier. A loop must reestablish it. -/
def advance : Phase → Op → Phase
  | .initial, .barrier => .ready
  | .ready, .read => .initial
  | _, _ => .rejected

def policy (r : Rules) : MixedIO.Policy Op Phase :=
  ⟨effect r, advance, .initial, .rejected, .initial⟩

abbrev Path (pair : Fn × Fn) (r : Rules) := MixedIO.Path pair (effect r)

/-- Replay one path to exclude a missing load or a disconnected witness.
The universal safety proof checks all paths independently of this path. -/
def hits (r : Rules) (fn : Fn) (label : String) : List String → Bool
  | [] => match blockAt fn label with
    | some b => decide (.read ∈ b.body.filterMap (effect r))
    | none => false
  | dst :: rest => match blockAt fn label with
    | some b => decide (dst ∈ MixedIO.successors b.term) && hits r fn dst rest
    | none => false

variable {pair : Fn × Fn} {r : Rules} {table : MixedIO.Table Phase} {route : List String}

def HasRead (r : Rules) (f : Fn) : Prop :=
  ∃ lbl xs b, Path (f, f) r lbl xs ∧ blockAt f lbl = some b ∧ .read ∈ b.body.filterMap (effect r)

theorem hits_sound {f : Fn} {lbl xs}
    (path : Path (f, f) r lbl xs) (ok : hits r f lbl route = true) : HasRead r f := by
  induction route generalizing lbl xs with
  | nil =>
    cases h : blockAt f lbl with
    | none => simp [hits, h] at ok
    | some b => exact ⟨_, _, b, path, h, by simpa [hits, h] using ok⟩
  | cons dst rest ih =>
    cases h : blockAt f lbl with
    | none => simp [hits, h] at ok
    | some b =>
      simp [hits, h] at ok
      exact ih (.edge path (List.mem_cons_self ..) h ok.1) ok.2

def verify (pair : Fn × Fn) (r : Rules) (table : MixedIO.Table Phase) (route : List String) : Bool :=
  MixedIO.verify pair (policy r) table && [pair.1, pair.2].all fun f => hits r f "entry" route

theorem read_prefix {pre rest : List Op}
    (safe : (pre ++ .read :: rest).foldl advance .initial ≠ .rejected) :
    ∃ prior, pre = prior ++ [.barrier] := by
  have sticky (ys : List Op) : ys.foldl advance .rejected = .rejected := by
    induction ys with
    | nil => rfl
    | cons a _ ih => cases a <;> exact ih
  rw [List.foldl_append, List.foldl_cons] at safe
  have ready : pre.foldl advance .initial = .ready := by
    cases h : pre.foldl advance .initial <;> simp [h, advance, sticky] at safe ⊢
  cases rev : pre.reverse with
  | nil => simp [List.reverse_eq_nil_iff.mp rev] at ready
  | cons op tail =>
    have eq : pre = tail.reverse ++ [op] := by simpa using congrArg List.reverse rev
    rw [eq, List.foldl_append, List.foldl_cons, List.foldl_nil] at ready
    cases h : tail.reverse.foldl advance .initial <;> cases op <;> simp [h, advance] at ready
    exact ⟨_, eq⟩

def Safe (pair : Fn × Fn) (r : Rules) : Prop :=
  ∀ {lbl xs f b}, Path pair r lbl xs → f ∈ [pair.1, pair.2] → blockAt f lbl = some b →
    let full := xs ++ b.body.filterMap (effect r)
    (∀ v, b.term = .ret v → full.foldl advance .initial = .initial) ∧
    ∀ pre rest, full = pre ++ .read :: rest → ∃ prior, pre = prior ++ [.barrier]

theorem verify_sound (ok : verify pair r table route = true) : Safe pair r := by
  intro lbl xs f b path side atBlock
  have h := MixedIO.block_sound (Bool.and_eq_true_iff.mp ok).1 path side atBlock
  refine ⟨h.2, ?_⟩
  intro pre rest eq
  apply read_prefix (rest := rest)
  rw [← eq]
  exact h.1

def Refinement (pairs : List (Fn × Fn)) (pair : Fn × Fn) (r : Rules)
    (view : Stmt → Stmt := id) : Prop :=
  pair ∈ pairs ∧ (∀ f ∈ [pair.1, pair.2], HasRead r f) ∧ Safe pair r ∧
  ∀ {lbl xs f b pre rest}, Path pair r lbl xs → f ∈ [pair.1, pair.2] →
    blockAt f lbl = some b → xs ++ b.body.filterMap (effect r) = pre ++ .read :: rest →
  ∀ {Q : Platform} {m : Memory.MemoryModel} {N : Nat}
    (ctx : InstructionContext (System Q m)) (ports : Interrupt.Ports (Memory.platform Q m))
    (a : Lifecycle.Accounting (System Q m) N) (pending : MachineState (System Q m) → List Transfer)
    (spec : DeviceSpec) (actual : spec.State → DeviceEvent → spec.State → Prop)
    (residual : List Assumption),
    AllAssumptionsHold (spec.assumption actual :: residual) →
    (AllAssumptionsHold (spec.assumption actual :: residual) →
      Implementation (interleaveWith view ctx pairs false) ports a pending) →
    HandlerSafe (interleaveWith view ctx pairs true) ports a pending (pre ++ [.read])

theorem refinement {pairs : List (Fn × Fn)}
    (h : StepRefinement view pairs) (member : pair ∈ pairs)
    (ok : verify pair r table route = true) : Refinement pairs pair r view := by
  have safe : Safe pair r := verify_sound ok
  refine ⟨member, ?_, safe, ?_⟩
  · intro f side
    exact hits_sound .entry (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 f side)
  intro lbl xs f b pre rest path side atBlock eq Q m N ctx ports a pending spec actual residual holds old
  obtain ⟨prior, rfl⟩ := (safe path side atBlock).2 pre rest eq
  refine @handler_safe Q m N (interleaveWith view ctx pairs true) ports a pending _ _ holds ?_
    ⟨prior, by simp⟩
  intro valid
  exact ⟨interleaved_link h ctx a _ valid (fun ok => (old ok).link),
    fun s l t step => (old valid).irq s l t (h ctx step),
    fun s l t step => (old valid).memory s l t (h ctx step)⟩

end Reception
end Klean.Llvm
