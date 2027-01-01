import Solver.Llvm.Effect

/-!
Symbolic private executions. Expressions are shallow embeddings in Lean over
an arbitrary input type (e.g. a product of bitvectors, bytes and freeze choices).
Compiling a block composes register and byte updates before any input is supplied.
Successors are lazy so replay of a single path never expands sibling subtrees.
A failed guard, unsupported operation or exhausted budget cannot certify a path.
-/
namespace Klean.Llvm.Symbolic
open Effect

variable {ι : Type}

/-- A symbolic state can fail, independently of whether a register is poison. -/
abbrev State (ι : Type) := ι → Option Rt

/-- Project a defined register at the observation width. -/
def register (s : State ι) (name : String) (w : Nat) (i : ι) : Option (BitVec w) := do
  let r ← s i
  return BitVec.ofNat w (← evalVal r w (.reg name))

def step (s : State ι) (st : Stmt) : State ι := fun i => do
  let r ← s i
  guard (internal r st.body)
  applyInstr r st.result st.body

/-- Instantiate the composed SSA updates, including the predecessor snapshot
for phi and the byte initialization and poison maps for private allocations. -/
theorem fold_eq (body : List Stmt) (s : State ι) (i : ι) :
    body.foldl step s i = (s i).bind (fun r => runInternal r body) := by
  induction body generalizing s with
  | nil => simp [runInternal]
  | cons st rest ih =>
    rw [List.foldl_cons, ih]
    cases h : s i with
    | none => simp [step, h]
    | some r => simp [step, h, runInternal, Option.bind_assoc]

theorem register_eq (body : List Stmt) (s : State ι) (i : ι) (name : String) (w : Nat) :
    register (body.foldl step s) name w i = (do
      let t ← runInternal (← s i) body
      return BitVec.ofNat w (← evalVal t w (.reg name))) := by
  simp [register, fold_eq, Option.bind_assoc]

abbrev Result := Frame × Scalar

inductive Tree (ι : Type) where
  | leaf (result : ι → Option Result)
  | fork (test : ι → Option Bool) (next : Bool → Tree ι)

def Tree.eval (i : ι) : Tree ι → Option Result
  | .leaf out => out i
  | .fork test next => (test i).bind fun b => (next b).eval i

/-- First-match dispatch, including the default and the empty table.
Even an empty switch must consume its selector. -/
def dispatch (key : ι → Option Word) (jump : String → Tree ι) (fallback : String) :
    List Case → Tree ι
  | [] => .fork (fun i => (key i).map fun _ => true) fun _ => jump fallback
  | c :: cs => .fork (fun i => (key i).map fun w => mask 64 c.value == w)
      fun hit => if hit then jump c.target else dispatch key jump fallback cs

theorem dispatch_eq (key : ι → Option Word) (jump : String → Tree ι)
    (fallback : String) (cs : List Case) (i : ι) :
    (dispatch key jump fallback cs).eval i = (key i).bind fun w =>
      (jump (((cs.find? fun c => mask 64 c.value == w).map Case.target).getD fallback)).eval i := by
  induction cs with
  | nil => cases h : key i <;> simp [dispatch, Tree.eval, h]
  | cons c cs ih =>
    cases h : key i with
    | none => simp [dispatch, Tree.eval, h]
    | some w =>
      cases eq : mask 64 c.value == w <;>
        simp [dispatch, Tree.eval, h, List.find?, eq, ih]

def exitTree (f : Fn) (blk : Block) (s : State ι) (jump : String → Tree ι) : Tree ι :=
  match blk.term with
  | .ret v => .leaf fun i => do
    let r ← s i
    let x ← match v with
      | some a => evalScalar r f.ret.bits a
      | none => some (.word 0)
    return (⟨f, { blk with body := [] }, r⟩, x)
  | .br t => jump t
  | .cbr c t e => .fork (fun i => do return (← evalVal (← s i) 1 c) != 0)
      fun b => jump (if b then t else e)
  | .switch v d cs => dispatch (fun i => do evalVal (← s i) 64 v) jump d cs
  | .callbr .. | .unreachable => .leaf fun _ => none

/-- No fallback semantics for placeholder operations in an extracted body. -/
def supported (st : Stmt) : Bool :=
  match st.body with
  | .extram .. | .insertvalue .. => false
  | _ => true

def compile (f : Fn) : Nat → String → State ι → Tree ι
  | 0, _, _ => .leaf fun _ => none
  | fuel + 1, label, s =>
    match f.blocks.find? (fun b => b.label == label) with
    | none => .leaf fun _ => none
    | some blk =>
      if blk.body.all supported then
        let out := blk.body.foldl step s
        exitTree f blk out fun dest =>
          compile f fuel dest (fun i => (out i).map (·.arrive blk.label))
      else .leaf fun _ => none

def summarize (f : Fn) (fuel : Nat) (args : ι → List Word) (init : ι → Rt) : Tree ι :=
  compile f fuel "entry" fun i => some (entryState f (args i) (init i))

private theorem exit_sound (f : Fn) (blk : Block) (s : State ι)
    (jump : String → Tree ι) (i : ι) (fuel : Nat) (res : Result)
    (next : ∀ dest, (jump dest).eval i = some res →
      (s i).bind (fun t => runLocalFrame f fuel (t.arrive blk.label) dest) = some res)
    (ok : (exitTree f blk s jump).eval i = some res) :
    (do
      guard (localTerm blk.term)
      let t ← s i
      match ← finish t f.ret blk.term with
      | .done x => pure (⟨f, { blk with body := [] }, t⟩, x)
      | .jump dest => runLocalFrame f fuel (t.arrive blk.label) dest) = some res := by
  cases e : blk.term with
  | br t => simpa [finish, localTerm, guard] using next t (by simpa [exitTree, e] using ok)
  | ret v =>
    cases v <;> simpa [exitTree, Tree.eval, finish, localTerm, guard, e,
      Option.bind_assoc] using ok
  | callbr | unreachable => simp [exitTree, Tree.eval, e] at ok
  | cbr c t u =>
    simp only [exitTree, e, Tree.eval, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, ⟨r, hr, w, hw, rfl⟩, path⟩ := ok
    simpa [localTerm, guard, finish, hr, hw] using next _ path
  | switch v d cs =>
    simp only [exitTree, e, dispatch_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨w, ⟨r, hr, hw⟩, path⟩ := ok
    simpa [localTerm, guard, finish, hr, hw] using next _ path

theorem compile_sound (f : Fn) (fuel : Nat) (label : String) (s : State ι)
    (i : ι) {res : Result} (ok : (compile f fuel label s).eval i = some res) :
    (s i).bind (fun r => runLocalFrame f fuel r label) = some res := by
  induction fuel generalizing label s with
  | zero => simp [compile, Tree.eval] at ok
  | succ fuel ih =>
    rw [compile] at ok
    split at ok
    · contradiction
    next blk found =>
      split at ok
      · have path := exit_sound f blk (blk.body.foldl step s) _ i fuel res
          (fun dest h => by
            have tail := ih dest _ h
            cases e : blk.body.foldl step s i <;> simp [e] at tail ⊢
            exact tail) ok
        rw [fold_eq] at path
        cases h : s i <;> simp [runLocalFrame, found, h] at path ⊢
        exact path
      · contradiction

/-- A total specification over a family of inputs. Failure is never a
vacuous proof. The caller can require a defined return and inspect every
byte in the private frame before the machine discards it. -/
def Valid (tree : Tree ι) (pre : ι → Prop) (post : ι → Rt → Scalar → Prop) : Prop :=
  ∀ i, pre i → ∃ frame v, tree.eval i = some (frame, v) ∧ post i frame.rt v

theorem scalar {f : Fn} {fuel : Nat} {args : ι → List Word} {init : ι → Rt}
    {pre post} (h : Valid (summarize f fuel args init) pre post) (i : ι) (hi : pre i) :
    ∃ frame v, runLocalFrame f fuel (entryState f (args i) (init i)) = some (frame, v) ∧
      runEntryValue f fuel (args i) (init i) = some v ∧ post i frame.rt v := by
  obtain ⟨frame, v, ok, result⟩ := h i hi
  have run : runLocalFrame f fuel (entryState f (args i) (init i)) = some (frame, v) :=
    compile_sound _ _ _ _ i ok
  exact ⟨frame, v, run, runFn_of_frame run, result⟩

open Solver.Core Solver.Machine Effect.Hardware in
/-- Private blocks require a valid non-escaping allocation binding. The
statement exhibits a machine execution, not termination under interference. -/
theorem machine_path {f : Fn} {fuel : Nat} {args : ι → List Word} {init : ι → Rt}
    {pre post} (h : Valid (summarize f fuel args init) pre post) (i : ι) (hi : pre i)
    {p : Platform} {d : DeviceSpec} (b : Binding) (c : CpuId) (s : System p d)
    (pc : enter f (args i) (init i) = some (s.cpus c).control) :
    ∃ final v n, post i final.rt v ∧ runEntryValue f fuel (args i) (init i) = some v ∧
      Steps (Hardware.machine p d b) s (List.replicate n .tau)
        (setControl (p := DMA.platform p d) s c (.running final)) ∧
      (Hardware.machine p d b).step (setControl (p := DMA.platform p d) s c (.running final))
        .tau (setControl (p := DMA.platform p d) s c (.halted v)) := by
  obtain ⟨final, v, checked, result, spec⟩ := scalar h i hi
  obtain ⟨blk, n, found, path⟩ := frame_path (p := p) (d := d) b c f checked
  simp only [enter, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq] at pc
  exact ⟨final, v, n, spec, result, path s pc.symm⟩

def Holds (i : ι) (post : Rt → Scalar → Prop) (tree : Tree ι) : Prop :=
  ∃ frame v, tree.eval i = some (frame, v) ∧ post frame.rt v

theorem branch {i : ι} {post : Rt → Scalar → Prop} {test : ι → Option Bool}
    {next : Bool → Tree ι} {cond : Bool} (ok : test i = some cond)
    (yes : cond = true → Holds i post (next true))
    (no : cond = false → Holds i post (next false)) : Holds i post (.fork test next) := by
  cases cond <;> simp [Holds, Tree.eval, ok] at * <;> assumption

theorem leaf {i : ι} {post : Rt → Scalar → Prop} {out : ι → Option Result}
    {frame : Frame} {v : Scalar} (ok : out i = some (frame, v)) (result : post frame.rt v) :
    Holds i post (.leaf out) := ⟨_, _, ok, result⟩

theorem all_paths {tree : Tree ι} {pre : ι → Prop} {post : ι → Rt → Scalar → Prop}
    (paths : ∀ i, pre i → Holds i (post i) tree) : Valid tree pre post := paths

theorem signed_cast {w v : Nat} (x : BitVec w) :
    mask v (signedOf w x.toNat) = (x.signExtend v).toNat := by
  rw [BitVec.signExtend, BitVec.toNat_ofInt, BitVec.toInt_eq_msb_cond,
    BitVec.msb_eq_decide]
  simp [signedOf, mask, ← Nat.not_lt]

theorem unsigned_cast {w v : Nat} (x : BitVec w) :
    maskU v x.toNat = (x.setWidth v).toNat := (BitVec.toNat_setWidth v x).symm

theorem byte {m : Mem} {b j : Nat} {x y : UInt8}
    (ok : m.readByte b j = some x) (eq : x.toNat = y.toNat) : m.readByte b j = some y := by
  rw [ok, UInt8.toNat_inj.mp eq]

/-- Specialize the transfer functions on symbolic arguments, splitting the
decision tree in the kernel. End each path with scalar or byte equalities.
Unhandled proof obligations are exposed to the caller. -/
macro "llvm_paths" : tactic => `(tactic|
  (apply all_paths
   intro i hi
   repeat' first
     | contradiction
     | refine branch (by rfl) ?_ ?_ <;> intro guardEq
     | refine leaf (by rfl) ?_
     | apply And.intro
     | refine byte (by rfl) ?_
   all_goals try simp only [Function.comp_apply, signed_cast, unsigned_cast]
   all_goals try simp [Word, Bits, mask, maskU, evalZext, evalTrunc, Ty.bits,
     OverflowOp.overflow, OverflowOp.wrapped] at *
   all_goals try simp only [Scalar.freeze, Rt.bindResult, Rt.setPair, Rt.set, entryState, Rt.arrive]
   all_goals try simp [-Int.natCast_emod, -Int.natCast_ediv, Word, Bits,
     Scalar.map, deferred.eq_1, Scalar.concrete, signedOf, evalTrunc, evalBinop,
     BitVec.toNat_ofNat, mask, maskU, Ty.bits, BitVec.toNat_add, BitVec.toNat_sub,
     BitVec.toNat_mul, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_or,
     BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.msb_eq_decide,
     UInt8.toNat_ofNat, Nat.and_comm, Nat.or_comm, Nat.xor_comm, Nat.add_comm]
   all_goals try simp (disch := omega) only [Nat.mod_mod, Nat.mod_eq_of_lt,
     ite_eq_left, ite_eq_right, Option.map_some, Option.getD_some, Option.isSome_some]
   all_goals first | rfl | (solve | simp [*]) | omega | skip))

end Klean.Llvm.Symbolic
