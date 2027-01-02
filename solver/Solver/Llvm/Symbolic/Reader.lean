import Solver.Llvm.Symbolic.Closed
import Solver.Llvm.Address
import Solver.Llvm.Private

/-! Private integer fields on paths through real call bodies. A plan names
one parameter or global and lists byte offsets with integer bit widths.
The pointer stays outside the scalar masks: a block ID need not fit in 64 bits.
All imported bodies must pass the scalar closure check. -/
namespace Klean.Llvm.Symbolic.Reader
open Effect Closed Klean.Llvm.Symbolic.Call

structure Plan where
  base : String
  global : Bool
  fields : List (Nat × Nat)

def Plan.root (p : Plan) : Val := if p.global then .glob p.base else .reg p.base

def Plan.matchesBase (p : Plan) : Val → Bool
  | .reg n => !p.global && n == p.base
  | .glob n => p.global && n == p.base
  | _ => false

def Plan.fresh (p : Plan) (n : Option String) : Bool := p.global || n != some p.base

/-- The memory part of a reader contract. Offsets cannot carry into
another block. The initialized bytes may have arbitrary contents. -/
def Ready (p : Plan) (m : Mem) (ptr : Word) : Prop :=
  blockOf ptr ≠ 0 ∧ ∀ d w, (d, w) ∈ p.fields →
    let n := ofsOf ptr + d
    n < 2 ^ 64 ∧ n < m.size (blockOf ptr) ∧
      (m.loadLE (blockOf ptr) n (typeSize (.i w))).isSome = true ∧
      m.hasPoison (blockOf ptr) n (typeSize (.i w)) = false

structure FrameAt (p : Plan) (m : Mem) (ptr : Word) (r : Rt) : Prop where
  mem : r.mem = m
  privateBlock : blockOf ptr ∈ r.privateBlocks
  baseValue : (if p.global then some (Scalar.word (r.globalAddr p.base)) else r.get p.base) =
    some (.word ptr)

variable {p : Plan} {m : Mem} {ptr : Word} {r t : Rt} {name : Option String}

private theorem root_eq {v} (h : p.matchesBase v = true) : v = p.root := by
  cases v <;> cases hg : p.global <;> simp [Plan.matchesBase, Plan.root, hg] at h ⊢
  all_goals assumption

private theorem FrameAt.addr (fr : FrameAt p m ptr r) :
    evalScalar r 64 p.root = some (.word ptr) := by
  cases hg : p.global <;> simpa [Plan.root, hg, evalScalar] using fr.baseValue

private theorem FrameAt.bindResult (fr : FrameAt p m ptr r) (fresh : p.fresh name = true)
    (x : Scalar) : FrameAt p m ptr (r.bindResult name x) := by
  cases name with
  | none => exact fr
  | some n =>
    refine ⟨fr.mem, fr.privateBlock, ?_⟩
    have eq := fr.baseValue
    cases hg : p.global
    · simp [Plan.fresh, hg] at fresh
      simpa [hg, Rt.bindResult, get_set, Ne.symm fresh] using eq
    · simpa [hg, Rt.bindResult, Rt.set] using eq

private def pureOp : Instr → Bool
  | .store .. | .alloca .. => false
  -- A lifetime marker forgets a block, which may be the one the frame holds.
  | .call c => (lifetimeMarker c).isNone
  | _ => true

private theorem FrameAt.apply (fr : FrameAt p m ptr r) (fresh : p.fresh name = true)
    {i : Instr} (ok : pureOp i = true) (run : applyInstr r name i = some t) :
    FrameAt p m ptr t := by
  have lift : ∀ {α : Type} {o : Option α} {f : α → Option Rt},
      (∀ x u, f x = some u → FrameAt p m ptr u) →
      ∀ u, o.bind f = some u → FrameAt p m ptr u := by
    intro α o f h u eq
    obtain ⟨x, -, step⟩ := Option.bind_eq_some_iff.mp eq
    exact h x u step
  have done_ : ∀ {x : Rt}, FrameAt p m ptr x → ∀ u, some x = some u → FrameAt p m ptr u :=
    fun h _ eq => Option.some.inj eq ▸ h
  have none_ : ∀ u, none = some u → FrameAt p m ptr u := fun _ h => nomatch h
  suffices ∀ u, applyInstr r name i = some u → FrameAt p m ptr u from this t run
  cases i
  case insertvalue src insert idx =>
    intro u hu
    simp only [applyInstr, Option.bind_eq_bind] at hu
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.mp hu
    have hmem : u.mem = r.mem := Rt.insertPair_mem ht
    have hregs : u.regs = r.regs := Rt.insertPair_regs ht
    have hpriv : u.privateBlocks = r.privateBlocks := Rt.insertPair_privateBlocks ht
    have haddr : u.globalAddr = r.globalAddr := Rt.insertPair_globalAddr ht
    refine ⟨hmem ▸ fr.mem, ?_, ?_⟩
    · rw [hpriv]; exact fr.privateBlock
    · simp only [Rt.get, hregs, haddr]; exact fr.baseValue
  all_goals
    first
      | contradiction
      | (simp only [applyInstr, Option.bind_eq_bind, Option.pure_def]
         try simp only [pureOp, Option.isNone_iff_eq_none] at ok
         try simp only [ok]
         repeat' first
           | refine lift fun _ => ?_
           | refine done_ ?_
           | exact none_
           | split
         all_goals first
           | exact fr.bindResult fresh _
           | exact fr
           | refine ⟨fr.mem, fr.privateBlock, fr.baseValue⟩
           | refine ⟨(fr.bindResult fresh _).mem, (fr.bindResult fresh _).privateBlock,
               (fr.bindResult fresh _).baseValue⟩)

private theorem FrameAt.receive (fr : FrameAt p m ptr r) (fresh : p.fresh name = true)
    {ret v} (run : Call.receive r name ret v = some t) : FrameAt p m ptr t := by
  unfold Call.receive at run
  split at run <;> try split at run
  all_goals cases run
  all_goals first | exact fr | exact fr.bindResult fresh _

variable {env prog : String → Option Fn} {calls : Calls} {a out : Abs} {Q : Rt → Prop}

private theorem scalar_step (provides : Provides env prog calls) (mono : calls.Mono)
    {s : Stmt} {rest} (fr : FrameAt p m ptr r) (fresh : p.fresh s.result = true)
    (pure_ : pureOp s.body = true) (ok : Closed.step env a s = some out) (h : Closed.Holds a r)
    (k : ∀ u, Closed.Holds out u → FrameAt p m ptr u → Body prog calls u rest Q) :
    Body prog calls r (s :: rest) Q := by
  have one := step_sound (rest := []) (Q := Closed.Holds out) provides ok h (fun _ hu => hu)
  simp only [Body] at one ⊢
  generalize site s.body = v at one ⊢
  rcases v with _ | ⟨n, call⟩
  · obtain ⟨priv, u, run, ht⟩ := one
    exact ⟨priv, u, run, k u ht (fr.apply fresh pure_ run)⟩
  · obtain ⟨g, args, found, passed, width, ret⟩ := one
    refine ⟨g, args, found, passed, width, mono _ _ _ _ ?_ ret⟩
    exact fun v ⟨u, got, ht⟩ => ⟨u, got, k u ht (fr.receive fresh got)⟩

private theorem read_step {v : Val} {d w align : Nat} {rest : List Stmt}
    (ready : Ready p m ptr) (fr : FrameAt p m ptr r) (h : Closed.Holds a r)
    (field : (d, w) ∈ p.fields) (fresh : p.fresh name = true)
    (addr : evalVal r 64 v = some (ptrOf (blockOf ptr) (ofsOf ptr + d)))
    (k : ∀ u, Closed.Holds (Closed.bind a name (full w)) u → FrameAt p m ptr u →
      Body prog calls u rest Q) :
    Body prog calls r (⟨name, .load (.i w) v align⟩ :: rest) Q := by
  obtain ⟨small, _, load, clean⟩ := ready.2 d w field
  obtain ⟨x, read⟩ := Option.isSome_iff_exists.mp load
  have private_ : internal r (.load (.i w) v align) = true := by
    simp [internal, privatePtr, addr, Address.blockOf_ptrOf _ small, ready.1, fr.privateBlock]
  have step : applyInstr r name (.load (.i w) v align) =
      some (r.bindResult name (.word (maskU w x))) := by
    simp [applyInstr, addr, Address.blockOf_ptrOf _ small, Address.ofsOf_ptrOf _ small,
      fr.mem, read, clean, Ty.bits]
  exact ⟨private_, _, step, k _ (h.bind _ (within_full (maskU_lt w x))) (fr.bindResult fresh _)⟩

private theorem gep_step {tmp : String} {d w align : Nat} {rest : List Stmt}
    (ready : Ready p m ptr) (fr : FrameAt p m ptr r) (h : Closed.Holds a r)
    (field : (d, w) ∈ p.fields) (fresh : p.fresh name = true)
    (free : p.fresh (some tmp) = true)
    (k : ∀ u, Closed.Holds (Closed.bind a name (full w)) u →
      FrameAt p m ptr u → Body prog calls u rest Q)
    (unused : a.regs.lookup tmp = none) :
    Body prog calls r (⟨some tmp, .gep (.i 8) p.root [⟨.i 64, .int 64 d⟩]⟩ ::
      ⟨name, .load (.i w) (.reg tmp) align⟩ :: rest) Q := by
  obtain ⟨small, inside, _⟩ := ready.2 d w field
  have found : ∃ blk, r.mem.block? (blockOf ptr) = some blk ∧
      ofsOf ptr + d < blk.bytes.length := by
    rw [fr.mem]
    unfold Mem.size Mem.bytesOf at inside
    split at inside
    · simp at inside
    · exact ⟨_, by assumption, inside⟩
  obtain ⟨blk, existsBlock, size⟩ := found
  have path : Address.path (.i 8) r 0 (.i 8) [⟨.i 64, .int 64 d⟩] = some (d : Int) := by
    simp [Address.path_element, idxVal, show allocSize (.i 8) = 1 by decide]
  have walked := Address.defined path ready.1 existsBlock (by simp) size small
  have step := Address.apply_gep (res := some tmp) (xs := [.word (mask 64 d)]) fr.addr
    (by rfl) (by rfl) walked
  refine ⟨rfl, _, step, read_step ready (fr.bindResult free _) ?_ field fresh ?_ k⟩
  · refine ⟨h.pred, ?_, ?_⟩
    · intro n mask found
      have ne : n ≠ tmp := by
        intro same
        rw [same, unused] at found
        contradiction
      simpa [Rt.bindResult, get_set, ne] using h.regs n mask found
    · have old := h.phi
      cases eq : a.phi <;> simpa [eq, Rt.bindResult, Rt.set, Typed, Rt.get] using old
  · simp [evalVal, evalScalar, Rt.bindResult, get_set, Scalar.concrete]

def scan (env : String → Option Fn) (p : Plan) (a : Abs) : List Stmt → Option Abs
  | [] => some a
  | ⟨some tmp, .gep (.i 8) base [⟨.i 64, .int 64 d⟩]⟩ ::
      ⟨name, .load (.i w) (.reg addr) _⟩ :: rest =>
    if p.matchesBase base && tmp == addr && decide (0 ≤ d) && (a.regs.lookup tmp).isNone &&
        p.fresh (some tmp) && p.fresh name && decide ((d.toNat, w) ∈ p.fields) then
      scan env p (Closed.bind a name (full w)) rest
    else none
  | ⟨name, .load (.i w) base _⟩ :: rest =>
    if p.matchesBase base && p.fresh name && decide ((0, w) ∈ p.fields) then
      scan env p (Closed.bind a name (full w)) rest
    else none
  | s :: rest =>
    if p.fresh s.result && pureOp s.body then
      (Closed.step env a s).bind fun next => scan env p next rest
    else none

private theorem scan_sound (provides : Provides env prog calls) (mono : calls.Mono)
    (ready : Ready p m ptr) {stmts} (ok : scan env p a stmts = some out)
    (h : Closed.Holds a r) (fr : FrameAt p m ptr r)
    (k : ∀ u, Closed.Holds out u → FrameAt p m ptr u → Q u) :
    Body prog calls r stmts Q := by
  induction a, stmts using scan.induct p generalizing r with
  | case1 =>
    simp only [scan, Option.some.injEq] at ok
    subst out
    exact k _ h fr
  | case2 a tmp base d name w addr align rest test ih =>
    rw [scan, ite_eq_left test] at ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at test
    obtain ⟨⟨⟨⟨⟨⟨root, rfl⟩, pos⟩, unused⟩, free⟩, fresh⟩, field⟩ := test
    rw [root_eq root, ← Int.toNat_of_nonneg pos]
    exact gep_step ready fr h field fresh free (fun _ typed keeps => ih ok typed keeps) unused
  | case3 _ _ _ _ _ _ _ _ _ test => rw [scan, ite_eq_right test] at ok; contradiction
  | case4 a name w base align rest test ih =>
    rw [scan, ite_eq_left test] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    obtain ⟨⟨root, fresh⟩, field⟩ := test
    rw [root_eq root]
    exact read_step ready fr h field fresh
      (by simp [evalVal, fr.addr, Scalar.concrete, Address.ptrOf_eta])
      (fun _ typed keeps => ih ok typed keeps)
  | case5 _ _ _ _ _ _ test => rw [scan, ite_eq_right test] at ok; contradiction
  | case6 a s rest ngep nload test ih =>
    rw [scan.eq_4 _ _ _ _ _ ngep nload, ite_eq_left test] at ok
    obtain ⟨mid, first, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨fresh, pure_⟩ := Bool.and_eq_true_iff.mp test
    exact scalar_step provides mono fr fresh pure_ first h
      (fun _ typed keeps => ih mid tail typed keeps)
  | case7 a s rest ngep nload test =>
    rw [scan.eq_4 _ _ _ _ _ ngep nload, ite_eq_right test] at ok
    contradiction

def check (deps : List Fn) (p : Plan) (f : Fn) : Bool :=
  walkWith (scan (find (select deps)) p) f f.blocks.length ⟨"", [], none⟩ "entry"

/-- Execute all direct imports from the selected definitions. The return
word fits the signature and the entire private memory remains available. -/
def Returns (deps : List Fn) (p : Plan) (f : Fn) : Prop :=
  ∀ (prog : String → Option Fn), (∀ n g, find (select deps) n = some g → prog n = some g) →
    ∀ (init : String → List Word → Rt) (args : List Word) (r : Rt) (ptr : Word),
    Ready p r.mem ptr → FrameAt p r.mem ptr (entryState f args r) →
    ∃ depth, Wp prog (linked prog init depth) f
      f.blocks.length (entryState f args r) "entry"
      (fun t v => FrameAt p r.mem ptr t ∧ (signature f).post args v)

theorem verified {deps p f} (ok : check deps p f = true) : Returns deps p f := by
  intro prog extends_ init args r ptr ready fr
  let done := select deps
  have provides : Provides (find done) prog (assume (contracts done)) := by
    intro n g found
    exact ⟨extends_ n g found, fun _ _ fits post => ⟨signature g, by simp [contracts, found], trivial, fits, post⟩⟩
  have move : ∀ u label, FrameAt p r.mem ptr u → FrameAt p r.mem ptr (u.arrive label) :=
    fun _ _ h => ⟨h.mem, h.privateBlock, h.baseValue⟩
  exact composition ((select_ordered deps).dischargesIn init extends_)
    (walkWith_sound move (scan_sound provides (assumeWhen_mono _ _) ready) ok
      ⟨rfl, by simp [Typed], rfl⟩ fr)

end Klean.Llvm.Symbolic.Reader
