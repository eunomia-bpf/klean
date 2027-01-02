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

private theorem FrameAt.havoc (fr : FrameAt p m ptr r) (fresh : p.fresh name = true) :
    FrameAt p m ptr (r.havoc name) := by
  have hb := fr.bindResult fresh (Scalar.ofChoice (r.choices r.cursor))
  unfold Rt.havoc
  exact ⟨hb.mem, hb.privateBlock, hb.baseValue⟩

private def pureOp : Instr → Bool
  | .store .. | .alloca .. => false
  -- A lifetime marker forgets a block, which may be the one the frame holds.
  -- A memory intrinsic may write it.
  | .call c => (lifetimeMarker c).isNone && (memCall c).isNone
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
    cases found : r.insertPair src x idx name with
    | some u =>
      rw [found] at ht
      obtain ⟨rfl⟩ := Option.some.inj ht
      have hmem : u.mem = r.mem := Rt.insertPair_mem found
      have hregs : u.regs = r.regs := Rt.insertPair_regs found
      have hpriv : u.privateBlocks = r.privateBlocks := Rt.insertPair_privateBlocks found
      have haddr : u.globalAddr = r.globalAddr := Rt.insertPair_globalAddr found
      refine ⟨hmem ▸ fr.mem, ?_, ?_⟩
      · rw [hpriv]; exact fr.privateBlock
      · simp only [Rt.get, hregs, haddr]; exact fr.baseValue
    | none =>
      rw [found] at ht
      obtain ⟨rfl⟩ := Option.some.inj ht
      exact fr.havoc fresh
  all_goals
    first
      | contradiction
      | (simp only [applyInstr, Option.bind_eq_bind, Option.pure_def]
         try simp only [pureOp, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
         try simp only [ok]
         repeat' first
           | refine lift fun _ => ?_
           | refine done_ ?_
           | exact none_
           | split
         all_goals first
           | (simp_all; done)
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
    {s : Stmt} {rest} (pure_ : pureOp s.body = true) (ok : Closed.step env a s = some out) (h : Closed.Holds a r)
    (k : ∀ u, Closed.Holds out u →
      (∀ {p : Plan} {m ptr}, FrameAt p m ptr r → p.fresh s.result = true → FrameAt p m ptr u) →
      Body prog calls u rest Q) :
    Body prog calls r (s :: rest) Q := by
  have one := step_sound (rest := []) (Q := Closed.Holds out) provides ok h (fun _ hu => hu)
  simp only [Body] at one ⊢
  generalize site s.body = v at one ⊢
  rcases v with _ | ⟨n, call⟩
  · obtain ⟨priv, u, run, ht⟩ := one
    exact ⟨priv, u, run, k u ht (fun fr fresh => fr.apply fresh pure_ run)⟩
  · obtain ⟨g, args, found, passed, width, ret⟩ := one
    refine ⟨g, args, found, passed, width, mono _ _ _ _ ?_ ret⟩
    exact fun v ⟨u, got, ht⟩ => ⟨u, got, k u ht (fun fr fresh => fr.receive fresh got)⟩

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

private theorem bind_pointer {tmp : String} (h : Closed.Holds a r)
    (unused : a.regs.lookup tmp = none) (x : Word) :
    Closed.Holds a (r.bindResult (some tmp) (.word x)) := by
  refine ⟨h.pred, ?_, ?_⟩
  · intro n mask found
    have ne : n ≠ tmp := by
      intro same
      rw [same, unused] at found
      contradiction
    simpa [Rt.bindResult, get_set, ne] using h.regs n mask found
  · have old := h.phi
    cases eq : a.phi <;> simpa [eq, Rt.bindResult, Rt.set, Typed, Rt.get] using old

private theorem literalIndex_nat {d : Nat} (short : d < 2 ^ 63) :
    literalIndex 64 d = d := by
  have small : mask 64 d = d := Address.mask_of_lt (Nat.lt_trans short (by decide))
  rw [literalIndex, small, signedOf, if_pos short]

private theorem gep_step {tmp : String} {d w align : Nat} {rest : List Stmt}
    (ready : Ready p m ptr) (fr : FrameAt p m ptr r) (h : Closed.Holds a r)
    (field : (d, w) ∈ p.fields) (fresh : p.fresh name = true)
    (free : p.fresh (some tmp) = true)
    (k : ∀ u, Closed.Holds (Closed.bind a name (full w)) u →
      FrameAt p m ptr u → Body prog calls u rest Q)
    (unused : a.regs.lookup tmp = none) (short : d < 2 ^ 63) :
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
    simp [Address.path_element, idxVal, show (Ty.i 64).bits = 64 from rfl, literalIndex_nat short,
      show allocSize (.i 8) = 1 by decide]
  have walked := Address.defined path ready.1 existsBlock (by simp) size small
  have step := Address.apply_gep (res := some tmp) (xs := [.word (mask 64 d)]) fr.addr
    (by rfl) (by rfl) walked
  refine ⟨rfl, _, step, read_step ready (fr.bindResult free _) ?_ field fresh ?_ k⟩
  · exact bind_pointer h unused _
  · simp [evalVal, evalScalar, Rt.bindResult, get_set, Scalar.concrete]

def scan (env : String → Option Fn) (p : Plan) (a : Abs) : List Stmt → Option Abs
  | [] => some a
  | ⟨some tmp, .gep (.i 8) base [⟨.i 64, .int 64 d⟩]⟩ ::
      ⟨name, .load (.i w) (.reg addr) _⟩ :: rest =>
    if p.matchesBase base && tmp == addr && decide (0 ≤ d ∧ d < 2 ^ 63) && (a.regs.lookup tmp).isNone &&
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
    obtain ⟨⟨⟨⟨⟨⟨root, rfl⟩, range⟩, unused⟩, free⟩, fresh⟩, field⟩ := test
    obtain ⟨pos, short⟩ := range
    rw [root_eq root, ← Int.toNat_of_nonneg pos]
    exact gep_step ready fr h field fresh free (fun _ typed keeps => ih ok typed keeps) unused
      (by omega)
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
    exact scalar_step provides mono pure_ first h
      (fun _ typed keeps => ih mid tail typed (keeps fr fresh))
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

/-! ## Mutable private fields

The path state records derived addresses separately from scalar masks.
Only reads not dominated by a store need initialized input bytes. The
write footprint bounds changes even on paths which skip a store. -/
namespace Fields

abbrev Key := String × Bool
abbrev Bases := Key → Word

structure Location where
  root : Key
  off : Nat
  deriving DecidableEq

structure Cell extends Location where
  bits : Nat
  deriving DecidableEq

def Cell.bytes (c : Cell) := typeSize (.i c.bits)
def Location.block (l : Location) (b : Bases) := blockOf (b l.root)
def Location.pos (l : Location) (b : Bases) := ofsOf (b l.root) + l.off
def Location.wordAt (l : Location) (b : Bases) := ptrOf (l.block b) (l.pos b)

structure Layout where
  roots : List Key
  inputs : List Cell
  writes : List Cell
  offsets : List Location

def Cell.apart (c : Cell) (b : Bases) (blk pos len : Nat) :=
  Apart (c.block b) (c.pos b) c.bytes blk pos len

def Cell.separate (c other : Cell) : Bool :=
  decide (c = other ∨ c.root ≠ other.root ∨ c.off + c.bytes ≤ other.off ∨
    other.off + other.bytes ≤ c.off)

def Layout.valid (l : Layout) : Bool :=
  (l.inputs ++ l.writes).all (fun c => decide (c.root ∈ l.roots)) &&
    l.writes.all fun c => (l.inputs ++ l.writes).all (c.separate ·)

/-- Any disjoint range retains both the bytes and their definedness. -/
structure Preserved (l : Layout) (b : Bases) (m u : Mem) : Prop where
  wf : u.Wf
  size : ∀ blk, u.size blk = m.size blk
  keep : ∀ blk pos len, (∀ c ∈ l.writes, c.apart b blk pos len) →
    u.loadLE blk pos len = m.loadLE blk pos len ∧
    u.hasPoison blk pos len = m.hasPoison blk pos len

def Cell.Known (c : Cell) (b : Bases) (m : Mem) (bits : Nat) : Prop :=
  ∃ x, m.loadLE (c.block b) (c.pos b) c.bytes = some x ∧
    m.hasPoison (c.block b) (c.pos b) c.bytes = false ∧ Within (maskU c.bits x) bits

structure Inputs (l : Layout) (b : Bases) (m : Mem) : Prop where
  wf : m.Wf
  distinct : ∀ i ∈ l.roots, ∀ j ∈ l.roots, i ≠ j → blockOf (b i) ≠ blockOf (b j)
  extent : ∀ c ∈ l.writes, c.pos b + c.bytes ≤ m.size (c.block b)
  offset : ∀ d ∈ l.offsets, d.pos b < 2 ^ 64 ∧ d.pos b < m.size (d.block b)
  read : ∀ c ∈ l.inputs, ∃ x, m.loadLE (c.block b) (c.pos b) c.bytes = some x ∧
    m.hasPoison (c.block b) (c.pos b) c.bytes = false

structure Ref where
  key : Key
  loc : Location

def Ref.plan (x : Ref) : Plan := ⟨x.key.1, x.key.2, []⟩

structure State where
  refs : List Ref
  known : List (Cell × Nat)

def start (l : Layout) : State :=
  ⟨l.roots.map fun k => ⟨k, ⟨k, 0⟩⟩, l.inputs.map fun c => (c, full c.bits)⟩

def State.fresh (s : State) (dst : Option String) := s.refs.all fun x => x.plan.fresh dst

def State.resolve (s : State) (v : Val) :=
  (s.refs.find? fun x => x.plan.matchesBase v).map Ref.loc

def State.put (s : State) (c : Cell) (bits : Nat) : State :=
  { s with known := (c, bits) :: s.known.filter fun e => decide (e.1 ≠ c) }

def integerRegs (f : Fn) : Regs :=
  f.params.filterMap fun (n, ty) => match ty with
    | .i w => some (n, full w)
    | _ => none

/-- Integer arguments obey the usual width restriction. Pointer arguments
instead bind the private blocks, with no bound on their allocation IDs. -/
structure Bound (l : Layout) (b : Bases) (f : Fn) (r : Rt) : Prop where
  typed : Typed (integerRegs f) r
  roots : ∀ k ∈ l.roots, blockOf (b k) ≠ 0 ∧ FrameAt ⟨k.1, k.2, []⟩ r.mem (b k) r

private structure Inv (l : Layout) (b : Bases) (m : Mem) (s : State) (r : Rt) : Prop where
  frame : Preserved l b m r.mem
  live : ∃ x, x ∈ s.refs
  refs : ∀ x ∈ s.refs, x.loc.root ∈ l.roots ∧ x.loc.pos b < 2 ^ 64 ∧
    x.loc.block b ≠ 0 ∧ FrameAt x.plan r.mem (x.loc.wordAt b) r
  known : ∀ e ∈ s.known, e.1 ∈ l.inputs ++ l.writes ∧ e.1.Known b r.mem e.2

variable {l : Layout} {b : Bases} {s : State} {d : Location} {v : Val}

private theorem initial {f : Fn} (input : Inputs l b r.mem) (bound : Bound l b f r)
    (live : l.roots.isEmpty = false) : Inv l b r.mem (start l) r := by
  refine ⟨⟨input.wf, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩, ?_, ?_, ?_⟩
  · simp only [start, List.mem_map]
    cases eq : l.roots with
    | nil => simp [eq] at live
    | cons k ks => exact ⟨_, k, by simp, rfl⟩
  · intro x hx
    obtain ⟨k, h, rfl⟩ := List.mem_map.mp hx
    obtain ⟨nz, fr⟩ := bound.roots k h
    refine ⟨h, ?_, nz, ?_⟩
    · simpa [Location.pos] using Address.ofsOf_lt (b k)
    · simpa [Location.wordAt, Location.block, Location.pos, Address.ptrOf_eta, Ref.plan] using fr
  · intro e he
    obtain ⟨c, h, rfl⟩ := List.mem_map.mp he
    obtain ⟨x, read, clean⟩ := input.read c h
    exact ⟨List.mem_append_left _ h, x, read, clean, within_full (maskU_lt _ _)⟩

private theorem Inv.address (inv : Inv l b m s r) (hit : s.resolve v = some d) :
    d.root ∈ l.roots ∧ d.pos b < 2 ^ 64 ∧ d.block b ≠ 0 ∧
    d.block b ∈ r.privateBlocks ∧ evalScalar r 64 v = some (.word (d.wordAt b)) := by
  obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨root, small, nz, fr⟩ := inv.refs x (List.mem_of_find?_eq_some found)
  have hitBase := List.find?_some found
  have eq := root_eq (p := x.plan) (v := v) hitBase
  exact ⟨root, small, nz, by simpa [Location.wordAt, Address.blockOf_ptrOf _ small] using
    fr.privateBlock, eq.symm ▸ fr.addr⟩

private theorem Inv.move (inv : Inv l b m s r)
    (carry : ∀ x ∈ s.refs, FrameAt x.plan r.mem (x.loc.wordAt b) t) : Inv l b m s t := by
  obtain ⟨x, h⟩ := inv.live
  have eq := (carry x h).mem
  refine ⟨eq.symm ▸ inv.frame, inv.live, fun y hy => ?_, ?_⟩
  · obtain ⟨a, c, e, _⟩ := inv.refs y hy
    exact ⟨a, c, e, by rw [eq]; exact carry y hy⟩
  · rw [eq]
    exact inv.known

private theorem Inv.bind (inv : Inv l b m s r) (fresh : s.fresh name = true) (x : Scalar) :
    Inv l b m s (r.bindResult name x) :=
  inv.move fun y h => (inv.refs y h).2.2.2.bindResult (List.all_eq_true.mp fresh y h) x

private theorem separated {c e : Cell} (valid : l.valid = true) (input : Inputs l b m)
    (write : c ∈ l.writes) (field : e ∈ l.inputs ++ l.writes) (ne : e ≠ c) :
    c.apart b (e.block b) (e.pos b) e.bytes := by
  simp only [Layout.valid, Bool.and_eq_true, List.all_eq_true, Cell.separate,
    decide_eq_true_eq] at valid
  by_cases eq : c.root = e.root
  · rcases valid.2 c write e field with same | diff | left | right
    · exact (ne same.symm).elim
    · exact (diff eq).elim
    · right; left; unfold Location.pos; rw [eq]; omega
    · right; right; unfold Location.pos; rw [eq]; omega
  · exact Or.inl (input.distinct _ (valid.1 c (List.mem_append_right _ write))
      _ (valid.1 e field) eq)

/-- Forward the mask of the stored operand, including narrow integers
whose last byte has padding. No old value is needed for this cell. -/
private theorem Inv.store {c : Cell} {u : Mem} {x bits : Nat}
    (inv : Inv l b m s r) (valid : l.valid = true) (input : Inputs l b m)
    (write : c ∈ l.writes) (pos : 0 < c.bytes) (fits : c.bits ≤ 8 * c.bytes)
    (within : Within x bits) (small : bits < 2 ^ c.bits)
    (run : r.mem.storeLE (c.block b) (c.pos b) c.bytes x false = some u) :
    Inv l b m (s.put c bits) { r with mem := u } := by
  have wf := inv.frame.wf
  obtain ⟨next, _, sizes, _⟩ := Mem.storeLE_spec wf run
  refine ⟨⟨next, fun i => (sizes i).trans (inv.frame.size i), ?_⟩, inv.live, ?_, ?_⟩
  · intro blk off len apart
    dsimp only
    rw [Mem.loadLE_storeLE_apart wf (apart c write) run,
      Mem.hasPoison_storeLE_apart wf (apart c write) run]
    exact inv.frame.keep _ _ _ apart
  · intro y hy
    obtain ⟨root, bound, nz, fr⟩ := inv.refs y hy
    exact ⟨root, bound, nz, rfl, fr.privateBlock, fr.baseValue⟩
  · intro e he
    simp only [State.put, List.mem_cons, List.mem_filter, decide_eq_true_eq] at he
    rcases he with rfl | ⟨old, ne⟩
    · refine ⟨List.mem_append_right _ write, _, Mem.loadLE_storeLE_same wf run,
        Mem.hasPoison_storeLE_same wf pos run, ?_⟩
      have lt := within.lt small
      have lt' := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0 < 2) fits)
      change Within (maskU c.bits (x % 2 ^ (8 * c.bytes))) bits
      rw [Nat.mod_eq_of_lt lt']
      simpa [maskU, Nat.mod_eq_of_lt lt] using within
    · obtain ⟨field, y, read, clean, mask⟩ := inv.known e old
      have apart := separated valid input write field ne
      exact ⟨field, y, (Mem.loadLE_storeLE_apart wf apart run).trans read,
        (Mem.hasPoison_storeLE_apart wf apart run).trans clean, mask⟩

private theorem holds_mem (h : Closed.Holds a r) (u : Mem) :
    Closed.Holds a { r with mem := u } := by
  refine ⟨h.pred, h.regs, ?_⟩
  have old := h.phi
  cases eq : a.phi <;> simpa [eq, Typed, Rt.get] using old

def State.derive (s : State) (tmp : String) (d : Location) : State :=
  { s with refs := ⟨(tmp, false), d⟩ :: s.refs }

private theorem gep {tmp : String} {delta : Nat} {rest : List Stmt}
    (input : Inputs l b m) (inv : Inv l b m s r) (h : Closed.Holds a r)
    (hit : s.resolve v = some d) (fresh : s.fresh (some tmp) = true)
    (unused : a.regs.lookup tmp = none)
    (field : (⟨d.root, d.off + delta⟩ : Location) ∈ l.offsets) (short : delta < 2 ^ 63)
    (k : ∀ u, Closed.Holds a u → Inv l b m (s.derive tmp ⟨d.root, d.off + delta⟩) u →
      Body prog calls u rest Q) :
    Body prog calls r (⟨some tmp, .gep (.i 8) v [⟨.i 64, .int 64 delta⟩]⟩ :: rest) Q := by
  let next : Location := ⟨d.root, d.off + delta⟩
  obtain ⟨root, small, nz, priv, addr⟩ := inv.address hit
  obtain ⟨bound, inside⟩ := input.offset next field
  have blk : blockOf (d.wordAt b) = d.block b := Address.blockOf_ptrOf _ small
  have found : ∃ data, r.mem.block? (blockOf (d.wordAt b)) = some data ∧
      next.pos b < data.bytes.length := by
    rw [blk]
    rw [← inv.frame.size] at inside
    change next.pos b < r.mem.size (d.block b) at inside
    unfold Mem.size Mem.bytesOf at inside
    split at inside
    · simp at inside
    · exact ⟨_, by assumption, inside⟩
  obtain ⟨data, existsBlock, size⟩ := found
  have path : Address.path (.i 8) r 0 (.i 8) [⟨.i 64, .int 64 delta⟩] = some (delta : Int) := by
    simp [Address.path_element, idxVal, show (Ty.i 64).bits = 64 from rfl, literalIndex_nat short,
      show allocSize (.i 8) = 1 by decide]
  have offset : (ofsOf (d.wordAt b) : Int) + delta = next.pos b := by
    rw [Location.wordAt, Address.ofsOf_ptrOf _ small]
    simp [next, Location.pos, Int.add_assoc]
  have walked := Address.defined path (blk ▸ nz : blockOf (d.wordAt b) ≠ 0)
    existsBlock offset size bound
  rw [blk] at walked
  have step := Address.apply_gep (res := some tmp) (xs := [.word (mask 64 delta)]) addr
    (by rfl) (by rfl) walked
  refine ⟨rfl, _, step, k _ ?_ ?_⟩
  · exact bind_pointer h unused _
  · have old := inv.bind fresh (.word (next.wordAt b))
    refine ⟨old.frame, ⟨_, List.mem_cons_self⟩, ?_, old.known⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | prev
    · refine ⟨root, bound, nz, rfl, ?_, ?_⟩
      · change blockOf (next.wordAt b) ∈ r.privateBlocks
        rw [Location.wordAt, Address.blockOf_ptrOf _ bound]
        exact priv
      · change (r.bindResult (some tmp) (.word (next.wordAt b))).get tmp = _
        simp [Rt.bindResult, get_set, next, Location.wordAt, Location.block]
    · exact old.refs y prev

/-- A pointer comparison consumes the whole word, including its block.
Only the one-bit result enters the scalar register file. -/
def State.comparable (s : State) (a : Abs) (v : Val) : Bool :=
  (s.resolve v).isSome || operand a.regs 64 v

private theorem Inv.comparable (inv : Inv l b m s r) (h : Closed.Holds a r)
    (ok : s.comparable a v = true) : ∃ x, evalScalar r 64 v = some (.word x) := by
  rcases Bool.or_eq_true_iff.mp ok with ref | scalar
  · obtain ⟨d, hit⟩ := Option.isSome_iff_exists.mp ref
    exact ⟨_, (inv.address hit).2.2.2.2⟩
  · obtain ⟨x, got, _⟩ := operand_sound h.regs scalar
    exact ⟨x, got⟩

def advance (env : String → Option Fn) (l : Layout) (s : State) (a : Abs) :
    Stmt → Option (State × Abs)
  | ⟨some tmp, .gep (.i 8) base [⟨.i 64, .int 64 delta⟩]⟩ => do
    let d ← s.resolve base
    let next : Location := ⟨d.root, d.off + delta.toNat⟩
    guard (decide (0 ≤ delta ∧ delta < 2 ^ 63) && s.fresh (some tmp) && (a.regs.lookup tmp).isNone &&
      decide (next ∈ l.offsets))
    return (s.derive tmp next, a)
  | ⟨dst, .load (.i w) base _⟩ => do
    let d ← s.resolve base
    let bits ← s.known.lookup ⟨d, w⟩
    guard (s.fresh dst)
    return (s, Closed.bind a dst bits)
  | ⟨none, .store (.i w) base value _⟩ => do
    let d ← s.resolve base
    let bits ← possible a.regs w value
    let c : Cell := ⟨d, w⟩
    guard (decide (c ∈ l.writes) && decide (0 < c.bytes) && decide (w ≤ 8 * c.bytes))
    return (s.put c bits, a)
  | ⟨dst, .icmp _ .ptr x y⟩ => do
    guard (s.fresh dst && s.comparable a x && s.comparable a y)
    return (s, Closed.bind a dst (full 1))
  | st => do
    guard (s.fresh st.result && pureOp st.body)
    return (s, ← Closed.step env a st)

private theorem lookup_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List (α × Nat)} {c : α} {bits : Nat}
    (h : xs.lookup c = some bits) : (c, bits) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    rw [List.lookup_cons] at h
    split at h
    · cases e; simp_all
    · exact List.mem_cons_of_mem _ (ih h)

private theorem advance_sound (provides : Provides env prog calls) (mono : calls.Mono)
    (valid : l.valid = true) (input : Inputs l b m) {st : Stmt} {s' : State} {rest}
    (ok : advance env l s a st = some (s', out)) (h : Closed.Holds a r) (inv : Inv l b m s r)
    (k : ∀ u, Closed.Holds out u → Inv l b m s' u → Body prog calls u rest Q) :
    Body prog calls r (st :: rest) Q := by
  unfold advance at ok
  split at ok
  all_goals simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, guard, Bool.and_eq_true,
    decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  · rename_i tmp base delta
    obtain ⟨d, hit, _, test, rfl, rfl⟩ := ok
    split at test <;> try contradiction
    rename_i facts
    obtain ⟨⟨⟨range, fresh⟩, unused⟩, field⟩ := facts
    obtain ⟨pos, short⟩ := range
    rw [← Int.toNat_of_nonneg pos]
    exact gep input inv h hit fresh unused field (by omega) k
  · rename_i dst w base align
    obtain ⟨d, hit, bits, known, _, test, rfl, rfl⟩ := ok
    split at test <;> try contradiction
    rename_i fresh
    obtain ⟨_, small, nz, priv, addr⟩ := inv.address hit
    obtain ⟨_, x, read, clean, within⟩ := inv.known _ (lookup_mem known)
    change r.mem.loadLE (d.block b) (d.pos b) (typeSize (.i w)) = some x at read
    change r.mem.hasPoison (d.block b) (d.pos b) (typeSize (.i w)) = false at clean
    have internal_ : internal r (.load (.i w) base align) = true := by
      simp [internal, privatePtr, evalVal, addr, Scalar.concrete, Location.wordAt,
        Address.blockOf_ptrOf _ small, nz, priv]
    have run : applyInstr r dst (.load (.i w) base align) =
        some (r.bindResult dst (.word (maskU w x))) := by
      simp [applyInstr, evalVal, addr, Scalar.concrete, Location.wordAt,
        Address.blockOf_ptrOf _ small, Address.ofsOf_ptrOf _ small, read, clean, Ty.bits]
    exact ⟨internal_, _, run, k _ (h.bind _ within) (inv.bind fresh _)⟩
  · rename_i w base value align
    obtain ⟨d, hit, bits, src, _, test, rfl, rfl⟩ := ok
    split at test <;> try contradiction
    rename_i facts
    obtain ⟨⟨write, pos⟩, fits⟩ := facts
    obtain ⟨_, small, nz, priv, addr⟩ := inv.address hit
    obtain ⟨x, val, within, lt⟩ := possible_sound h.regs src
    have extent := input.extent _ write
    rw [← inv.frame.size] at extent
    obtain ⟨u, store⟩ := Mem.storeLE_some (v := x) (p := false) inv.frame.wf extent
    change r.mem.storeLE (d.block b) (d.pos b) (typeSize (.i w)) x false = some u at store
    have internal_ : internal r (.store (.i w) base value align) = true := by
      simp [internal, privatePtr, evalVal, addr, Scalar.concrete, Location.wordAt,
        Address.blockOf_ptrOf _ small, nz, priv]
    have run : applyInstr r none (.store (.i w) base value align) =
        some { r with mem := u } := by
      simp [applyInstr, evalVal, addr, Scalar.concrete, Location.wordAt,
        Address.blockOf_ptrOf _ small, Address.ofsOf_ptrOf _ small, Ty.bits, val, store]
    exact ⟨internal_, _, run, k _ (holds_mem h u)
      (inv.store valid input write pos fits within lt store)⟩
  · rename_i dst pred x y
    obtain ⟨_, test, rfl, rfl⟩ := ok
    split at test <;> try contradiction
    rename_i facts
    obtain ⟨⟨fresh, left⟩, right⟩ := facts
    obtain ⟨u, hx⟩ := inv.comparable h left
    obtain ⟨v, hy⟩ := inv.comparable h right
    let result : Word := if compareWords r.ptrOrder pred .ptr u v then 1 else 0
    have bit : Within result (full 1) := by
      apply within_full
      unfold result
      split <;> decide
    have run : applyInstr r dst (.icmp pred .ptr x y) =
        some (r.bindResult dst (.word result)) := by
      simp [applyInstr, hx, hy, result]
    exact ⟨rfl, _, run, k _ (h.bind _ bit) (inv.bind fresh _)⟩
  · obtain ⟨_, test, _, step, rfl, rfl⟩ := ok
    split at test <;> try contradiction
    rename_i facts
    exact scalar_step provides mono facts.2 step h fun u ht carry =>
      k u ht (inv.move fun y hy =>
        carry (inv.refs y hy).2.2.2 (List.all_eq_true.mp facts.1 y hy))

def scan (env : String → Option Fn) (l : Layout) (s : State) (a : Abs) :
    List Stmt → Option (State × Abs)
  | [] => some (s, a)
  | st :: rest => (advance env l s a st).bind fun next => scan env l next.1 next.2 rest

private theorem scan_sound (provides : Provides env prog calls) (mono : calls.Mono)
    (valid : l.valid = true) (input : Inputs l b m) {stmts} {s' : State}
    (ok : scan env l s a stmts = some (s', out)) (h : Closed.Holds a r) (inv : Inv l b m s r)
    (k : ∀ u, Closed.Holds out u → Inv l b m s' u → Q u) :
    Body prog calls r stmts Q := by
  induction stmts generalizing s a r with
  | nil =>
    simp only [scan, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact k _ h inv
  | cons st rest ih =>
    rw [scan] at ok
    obtain ⟨⟨s₁, a₁⟩, first, tail⟩ := Option.bind_eq_some_iff.mp ok
    exact advance_sound provides mono valid input first h inv fun _ ht fr => ih tail ht fr

def checkWith (accept : State → Bool) (deps : List Fn) (l : Layout) (f : Fn) : Bool :=
  !l.roots.isEmpty && l.valid && walkState accept (scan (find (select deps)) l) f f.blocks.length
    (start l) ⟨"", integerRegs f, none⟩ "entry"

def check := checkWith (fun _ => true)

def ReturnsWith (post : Bases → Mem → Mem → Prop) (deps : List Fn) (l : Layout) (f : Fn) : Prop :=
  ∀ (prog : String → Option Fn), (∀ n g, find (select deps) n = some g → prog n = some g) →
    ∀ (init : String → List Word → Rt) (args : List Word) (r : Rt) (b : Bases),
    Inputs l b r.mem → Bound l b f (entryState f args r) →
    ∃ depth, Wp prog (linked prog init depth) f f.blocks.length (entryState f args r) "entry"
      (fun t v => post b r.mem t.mem ∧ (signature f).post args v)

def Returns (deps : List Fn) (l : Layout) (f : Fn) := ReturnsWith (Preserved l) deps l f

private theorem verifiedWith {deps l f accept post} (ok : checkWith accept deps l f = true)
    (exit : ∀ {b m s t}, Inv l b m s t → accept s = true → post b m t.mem) :
    ReturnsWith post deps l f := by
  intro prog extends_ init args r b input bound
  simp only [checkWith, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨live, valid⟩, walk⟩ := ok
  let done := select deps
  have provides : Provides (find done) prog (assume (contracts done)) := by
    intro n g found
    exact ⟨extends_ n g found, fun _ _ fits post =>
      ⟨signature g, by simp [contracts, found], trivial, fits, post⟩⟩
  have move : ∀ {st} u label, Inv l b r.mem st u → Inv l b r.mem st (u.arrive label) := by
    intro st u label h
    apply h.move
    intro y hy
    have fr := (h.refs y hy).2.2.2
    exact ⟨rfl, fr.privateBlock, fr.baseValue⟩
  exact composition ((select_ordered deps).dischargesIn init extends_)
    (walkState_sound move (fun _ _ h => exit h)
      (scan_sound provides (assumeWhen_mono _ _) valid input) walk
      ⟨rfl, bound.typed, rfl⟩ (initial (r := entryState f args r) input bound live))

theorem verified {deps l f} (ok : check deps l f = true) : Returns deps l f :=
  verifiedWith ok (fun h _ => h.frame)

/-- Only a store can introduce a fact outside the initial field list.
Different exits may initialize different fields. -/
def writesOutput (l : Layout) (s : State) : Bool :=
  s.known.any fun e => decide (e.1 ∈ l.writes ∧ e.1 ∉ l.inputs)

def Written (l : Layout) (b : Bases) (m u : Mem) : Prop :=
  Preserved l b m u ∧ ∃ c ∈ l.writes, c ∉ l.inputs ∧ ∃ bits, c.Known b u bits

theorem written {deps l f} (ok : checkWith (writesOutput l) deps l f = true) :
    ReturnsWith (Written l) deps l f := by
  apply verifiedWith ok
  intro b m s t inv exit
  obtain ⟨e, known, hit⟩ := List.any_eq_true.mp exit
  obtain ⟨write, fresh⟩ := of_decide_eq_true hit
  exact ⟨inv.frame, e.1, write, fresh, e.2, (inv.known e known).2⟩

/-- A concrete invocation witnesses that the private input domain is inhabited.
Allocate one block per root and initialize only the declared input cells.
The path proof itself covers arbitrary contents satisfying the field contract. -/
def Layout.base (l : Layout) : Bases := fun k => ptrOf (l.roots.idxOf k + 1) 0

def Layout.args (l : Layout) (f : Fn) : List Word :=
  f.params.map fun (n, ty) => match ty with
    | .ptr => l.base (n, false)
    | _ => 0

def Layout.capacity (l : Layout) : Nat :=
  let extent := (l.inputs ++ l.writes).foldl (fun n c => max n (c.off + c.bytes)) 0
  l.offsets.foldl (fun n d => max n (d.off + 1)) extent

private def allocate (size : Nat) : Nat → Mem
  | 0 => Mem.empty
  | n + 1 => ((allocate size n).alloc size).1

private def seedInputs (b : Bases) (m : Mem) : List Cell → Mem
  | [] => m
  | c :: cs =>
    let u := seedInputs b m cs
    (u.storeLE (c.block b) (c.pos b) c.bytes 0).getD u

def Layout.seed (l : Layout) : Rt :=
  { mem := seedInputs l.base (allocate l.capacity l.roots.length) l.inputs
    privateBlocks := l.roots.map fun k => blockOf (l.base k)
    globalAddr := fun n => l.base (n, true) }

def Fresh (l : Layout) (b : Bases) (m : Mem) : Prop :=
  ∀ c ∈ l.writes, c ∉ l.inputs → m.loadLE (c.block b) (c.pos b) c.bytes = none

/-- Check only indices and intervals. Kernel reduction need not materialize
the byte lists of large allocations. -/
abbrev Layout.fits (l : Layout) (d : Location) (len : Nat) : Prop :=
  0 < d.block l.base ∧ d.block l.base ≤ l.roots.length ∧ d.pos l.base + len ≤ l.capacity

def checkEntry (l : Layout) (f : Fn) : Bool := by
  let b := l.base
  let r := entryState f (l.args f) l.seed
  let _ : ∀ (c : Cell) (i j k : Nat), Decidable (c.apart b i j k) :=
    fun c i j k => by unfold Cell.apart Apart; infer_instance
  exact decide (∀ i ∈ l.roots, ∀ j ∈ l.roots, i ≠ j → blockOf (b i) ≠ blockOf (b j)) &&
    decide (∀ c ∈ l.inputs ++ l.writes, 0 < c.bytes ∧ l.fits c.toLocation c.bytes) &&
    decide (∀ d ∈ l.offsets, d.pos b < 2 ^ 64 ∧ l.fits d 1) &&
    decide (∀ c ∈ l.inputs, ∀ e ∈ l.inputs ++ l.writes, e ≠ c →
      c.apart b (e.block b) (e.pos b) e.bytes) &&
    decide (∀ e ∈ integerRegs f, r.get e.1 = some (.word 0)) &&
    decide (∀ k ∈ l.roots, blockOf (b k) ≠ 0 ∧
      (if k.2 then some (Scalar.word (r.globalAddr k.1)) else r.get k.1) = some (.word (b k)))

private theorem allocated (size n : Nat) :
    let m := allocate size n
    m.Wf ∧ m.next = n + 1 ∧ (∀ i, 0 < i → i ≤ n → m.size i = size) ∧
      ∀ i j, m.readByte i j = none := by
  induction n with
  | zero =>
    exact ⟨Mem.empty_wf, rfl, fun i h le => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨wf, next, sizes, empty⟩ := ih
    refine ⟨Mem.alloc_wf wf size, congrArg Nat.succ next, ?_, ?_⟩
    · intro i pos bound
      rw [allocate, Mem.alloc_size, next]
      split
      · rfl
      · exact sizes i pos (by omega)
    · intro i j
      rw [allocate, Mem.alloc_readByte, empty, ite_self]

private theorem initialized (l : Layout)
    (fits : ∀ c ∈ l.inputs ++ l.writes, 0 < c.bytes ∧ l.fits c.toLocation c.bytes)
    (apart : ∀ c ∈ l.inputs, ∀ e ∈ l.inputs ++ l.writes, e ≠ c →
      c.apart l.base (e.block l.base) (e.pos l.base) e.bytes)
    (cs : List Cell) (sub : cs ⊆ l.inputs) :
    let m := seedInputs l.base (allocate l.capacity l.roots.length) cs
    m.Wf ∧ (∀ i, 0 < i → i ≤ l.roots.length → m.size i = l.capacity) ∧
      Fresh l l.base m ∧ ∀ c ∈ cs, ∃ x,
        m.loadLE (c.block l.base) (c.pos l.base) c.bytes = some x ∧
        m.hasPoison (c.block l.base) (c.pos l.base) c.bytes = false := by
  induction cs with
  | nil =>
    obtain ⟨wf, _, sizes, empty⟩ := allocated l.capacity l.roots.length
    refine ⟨wf, sizes, ?_, fun _ h => nomatch h⟩
    intro c hc _
    have pos := (fits c (List.mem_append_right _ hc)).1
    simp only [seedInputs, Mem.loadLE, Mem.loadLE.go, Nat.ne_of_lt pos, ↓reduceIte, empty]
  | cons c cs ih =>
    have input := sub List.mem_cons_self
    obtain ⟨wf, sizes, fresh, reads⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨pos, nz, le, bound⟩ := fits c (List.mem_append_left _ input)
    rw [← sizes _ nz le] at bound
    obtain ⟨u, store⟩ := Mem.storeLE_some (v := 0) (p := false) wf bound
    obtain ⟨next, _, same, _⟩ := Mem.storeLE_spec wf store
    simp only [seedInputs, store, Option.getD_some]
    refine ⟨next, fun i hi h => (same i).trans (sizes i hi h), ?_, ?_⟩
    · intro e he new
      have sep := apart c input e (List.mem_append_right _ he) (by rintro rfl; contradiction)
      exact (Mem.loadLE_storeLE_apart wf sep store).trans (fresh e he new)
    · intro e he
      by_cases eq : e = c
      · subst e
        exact ⟨_, Mem.loadLE_storeLE_same wf store, Mem.hasPoison_storeLE_same wf pos store⟩
      · have old := (List.mem_cons.mp he).resolve_left eq
        have sep := apart c input e (List.mem_append_left _ (sub he)) eq
        obtain ⟨x, read, clean⟩ := reads e old
        exact ⟨x, (Mem.loadLE_storeLE_apart wf sep store).trans read,
          (Mem.hasPoison_storeLE_apart wf sep store).trans clean⟩

theorem entry {l f} (ok : checkEntry l f = true) :
    Inputs l l.base l.seed.mem ∧ Fresh l l.base l.seed.mem ∧
      Bound l l.base f (entryState f (l.args f) l.seed) := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨sep, fits⟩, offset⟩, apart⟩, regs⟩, roots⟩ := ok
  obtain ⟨wf, sizes, fresh, reads⟩ := initialized l fits apart l.inputs (fun _ h => h)
  refine ⟨⟨wf, sep, ?_, ?_, reads⟩, fresh, ?_, ?_⟩
  · intro c hc
    obtain ⟨_, nz, le, bound⟩ := fits c (List.mem_append_right _ hc)
    exact Nat.le_trans bound (Nat.le_of_eq (sizes _ nz le).symm)
  · intro d hd
    obtain ⟨small, nz, le, bound⟩ := offset d hd
    exact ⟨small, Nat.le_trans bound (Nat.le_of_eq (sizes _ nz le).symm)⟩
  · intro n mask hit
    exact ⟨0, regs (n, mask) (lookup_mem hit), by simp [Within]⟩
  · intro k hk
    obtain ⟨nz, ptr⟩ := roots k hk
    exact ⟨nz, rfl, List.mem_map.mpr ⟨k, hk, rfl⟩, ptr⟩

end Fields
end Klean.Llvm.Symbolic.Reader
