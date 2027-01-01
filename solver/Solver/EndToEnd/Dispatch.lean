import Solver.EndToEnd.Projection
import Solver.Llvm.Effect
import Solver.Llvm.Summary

/-! Definite scalar registers at branch and switch dispatch. A certificate
supplies sparse block exit sets. Each edge replays the destination
from the corresponding predecessor snapshot, including back edges.
Untracked results kill any older binding. -/
namespace Solver.EndToEnd.Dispatch
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect

abbrev Names := List String
abbrev Facts := List (String × Names)

def outgoing (facts : Facts) (label : String) : Names :=
  ((facts.find? fun x => x.1 == label).map Prod.snd).getD []

def known (xs : Names) : Val → Bool
  | .reg n => xs.contains n
  | .int .. | .null | .glob _ => true
  | _ => false

/-- The source survives exactly the leading sequence of parallel copies. -/
structure Info where
  regs : Names
  source : Option (String × Names)

def arrive (pred : String) (regs : Names) : Info :=
  ⟨regs, some (pred, regs)⟩

def shiftSafe (op : BinOp) (fl : Flags) (m : Nat) (b : Val) : Bool :=
  match b with
  | .int _ k =>
    let y := (BitVec.ofNat m (mask m k)).toNat
    decide (y < m) && match op with
      | .shl => !fl.nsw && !fl.nuw
      | .lshr | .ashr => !fl.exact
      | _ => false
  | _ => false

def produces (info : Info) (reads : Bool) : Instr → Bool
  | .icmp _ _ a b => known info.regs a && known info.regs b
  | .binop op fl w a b =>
    let m := if w == 0 then 32 else w
    (opSafeWide op fl m || shiftSafe op fl m b) && known info.regs a && known info.regs b
  | .phi _ inc => match info.source with
    | none => false
    | some (pred, src) =>
      (inc.find? fun x => x.2 == pred).any fun pair => known src pair.1
  | .gep _ base steps => known info.regs base && steps.all fun s => known info.regs s.value
  | .alloca .. => true
  | .select c _ a b => known info.regs c && known info.regs a && known info.regs b
  | .zext _ _ a nneg => !nneg && known info.regs a
  | .sext _ _ a => known info.regs a
  | .trunc _ _ a fl => !fl.nsw && !fl.nuw && known info.regs a
  | .freeze .. => true
  | .load .. => reads
  | _ => false

def advance (reads : Bool) (info : Info) (st : Stmt) : Info :=
  let regs := match st.result with
    | none => info.regs
    | some n => if produces info reads st.body then n :: info.regs else info.regs.filter (· != n)
  ⟨regs, match st.body with | .phi .. => info.source | _ => none⟩

def supported : Instr → Bool
  | .call .. | .extram .. => false
  | _ => true

def holds (r : Rt) (xs : Names) : Prop :=
  ∀ n ∈ xs, ∃ v, r.get n = some (.word v)

def tracks (r : Rt) (info : Info) : Prop :=
  holds r info.regs ∧ ∀ pred src, info.source = some (pred, src) →
    r.pred = pred ∧ holds r.phiSource src

variable {info : Info} {r t : Rt} {xs : Names} {reads : Bool} {st : Stmt}

private theorem value {v : Val} (h : holds r xs) (k : known xs v = true) (w : Nat) :
    ∃ x, evalScalar r w v = some (.word x) := by
  cases v <;> simp [known, evalScalar] at k ⊢
  exact h _ k

private theorem other {n m : String} (v : Scalar) (ne : m ≠ n) :
    (r.set n v).get m = r.get m := by
  simp only [Rt.set, Rt.get, List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm ne),
    List.find?_filter]
  have eq : (fun a : String × Scalar => decide ((a.1 != n) = true ∧ (a.1 == m) = true)) =
      (fun a => a.1 == m) := by
    funext a
    by_cases e : a.1 = m <;> simp [e, ne]
  rw [eq]

private theorem keep {name : Option String} {i : Instr} {m : String}
    (ok : supported i = true) (step : applyInstr r name i = some t)
    (ne : name ≠ some m) : t.get m = r.get m := by
  have bind (v : Scalar) : (r.bindResult name v).get m = r.get m := by
    cases name with
    | none => rfl
    | some n => exact other v (Ne.symm (fun e => ne (congrArg some e)))
  cases i <;> simp only [supported, Bool.false_eq_true] at ok
  all_goals
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at step
    repeat' first
      | (subst t; first | rfl | exact bind _)
      | obtain ⟨_, _, step⟩ := step
      | split at step
      | simp only [Option.some.injEq, Option.bind_eq_some_iff] at step
    all_goals exact bind _

private theorem indices (h : holds r xs) (steps : List GepStep)
    (ok : steps.all (fun s => known xs s.value) = true) :
    ∃ vs, steps.mapM (fun s => evalScalar r s.ty.bits s.value) = some vs ∧
      vs.contains .poison = false := by
  induction steps with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨v, hv⟩ := value h ok.1 s.ty.bits
    obtain ⟨vs, hm, hp⟩ := ih ok.2
    refine ⟨.word v :: vs, by simp [List.mapM_cons, hv, hm], ?_⟩
    rw [List.contains_cons, hp]; rfl

private theorem shift {op : BinOp} {fl : Flags} {m x y : Nat} {b : Val}
    (ok : shiftSafe op fl m b = true) (hy : evalScalar r m b = some (.word y)) :
    evalBinop op fl m x y ≠ none := by
  cases b <;> simp only [shiftSafe, Bool.false_eq_true] at ok
  simp [evalScalar] at hy
  subst y
  cases op <;> simp [Bool.and_eq_true] at ok <;>
    simp [evalBinop, ok, Nat.not_le.mpr ok.1]

private theorem result {i : Instr} {n : String}
    (regs : tracks r info) (ok : produces info reads i = true)
    (load : ∀ ty p a, i = .load ty p a → ∃ v, t.get n = some (.word v))
    (step : applyInstr r (some n) i = some t) : ∃ v, t.get n = some (.word v) := by
  have bind (v : Word) : ∃ x, (r.bindResult (some n) (.word v)).get n = some (.word x) :=
    ⟨v, by simp [Rt.bindResult, Rt.set, Rt.get]⟩
  have h := regs.1
  cases i <;> simp only [produces, Bool.and_eq_true, Bool.not_eq_true',
    Bool.false_eq_true] at ok
  case load => exact load _ _ _ rfl
  case phi ty inc =>
    cases src : info.source with
    | none => simp [src] at ok
    | some pair =>
      obtain ⟨pred, names⟩ := pair
      obtain ⟨hp, hs⟩ := regs.2 pred names src
      cases pick : inc.find? (fun x => x.2 == pred) with
      | none => simp [src, pick] at ok
      | some pair =>
        simp only [src, pick, Option.any_some] at ok
        obtain ⟨x, hx⟩ := value hs ok ty.bits
        simp [applyInstr, hp, pick, hx] at step
        subst t
        exact bind _
  case alloca elem count =>
    cases count <;> simp [applyInstr, Option.bind_eq_some_iff] at step
    · subst t; exact bind _
    · obtain ⟨_, _, rfl⟩ := step
      exact bind _
  case gep elem base steps =>
    obtain ⟨v, hv⟩ := value h ok.1 64
    obtain ⟨vs, hm, hp⟩ := indices h steps ok.2
    have ne : (Scalar.word v == .poison) = false := rfl
    simp [applyInstr, hv, hm, hp, ne, Scalar.concrete, Option.bind_eq_some_iff] at step
    obtain ⟨_, _, rfl⟩ := step
    exact bind _
  case binop op fl w a b =>
    let m := if w == 0 then 32 else w
    obtain ⟨x, hx⟩ := value h ok.1.2 m
    obtain ⟨y, hy⟩ := value h ok.2 m
    have totalOp : evalBinop op fl m x y ≠ none := by
      rcases Bool.or_eq_true_iff.mp ok.1.1 with wide | shifted
      · exact evalBinop_ne_none_of_opSafeWide op fl m x y wide
      · exact shift shifted hy
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp totalOp
    have total : evalBinary op fl m (.word x) (.word y) = some (.word v) := by
      cases op <;> simp [evalBinary, deferred, hv]
    dsimp only [m] at hx hy total
    simp only [applyInstr, hx, hy, total, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at step
    subst t
    exact bind _
  case icmp pred w a b =>
    obtain ⟨x, hx⟩ := value h ok.1 (if w == 0 then 32 else w)
    obtain ⟨y, hy⟩ := value h ok.2 (if w == 0 then 32 else w)
    simp only [applyInstr, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at step
    subst t
    exact bind _
  case select c ty a b =>
    obtain ⟨x, hx⟩ := value h ok.1.1 1
    obtain ⟨y, hy⟩ := value h ok.1.2 ty.bits
    obtain ⟨z, hz⟩ := value h ok.2 ty.bits
    simp only [applyInstr, hx, Option.bind_eq_bind, Option.bind_some, hy, hz,
      Option.pure_def, Option.some.injEq] at step
    subst t
    exact bind _
  case trunc fw tw a fl =>
    obtain ⟨x, hx⟩ := value h ok.2 fw
    simp [applyInstr, hx, evalTrunc, ok.1.1, ok.1.2] at step
    subst t
    exact bind _
  case freeze ty v =>
    by_cases eq : (v == Val.undef) = true
    · simp [applyInstr, eq] at step
      subst t
      exact bind _
    · simp [applyInstr, eq, Option.bind_eq_some_iff] at step
      obtain ⟨x, _, rfl⟩ := step
      cases x <;> exact bind _
  case zext fw tw a nneg =>
    obtain ⟨x, hx⟩ := value h ok.2 fw
    simp [applyInstr, hx, evalZext, ok.1, Scalar.map] at step
    subst t
    exact bind _
  case sext fw tw a =>
    obtain ⟨x, hx⟩ := value h ok fw
    simp [applyInstr, hx, Scalar.map] at step
    subst t
    exact bind _

def targets : Term → Names
  | .br t => [t]
  | .cbr _ t e => [t, e]
  | .switch _ d cs => d :: cs.map Case.target
  | _ => []

def selector (xs : Names) : Term → Bool
  | .cbr v .. | .switch v .. => known xs v
  | .br .. | .ret .. => true
  | _ => false

def blockOK (facts : Facts) (reads : Bool) (info : Info) (b : Block) : Bool :=
  let out := (b.body.foldl (advance reads) info).regs
  b.body.all (fun s => supported s.body) && selector out b.term &&
    (outgoing facts b.label).all out.contains

def edges (fn : Fn) (facts : Facts) (reads : Bool) (b : Block) : Bool :=
  (targets b.term).all fun dest =>
    (fn.blocks.find? fun a => a.label == dest).any
      (blockOK facts reads (arrive b.label (outgoing facts b.label)))

def check (fn : Fn) (facts : Facts) (reads : Bool) : Bool :=
  (fn.blocks.find? fun b => b.label == "entry").any
    (blockOK facts reads (arrive "" (fn.params.map Prod.fst))) &&
  fn.blocks.all (edges fn facts reads)

/-- The load premise only constrains an actual change of control that
resumes execution after a load. Faults and stuttering need no result. -/
def loadStep (reads : Bool) (x y : Control) : Prop :=
  reads = true → y ≠ x → ∀ f g n ty ptr a rest,
    x = .running f → y = .running g →
    f.block.body = ⟨some n, .load ty ptr a⟩ :: rest →
    ∃ v, g.rt.get n = some (.word v)

variable {fn : Fn} {facts : Facts}

def inv (fn : Fn) (facts : Facts) (reads : Bool) : Control → Prop
  | .running f => f.fn = fn ∧ edges fn facts reads f.block ∧
      ∃ info, tracks f.rt info ∧ blockOK facts reads info f.block
  | _ => True

private theorem continueBlock {f : Frame} {rest : List Stmt}
    (same : f.fn = fn) (links : edges fn facts reads f.block = true)
    (h : tracks f.rt info) (ok : blockOK facts reads info f.block = true)
    (body : f.block.body = st :: rest)
    (keepReg : ∀ m, st.result ≠ some m → t.get m = f.rt.get m)
    (snapshot : ∀ ty inc, st.body = .phi ty inc →
      t.pred = f.rt.pred ∧ t.phiSource = f.rt.phiSource)
    (word : ∀ n, st.result = some n → produces info reads st.body = true →
      (∀ ty ptr a, st.body = .load ty ptr a → ∃ v, t.get n = some (.word v)) →
      ∃ v, t.get n = some (.word v))
    (load : loadStep reads (.running f) (resume f rest t)) :
    inv fn facts reads (resume f rest t) := by
  by_cases eq : resume f rest t = .running f
  · rw [eq]; exact ⟨same, links, info, h, ok⟩
  refine ⟨same, links, advance reads info st, ⟨?_, ?_⟩, ?_⟩
  · intro m hm
    by_cases written : st.result = some m
    · simp only [advance, written] at hm
      split at hm
      · rename_i good
        apply word m written good
        intro ty ptr a he
        rw [he] at good
        apply load good eq f { f with rt := t, block := { f.block with body := rest } }
          m ty ptr a rest rfl rfl
        rw [body, ← he, ← written]
      · simp at hm
    · rw [keepReg _ written]
      apply h.1
      simp only [advance] at hm
      split at hm
      · exact hm
      · split at hm <;> simp_all only [List.mem_cons, List.mem_filter,
          ne_eq, Option.some.injEq, bne_iff_ne] <;> grind
  · intro pred src source
    simp only [advance] at source
    split at source
    · rename_i ty inc eq
      obtain ⟨hp, hs⟩ := snapshot ty inc eq
      rw [hp, hs]
      exact h.2 pred src source
    · contradiction
  · simp only [blockOK, body, List.all_cons, List.foldl_cons, Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok.1.1.2, ok.1.2⟩, ok.2⟩

private theorem jumps {term : Term} {dest : String} {ty : Ty}
    (step : finish r ty term = some (.jump dest)) : dest ∈ targets term ∨
      localTerm term = false := by
  cases term <;> simp [finish, targets, localTerm, Option.bind_eq_some_iff] at step ⊢
  case ret v => cases v <;> simp [Option.bind_eq_some_iff] at step
  case br => exact step.symm
  case cbr =>
    obtain ⟨_, _, rfl⟩ := step
    split <;> simp
  case switch v d cs =>
    obtain ⟨x, _, rfl⟩ := step
    cases e : cs.find? (fun c => mask 64 c.value == x) with
    | none => simp
    | some c => exact .inr ⟨c, List.mem_of_find?_eq_some e, rfl⟩

private theorem jumpBlock {f : Frame} {dest : String} {b : Block}
    (checked : check fn facts reads = true) (same : f.fn = fn)
    (links : edges fn facts reads f.block = true)
    (h : tracks f.rt info) (ok : blockOK facts reads info f.block = true)
    (empty : f.block.body = []) (localOk : localTerm f.block.term = true)
    (step : finish f.rt f.fn.ret f.block.term = some (.jump dest))
    (found : f.fn.blocks.find? (fun a => a.label == dest) = some b) :
    inv fn facts reads (.running ⟨f.fn, b, f.rt.arrive f.block.label⟩) := by
  rw [same] at found
  have edge := (jumps step).resolve_right (by simp [localOk])
  have destOK := List.all_eq_true.mp links dest edge
  rw [found, Option.any_some] at destOK
  have out : holds f.rt (outgoing facts f.block.label) := by
    intro n hn
    apply h.1
    simpa [empty] using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 n hn
  refine ⟨same, List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 b
    (List.mem_of_find?_eq_some found), arrive f.block.label (outgoing facts f.block.label),
    ⟨out, ?_⟩, destOK⟩
  intro pred src eq
  cases eq
  exact ⟨rfl, out⟩

private def follows (P : Control → Prop) (reads : Bool) (f : Frame) : Outcome → Prop
  | .ret _ => True
  | .tau y => loadStep reads (.running f) y → P y
  | .vis _ k => ∀ a, loadStep reads (.running f) (k a) → P (k a)

private theorem next_ok {f : Frame} (resolve : Resolve) (checked : check fn facts reads = true)
    (start : inv fn facts reads (.running f)) :
    follows (inv fn facts reads) reads f (next resolve f) := by
  obtain ⟨same, links, info, h, ok⟩ := start
  have failed (why) : follows (inv fn facts reads) reads f (fault why) :=
    fun _ _ => trivial
  unfold next
  cases body : f.block.body with
  | nil =>
    by_cases loc : localTerm f.block.term = true
    · simp only [loc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases move : finish f.rt f.fn.ret f.block.term with
      | none => exact failed _
      | some e =>
        cases e with
        | done => trivial
        | jump dest =>
          dsimp only
          cases found : f.fn.blocks.find? (fun a => a.label == dest) with
          | none => exact failed _
          | some b => exact fun _ => jumpBlock checked same links h ok body loc move found
    · simp only [show localTerm f.block.term = false by simp [loc], Bool.not_false, ↓reduceIte]
      exact failed _
  | cons st rest =>
    have valid : supported st.body = true := by
      have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
      rw [body, List.all_cons] at all
      exact (Bool.and_eq_true_iff.mp all).1
    by_cases inside : internal f.rt st.body = true
    · simp only [inside, ↓reduceIte]
      cases step : applyInstr f.rt st.result st.body with
      | none => exact failed _
      | some t =>
        apply continueBlock same links h ok body (fun _ ne => keep valid step ne)
        · intro ty inc eq
          rw [eq] at step
          refine ⟨?_, phi_preserves_source step⟩
          simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at step
          obtain ⟨_, _, _, _, rfl⟩ := step
          cases st.result <;> rfl
        intro n eq good load
        rw [eq] at step
        exact result h good load step
    · simp only [inside, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨name, i⟩ := st
      cases i <;> simp only [internal, supported, not_true_eq_false, Bool.false_eq_true] at inside valid
      case load ty ptr a =>
        dsimp only
        cases ac : access resolve f.rt ty ptr with
        | none => exact failed _
        | some pair =>
          intro res
          cases res with
          | faulted | unit => exact fun _ => trivial
          | poison | word =>
            apply continueBlock same links h ok body
            · intro m ne
              cases name with
              | none => rfl
              | some n => exact other _ (fun e => ne (congrArg some e.symm))
            · intro _ _ eq; contradiction
            · intro n _ _ load
              exact load ty ptr a rfl
      case store ty ptr v a =>
        have resumed : loadStep reads (.running f) (resume f rest f.rt) →
            inv fn facts reads (resume f rest f.rt) := by
          apply continueBlock same links h ok body (fun _ _ => rfl)
          · intro _ _ eq; contradiction
          intro n _ good
          contradiction
        dsimp only
        cases ac : access resolve f.rt ty ptr <;> cases val : evalScalar f.rt ty.bits v <;>
          try exact failed _
        rename_i pair x
        cases x <;> intro res <;> cases res <;> first | exact resumed | exact fun _ => trivial

private theorem boundParam (ps : List (String × Ty)) (args : List Word)
    (len : ps.length = args.length) {n : String} (mem : n ∈ ps.map Prod.fst) :
    ∃ v, (((ps.zip args).map fun p => (p.1.1, Scalar.word p.2)).find?
      (fun p => p.1 == n)).map Prod.snd = some (.word v) := by
  induction ps generalizing args with
  | nil => simp at mem
  | cons p ps ih =>
    cases args with
    | nil => simp at len
    | cons x args =>
      by_cases e : p.1 = n
      · exact ⟨x, by simp [e]⟩
      · simp [e, Ne.symm e] at mem ⊢
        simpa using ih args (by simpa using len) (by simpa using mem)

def entry (fn : Fn) (x : Control) : Prop :=
  ∃ args r, fn.params.length = args.length ∧ enter fn args r = some x

private theorem initial {x : Control} (start : entry fn x) (checked : check fn facts reads = true) :
    inv fn facts reads x := by
  obtain ⟨args, rt, len, pc⟩ := start
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at pc
  obtain ⟨b, found, rfl⟩ := pc
  have first := (Bool.and_eq_true_iff.mp checked).1
  rw [found, Option.any_some] at first
  refine ⟨rfl, List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 b
    (List.mem_of_find?_eq_some found), _, ⟨?_, ?_⟩, first⟩
  · exact fun _ hn => boundParam fn.params args len hn
  · intro pred src eq
    cases eq
    exact ⟨rfl, fun _ hn => boundParam fn.params args len hn⟩

/-- Every reached conditional terminator can evaluate its selector.
This property does not require execution to reach a terminator. -/
def safe : Control → Prop
  | .running f => f.block.body = [] →
    match f.block.term with
    | .cbr v .. => ∃ x, evalVal f.rt 1 v = some x
    | .switch v .. => ∃ x, evalVal f.rt 64 v = some x
    | _ => True
  | _ => True

private theorem dispatch {x : Control} (h : inv fn facts reads x) : safe x := by
  cases x with
  | running f =>
    obtain ⟨_, _, info, regs, ok⟩ := h
    intro empty
    have k := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    rw [empty, List.foldl_nil] at k
    have word (v : Val) (w : Nat) (ok : known info.regs v = true) : ∃ x, evalVal f.rt w v = some x := by
      obtain ⟨x, hx⟩ := value regs.1 ok w
      exact ⟨x, by simp [evalVal, hx, Scalar.concrete]⟩
    cases term : f.block.term <;> try trivial
    all_goals rw [term] at k; exact word _ _ k
  | _ => trivial

variable {p : Platform} {d : DeviceSpec} {b : Hardware.Binding} {c : CpuId}

private theorem frame {s u : Hardware.System p d} {l : Label}
    (step : (Hardware.machine p d b).step s l u) :
    (u.cpus c).control = (s.cpus c).control ∨
    (∀ fn facts reads, check fn facts reads = true → inv fn facts reads (s.cpus c).control →
      loadStep reads (s.cpus c).control (u.cpus c).control →
      inv fn facts reads (u.cpus c).control) := by
  cases step with
  | hardware h =>
    exact .inl (DMA.control_frame (base := platform p) (d := d) h c (.halted .poison)).1
  | cpu k _ run =>
    by_cases eq : k = c
    · subst k
      right
      intro fn facts reads checked start
      cases run with
      | ret => simp [setControl, inv]
      | tau f y pc move =>
        rw [pc] at start ⊢
        have h := next_ok (Hardware.resolve (p := p) (d := d) b s c) checked start
        rw [move] at h
        simpa [setControl, follows] using h
      | vis t f req cont res l pc move _ =>
        rw [pc] at start ⊢
        have h := next_ok (Hardware.resolve (p := p) (d := d) b s c) checked start
        rw [move] at h
        simpa [setControl] using h res
    · left
      cases run <;> simp [setControl, Ne.symm eq]
      rename_i handled
      cases handled <;> rfl

abbrev Target (p : Platform) (d : DeviceSpec) := DMA.platform (platform p) d

def loads (p : Platform) (d : DeviceSpec) (c : CpuId) : Contract (Target p d) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s u := loadStep true (s.cpus c).control (u.cpus c).control
  traceSafe _ := True

def contract (p : Platform) (d : DeviceSpec) (fn : Fn) (c : CpuId) : Contract (Target p d) where
  pre s := entry fn (s.cpus c).control
  post s := safe (s.cpus c).control
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def residual (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (init : Hardware.System p d) (reads : Bool) : List Assumption :=
  if reads then [requiresContract (Hardware.machine p d b) init "defined load results" (loads p d c)]
  else []

def Verified (fn : Fn) (reads : Bool) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (init : Hardware.System p d), entry fn (init.cpus c).control →
    AllAssumptionsHold (residual p d b c init reads) →
    ContractSatisfied (Hardware.machine p d b) init (contract p d fn c)

theorem verified (checked : check fn facts reads = true) : Verified fn reads := by
  intro p d b c init start ledger
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  let M := Hardware.machine p d b
  let proj := fun s : Hardware.System p d => (s.cpus c).control
  -- The implementation guarantee applies to reachable sources only.
  let R : MachineSemantics (Target p d) :=
    ⟨fun s l u => Reachable M init s ∧ M.step s l u⟩
  have run := Reachable.invariant_induction (M := M) (init := init)
    (Inv := fun s => Reachable M init s ∧ Reachable R init s)
    ⟨.refl _, .refl _⟩ (fun _ _ _ h step => ⟨h.1.step step, h.2.step ⟨h.1, step⟩⟩)
  intro s reached
  apply dispatch (fn := fn) (facts := facts) (reads := reads)
  refine View.frameLift_sound (M := R) (Inv := inv fn facts reads) proj
    (fun x _ y => inv fn facts reads x → inv fn facts reads y) ?_
    (initial start checked) (fun _ _ _ h step => step h) s (run s reached).2
  intro a l u edge
  rcases frame (c := c) (p := p) (d := d) (b := b) edge.2 with eq | move
  · exact .inl eq
  right
  intro h
  apply move fn facts reads checked h
  intro enabled
  subst reads
  have impl : ContractSatisfied M init (loads p d c) := ledger.1
  exact impl.stepGuar a l u edge.1 edge.2 rfl

theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    {init : Hardware.System p d} (proof : Verified fn reads)
    (start : entry fn (init.cpus c).control)
    (caller : AllAssumptionsHold
      (requiresContract (Hardware.machine p d b) init name (contract p d fn c) :: rest) → goal)
    (h : AllAssumptionsHold (residual p d b c init reads ++ rest)) : goal :=
  dischargeWith caller (proof p d b c init start) h

end Solver.EndToEnd.Dispatch
