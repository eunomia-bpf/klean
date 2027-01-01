import Solver.Core.Contract
import Solver.EndToEnd.Dispatch
import Solver.EndToEnd.SSA

/-! Defined payloads at shared stores, including across loop back edges.
A certificate names registers whose every binding must be concrete. Loads
may return poison and arbitrary registers outside this set may carry it.
The claim also covers returning calls, whose results are never tracked. -/
namespace Solver.EndToEnd.DefinedStores
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect

structure Sources where
  keys : List String
  loads : Bool

def source (ns : Sources) : Val → Bool
  | .reg n => ns.keys.contains n
  | .poison | .undef => false
  | _ => true

def totalOp : BinOp → Bool
  | .add | .sub | .mul | .and | .or | .xor => true
  | _ => false

def produces (ns : Sources) : Instr → Bool
  | .load .. => ns.loads
  | .freeze .. => true
  | .binop op fl w a b =>
    (totalOp op && !fl.nsw && !fl.nuw && !fl.disjoint && source ns a && source ns b) ||
      (Dispatch.shiftInRange op fl (if w == 0 then 32 else w) b && source ns a && source ns b)
  | .alloca .. => true
  | .icmp _ _ a b => source ns a && source ns b
  | .select c _ a b => source ns c && source ns a && source ns b
  | .zext _ _ v false | .sext _ _ v => source ns v
  | .trunc _ _ v fl => !fl.nsw && !fl.nuw && source ns v
  | .gep _ base steps => source ns base && steps.all fun s => source ns s.value
  | .phi _ incoming => incoming.all fun x => source ns x.1
  | _ => false

def isPhi (st : Stmt) : Bool :=
  match st.body with
  | .phi .. => true
  | _ => false

/-- No phi follows any other instruction. The shared predecessor registers
are then read only before anything else in the block has run. -/
def phisLead (body : List Stmt) : Bool :=
  (body.dropWhile isPhi).all fun st => !isPhi st

def checkStmt (ns : Sources) (st : Stmt) : Bool :=
  (!(st.result.any ns.keys.contains) || produces ns st.body) &&
  match st.body with
  | .store _ _ v _ => source ns v
  | .call .. | .extram .. => false
  | _ => true

def check (fn : Fn) (ns : Sources) : Bool :=
  fn.blocks.any (fun b => b.label == "entry") &&
  fn.blocks.all fun b => localTerm b.term && phisLead b.body && b.body.all (checkStmt ns)

/-- `checkStmt` extended by calls that leave the function. Their result is
chosen by the callee, so it must not be a tracked register. -/
def checkReturningStmt (ns : Sources) (st : Stmt) : Bool :=
  match st.body with
  | .call c => Solver.EndToEnd.SSA.external c && !(st.result.any ns.keys.contains)
  | _ => checkStmt ns st

def checkReturning (fn : Fn) (ns : Sources) : Bool :=
  fn.blocks.any (fun b => b.label == "entry") &&
  fn.blocks.all fun b => localTerm b.term && phisLead b.body && b.body.all (checkReturningStmt ns)

/-- Stated on lookups: a return constrains only what the caller can read. -/
def Clean (ns : Sources) (r : Rt) : Prop :=
  ∀ n ∈ ns.keys, r.get n ≠ some .poison

theorem Clean.ofRegs {ns : Sources} {r : Rt} (h : ∀ x ∈ r.regs, x.2 ≠ .poison) : Clean ns r := by
  intro n _ bad
  obtain ⟨x, found, eq⟩ := Option.map_eq_some_iff.mp bad
  exact h x (List.mem_of_find?_eq_some found) eq

variable {ns : Sources} {r t : Rt}

theorem value (h : Clean ns r) {v : Val} (ok : source ns v = true) (w : Nat) :
    evalScalar r w v ≠ some .poison := by
  cases v <;> simp [evalScalar, source] at *
  · exact h _ ok

theorem bindClean {name : Option String} {v : Scalar} (h : Clean ns r)
    (ok : name.any ns.keys.contains = true → v ≠ .poison) :
    Clean ns (r.bindResult name v) := by
  cases name with
  | none => exact h
  | some n =>
    intro m key
    by_cases eq : m = n
    · subst m
      have ne := ok (by simpa using key)
      simpa [Rt.get, Rt.bindResult, Rt.set] using ne
    have other : (r.bindResult (some n) v).get m = r.get m := by
      unfold Rt.get Rt.bindResult Rt.set
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm eq), List.find?_filter]
      congr 2
      funext x
      by_cases hx : x.1 = m <;> simp [hx, eq]
    rw [other]
    exact h m key

private theorem unchanged {name : Option String} {i : Instr}
    (h : Clean ns r) (fresh : name.any ns.keys.contains = false)
    (step : applyInstr r name i = some t) : Clean ns t := by
  have keep (x : Scalar) := bindClean (name := name) (v := x) h (by simp [fresh])
  cases i with
  | _ =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at step
    repeat' first
      | (subst t; first | exact h | apply keep)
      | (obtain ⟨x, hx, step⟩ := step)
      | (cases step; apply keep)
      | (split at step; all_goals try simp only [Option.bind_eq_some_iff, Option.some.injEq] at step)

private theorem concrete {a : Val} {w : Nat} {x : Scalar} (h : Clean ns r)
    (ok : source ns a = true) (hx : evalScalar r w a = some x) : ∃ n, x = .word n := by
  cases x with
  | word n => exact ⟨n, rfl⟩
  | poison => exact (value h ok w hx).elim

/-- Each index is evaluated at its own width. This says nothing about
whether the address computation itself succeeds. -/
theorem gepIndices {steps : List GepStep} {xs : List Scalar} (h : Clean ns r)
    (ok : steps.all (fun s => source ns s.value) = true)
    (run : steps.mapM (fun s => evalScalar r s.ty.bits s.value) = some xs) :
    xs.contains .poison = false := by
  induction steps generalizing xs with
  | nil => cases run; rfl
  | cons s steps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp [List.mapM_cons, Option.bind_eq_some_iff] at run
    obtain ⟨_, hx, _, rest, rfl⟩ := run
    obtain ⟨x, rfl⟩ := concrete h ok.1 hx
    simpa [List.contains_cons, show (Scalar.poison == Scalar.word x) = false from rfl] using
      ih ok.2 rest

private theorem total {op : BinOp} {fl : Flags} {w x y} {z : Scalar}
    (good : totalOp op = true) (s : fl.nsw = false) (u : fl.nuw = false) (d : fl.disjoint = false)
    (eq : evalBinary op fl w (.word x) (.word y) = some z) : z ≠ .poison := by
  intro bad
  subst z
  cases op <;> simp [totalOp] at good <;> simp [evalBinary, deferred, evalBinop, s, u, d] at eq

private theorem shifted {op : BinOp} {fl : Flags} {w x y : Nat} {b : Val} {z : Scalar}
    {r : Rt} (ok : Dispatch.shiftInRange op fl w b = true) (read : evalScalar r w b = some (.word y))
    (eq : evalBinary op fl w (.word x) (.word y) = some z) : z ≠ .poison := by
  intro bad
  subst z
  have defined := Dispatch.shift_total (x := x) ok
    (show evalVal r w b = some y by simp [evalVal, read, Scalar.concrete])
  have kind := ok
  simp only [Dispatch.shiftInRange, Bool.and_eq_true] at kind
  cases found : evalBinop op fl w x y with
  | none => exact defined found
  | some v =>
    cases op <;> simp at kind <;> simp [evalBinary, deferred, found] at eq

/-- Only a load into a tracked register needs a defined result. Faults
and halted controls have no successor register file. -/
def LoadResult (ns : Sources) (st : Stmt) (t : Rt) : Prop :=
  match st with
  | ⟨some n, .load ..⟩ => ns.loads = true → n ∈ ns.keys → t.get n ≠ some .poison
  | _ => True

def ReadStep (ns : Sources) (f : Frame) (after : Control) : Prop :=
  match f.block.body, after with
  | st :: _, .running g => LoadResult ns st g.rt
  | _, _ => True

theorem loaded {name : Option String} {ty ptr align} {v : Scalar}
    (h : Clean ns r) (ok : checkStmt ns ⟨name, .load ty ptr align⟩ = true)
    (read : LoadResult ns ⟨name, .load ty ptr align⟩ (r.bindResult name v)) :
    Clean ns (r.bindResult name v) := by
  apply bindClean h
  intro key
  have enabled : ns.loads = true := by simpa [key, produces] using (Bool.and_eq_true_iff.mp ok).1
  cases name with
  | none => contradiction
  | some n =>
    have result := read enabled (by simpa using key)
    simpa [Rt.get, Rt.bindResult, Rt.set] using result

theorem internalClean {st : Stmt} (h : Clean ns r) (ok : checkStmt ns st = true)
    (saved : isPhi st = true → st.result.any ns.keys.contains = true → Clean ns r.phiSource)
    (step : applyInstr r st.result st.body = some t) (read : LoadResult ns st t) : Clean ns t := by
  obtain ⟨name, i⟩ := st
  cases key : name.any ns.keys.contains with
  | false => exact unchanged h key step
  | true =>
    have good : produces ns i = true := by simpa [key] using (Bool.and_eq_true_iff.mp ok).1
    cases i <;> simp [produces] at good
    all_goals
      simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at step
    case load =>
      obtain ⟨_, _, _, _, rfl⟩ := step
      exact loaded h ok read
    case phi ty incoming =>
      obtain ⟨⟨v, label⟩, found, x, hx, rfl⟩ := step
      obtain ⟨_, rfl⟩ :=
        concrete (saved rfl key) (good _ _ (List.mem_of_find?_eq_some found)) hx
      change Clean ns (r.bindResult name _)
      apply bindClean h
      simp
    case gep elem _ steps =>
      obtain ⟨_, hb, _, hi, step⟩ := step
      obtain ⟨x, rfl⟩ := concrete h good.1 hb
      have indices := gepIndices h (List.all_eq_true.mpr good.2) hi
      simp [indices, Scalar.concrete] at step
      cases he : gepOf r.mem elem x r steps <;> rw [he] at step <;> cases step
      apply bindClean h
      simp
    case binop =>
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := step
      rcases good with ⟨⟨⟨⟨⟨op, signed⟩, unsigned⟩, separate⟩, left⟩, right⟩ |
        ⟨⟨shift, left⟩, right⟩
      · obtain ⟨_, rfl⟩ := concrete h left hx
        obtain ⟨_, rfl⟩ := concrete h right hy
        exact bindClean h (fun _ => total op signed unsigned separate hz)
      · simp only [beq_iff_eq] at hx hy hz
        obtain ⟨_, rfl⟩ := concrete h left hx
        obtain ⟨_, rfl⟩ := concrete h right hy
        exact bindClean h (fun _ => shifted shift hy hz)
    case alloca elem count =>
      cases count with
      | none =>
        cases step
        exact bindClean h (fun _ => Scalar.noConfusion)
      | some count =>
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
        obtain ⟨n, _, rfl⟩ := step
        exact bindClean h (fun _ => Scalar.noConfusion)
    case icmp =>
      obtain ⟨x, hx, y, hy, step⟩ := step
      obtain ⟨_, rfl⟩ := concrete h good.1 hx
      obtain ⟨_, rfl⟩ := concrete h good.2 hy
      cases step
      apply bindClean h
      simp
    case select =>
      obtain ⟨x, hx, step⟩ := step
      obtain ⟨_, rfl⟩ := concrete h good.1.1 hx
      simp only at step
      split at step
      · cases step; apply bindClean h; simp
      split at step <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
      · obtain ⟨_, hy, rfl⟩ := step
        obtain ⟨_, rfl⟩ := concrete h good.1.2 hy
        apply bindClean h; simp
      · obtain ⟨_, hy, rfl⟩ := step
        obtain ⟨_, rfl⟩ := concrete h good.2 hy
        apply bindClean h; simp
    case freeze =>
      split at step
      · cases step; apply bindClean h; simp [Scalar.freeze]
      · simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
        obtain ⟨x, _, rfl⟩ := step
        apply bindClean h; cases x <;> simp [Scalar.freeze]
    all_goals obtain ⟨x, hx, rfl⟩ := step
    case zext fw tw v neg =>
      cases neg <;> simp at good
      obtain ⟨_, rfl⟩ := concrete h good hx
      apply bindClean h
      simp [evalZext, Scalar.map]
    case trunc fw tw v fl =>
      have ne := value h good.2 fw
      apply bindClean h
      cases x <;> simp [evalTrunc, good.1.1, good.1.2]
      exact (ne hx).elim
    all_goals
      have ne := value h good
      apply bindClean h
      cases x <;> simp [Scalar.map]
      exact (ne _ hx).elim

/-- A statement predicate no wider than the two checkers above. -/
private def Admits (ns : Sources) (A : Stmt → Bool) : Prop :=
  ∀ st, A st = true → checkStmt ns st = true ∨
    ((∃ c, st.body = .call c) ∧ st.result.any ns.keys.contains = false)

private theorem admits : Admits ns (checkStmt ns) := fun _ h => .inl h

private theorem admitsReturning : Admits ns (checkReturningStmt ns) := by
  intro st h
  unfold checkReturningStmt at h
  split at h
  · rename_i c eq
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact .inr ⟨⟨c, eq⟩, h.2⟩
  · exact .inl h

private theorem leadTail {st : Stmt} {rest : List Stmt} (h : phisLead (st :: rest) = true) :
    phisLead rest = true := by
  cases eq : isPhi st with
  | true => simpa [phisLead, eq] using h
  | false =>
    simp only [phisLead, List.dropWhile_cons, eq, Bool.false_eq_true, ↓reduceIte,
      List.all_cons, Bool.and_eq_true] at h
    refine List.all_eq_true.mpr fun x mem => List.all_eq_true.mp h.2 x ?_
    exact (List.dropWhile_sublist _).mem mem

private theorem noPhiNext {st : Stmt} {rest : List Stmt} (h : phisLead (st :: rest) = true)
    (other : isPhi st = false) : rest.head?.any isPhi = false := by
  cases rest with
  | nil => rfl
  | cons x xs =>
    simp only [phisLead, List.dropWhile_cons, other, Bool.false_eq_true, ↓reduceIte,
      List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2.1

/-- A block arrival leaves no saved registers, so phis read the current ones. -/
private theorem arrived {label : String} (h : Clean ns r) : Clean ns (r.arrive label).phiSource := h

private def Inv (ns : Sources) (A : Stmt → Bool) : Control → Prop
  | .running f => Clean ns f.rt ∧
      (f.block.body.head?.any isPhi = true → Clean ns f.rt.phiSource) ∧
      phisLead f.block.body = true ∧ f.block.body.all A = true ∧
      f.fn.blocks.all (fun b => localTerm b.term && phisLead b.body && b.body.all A) = true
  | _ => True

private def Safe (ns : Sources) (A : Stmt → Bool) (f : Frame) : Outcome → Prop
  | .ret _ => True
  | .tau t => ReadStep ns f t → Inv ns A t
  | .vis req k => (∀ a w, req ≠ .storePoison a w) ∧
      ∀ res, ReadStep ns f (k res) → Inv ns A (k res)

variable {A : Stmt → Bool}

private theorem safeFault {f : Frame} (why : String) : Safe ns A f (fault why) := by
  simp [fault, Safe, Inv]

private theorem safeNext {f : Frame} (sound : Admits ns A) (inv : Inv ns A (.running f))
    (resolve : Resolve) : Safe ns A f (next resolve f) := by
  obtain ⟨h, saved, lead, all, checked⟩ := inv
  unfold next
  cases body : f.block.body with
  | nil =>
    simp only
    split
    · apply safeFault
    split
    · apply safeFault
    · trivial
    split
    · apply safeFault
    rename_i b found
    have blocks := List.all_eq_true.mp checked
    have ok := blocks b (List.mem_of_find?_eq_some found)
    simp only [Bool.and_eq_true] at ok
    exact fun _ => ⟨h, fun _ => arrived h, ok.1.2, ok.2, checked⟩
  | cons st rest =>
    rw [body, List.all_cons, Bool.and_eq_true] at all
    rw [body] at lead
    have tail := leadTail lead
    have cont {u : Rt} (hu : Clean ns u)
        (hs : rest.head?.any isPhi = true → Clean ns u.phiSource) : Inv ns A (resume f rest u) :=
      ⟨hu, hs, tail, all.2, checked⟩
    have saved : isPhi st = true → Clean ns f.rt.phiSource := by simpa [body] using saved
    have after {u : Rt} (step : applyInstr f.rt st.result st.body = some u) :
        rest.head?.any isPhi = true → Clean ns u.phiSource := by
      intro more
      cases eq : isPhi st with
      | false => simp [noPhiNext lead eq] at more
      | true =>
        have old := saved eq
        obtain ⟨name, i⟩ := st
        cases i <;> simp [isPhi] at eq
        rw [phi_preserves_source step]
        exact old
    have stop (other : isPhi st = false) {u : Rt} :
        rest.head?.any isPhi = true → Clean ns u.phiSource := by
      simp [noPhiNext lead other]
    simp only
    split
    · split
      · rename_i u step
        intro read
        rcases sound st all.1 with ok | ⟨_, fresh⟩
        · exact cont (internalClean h ok (fun phi _ => saved phi) step (by
            simpa only [ReadStep, body, resume] using read)) (after step)
        · exact cont (unchanged h fresh step) (after step)
      · apply safeFault
    obtain ⟨name, i⟩ := st
    cases i <;> try exact safeFault _
    case call a =>
      have fresh : name.any ns.keys.contains = false := by
        rcases sound _ all.1 with ok | ⟨_, fresh⟩
        · simp [checkStmt] at ok
        · exact fresh
      have keep (v : Scalar) : Clean ns (f.rt.bindResult name v) :=
        bindClean h (by simp [fresh])
      simp only
      split
      · refine ⟨by simp, ?_⟩
        intro res _
        cases res <;> simp only
        all_goals repeat' split
        all_goals first
          | exact cont h (stop rfl) | exact cont (keep _) (stop rfl) | trivial
      · apply safeFault
    all_goals
      have ok : checkStmt ns ⟨name, _⟩ = true :=
        (sound _ all.1).resolve_right (fun ⟨⟨_, eq⟩, _⟩ => by cases eq)
    case load =>
      simp only
      split
      · refine ⟨by simp, ?_⟩
        intro res read
        cases res <;> try trivial
        all_goals
          refine cont (loaded h ok ?_) (stop rfl)
          simpa [ReadStep, body, resume] using read
      · apply safeFault
    case store ty _ v _ _ =>
      simp only
      have ne := value h (v := v) (Bool.and_eq_true_iff.mp ok).2 ty.bits
      split
      · refine ⟨by simp, ?_⟩
        intro res _
        cases res <;> first | trivial | exact cont h (stop rfl)
      · exact (ne (by assumption)).elim
      · apply safeFault

variable {p : Platform} {d : DeviceSpec} {b : Hardware.Binding} {c : CpuId}
  {s t : Hardware.System p d} {l : Label} {fn : Fn}

private def Advance (ns : Sources) (before : Control) (_ : Label) (after : Control) : Prop :=
  ∃ f resolve, before = .running f ∧ ReadStep ns f after ∧
    match next resolve f with
    | .tau x => after = x
    | .ret v => after = .halted v
    | .vis _ k => ∃ res, after = k res

def reads (p : Platform) (d : DeviceSpec) (c : CpuId) (ns : Sources) :
    Contract (DMA.platform (platform p) d) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s t := (t.cpus c).control ≠ (s.cpus c).control →
    ∀ f, (s.cpus c).control = .running f → ReadStep ns f (t.cpus c).control
  traceSafe _ := True

private theorem advanceStep (c : CpuId) (read : (reads p d c ns).guarantee s t)
    (step : Hardware.Interleave p d b s l t) :
    (t.cpus c).control = (s.cpus c).control ∨
      Advance ns (s.cpus c).control l (t.cpus c).control := by
  rcases frame step c with same | cpu
  · exact .inl same
  by_cases same : (t.cpus c).control = (s.cpus c).control
  · exact .inl same
  have read := read same
  right
  cases cpu with
  | tau f x pc h | ret f x pc h =>
    exact ⟨f, _, pc, read f pc, by rw [h]; simp [setControl]⟩
  | vis u f req k res l pc h _ =>
    exact ⟨f, _, pc, read f pc, by rw [h]; exact ⟨res, by simp [setControl]⟩⟩

private theorem preserve (sound : Admits ns A) (x : Control) (l : Label) (y : Control)
    (inv : Inv ns A x) (step : Advance ns x l y) : Inv ns A y := by
  obtain ⟨f, resolve, rfl, read, edge⟩ := step
  have safe := safeNext sound inv resolve
  cases h : next resolve f <;> rw [h] at edge safe
  · subst y; trivial
  · subst y; exact safe read
  · obtain ⟨res, rfl⟩ := edge
    exact safe.2 res read

/-- The CPU cannot even request a poison store, independent of translation
and whether a RAM or device handler would accept the access. -/
def NoPoison : Control → Prop
  | .running f => ∀ resolve a w k, next resolve f ≠ .vis (.storePoison a w) k
  | _ => True

def Entry (fn : Fn) (x : Control) : Prop :=
  ∃ args r, enter fn args r = some x

private theorem unpoisoned {x : Control} (sound : Admits ns A) (inv : Inv ns A x) :
    NoPoison x := by
  cases x with
  | running f =>
    intro resolve a w k bad
    have safe := safeNext sound inv resolve
    rw [bad] at safe
    exact safe.1 a w rfl
  | _ => trivial

private theorem initial {x : Control}
    (ok : fn.blocks.all (fun b => localTerm b.term && phisLead b.body && b.body.all A) = true)
    (start : Entry fn x) : Inv ns A x := by
  obtain ⟨args, r, start⟩ := start
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at start
  obtain ⟨blk, found, rfl⟩ := start
  have blocks := List.all_eq_true.mp ok
  have good := blocks blk (List.mem_of_find?_eq_some found)
  simp only [Bool.and_eq_true] at good
  have clean : Clean ns { r with
      regs := (fn.params.zip args).map (fun (x, v) => (x.1, Scalar.word v)),
      mem := r.mem, pred := "", phiRegs := none } := by
    refine .ofRegs fun x mem => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    simp
  exact ⟨clean, fun _ => clean, good.1.2, good.2, ok⟩

/-- An LLVM step by this CPU can clear RAM marks but cannot set any.
The guarantee is scoped to its transitions, even when the system also
admits a raw write with an identical event label. -/
def contract (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (fn : Fn) : Contract (DMA.platform (platform p) d) where
  pre s := Entry fn (s.cpus c).control
  post s := NoPoison (s.cpus c).control
  rely _ _ := True
  guarantee s t := ∀ l, Effect.Step (DMA.platform p d) (Hardware.resolve b s c)
    (Hardware.Handle p d b) c s l t → ∀ a, t.memorySys.poison a = true → s.memorySys.poison a = true
  traceSafe _ := True

theorem marks (safe : NoPoison (s.cpus c).control) :
    (contract p d b c fn).guarantee s t := by
  intro label cpu a
  cases cpu with
  | tau | ret => exact id
  | vis u f req k res l pc h handled =>
    rw [pc] at safe
    cases handled with
    | write =>
      simp only [setControl, DMA.store, DMA.mark]
      split <;> simp
    | writePoison | ioPoison => exact (safe _ _ _ _ h).elim
    | _ => exact id

/-- An explicit implementation obligation only for load-dependent payloads. -/
def residual (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (s : Hardware.System p d) (ns : Sources) : List Assumption :=
  if ns.loads then
    [⟨"defined load results", .softwareContract,
      ContractSatisfied (Hardware.machine p d b) s (reads p d c ns)⟩]
  else []

private theorem readGuarantee
    (holds : AllAssumptionsHold (residual p d b c s ns))
    {u : Hardware.System p d} (reach : Reachable (Hardware.machine p d b) s u)
    (step : Hardware.Interleave p d b u l t) : (reads p d c ns).guarantee u t := by
  unfold residual at holds
  split at holds
  · exact (show ContractSatisfied (Hardware.machine p d b) s (reads p d c ns) from
      holds.1).stepGuar u l t reach step
  rename_i off
  intro _ f _
  unfold ReadStep
  split
  · unfold LoadResult
    split <;> simp [off]
  · trivial

def Verified (fn : Fn) (ns : Sources) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (s : Hardware.System p d), Entry fn (s.cpus c).control →
      AllAssumptionsHold (residual p d b c s ns) →
      ContractSatisfied (Hardware.machine p d b) s (contract p d b c fn)

theorem verified (ok : check fn ns = true) : Verified fn ns := by
  intro p d b c s start holds
  -- Contract guarantees apply at reachable sources. Retain precisely
  -- those edges and transport every run from the original entry.
  let M := Hardware.machine p d b
  let R : MachineSemantics (DMA.platform (platform p) d) :=
    ⟨fun u l t => Reachable M s u ∧ M.step u l t⟩
  have runs := Reachable.invariant_induction (M := M) (init := s)
    (Inv := fun u => Reachable M s u ∧ Reachable R s u)
    ⟨.refl _, .refl _⟩ (fun _ _ _ h step => ⟨h.1.step step, h.2.step ⟨h.1, step⟩⟩)
  have post : ∀ t, Reachable M s t → NoPoison (t.cpus c).control := by
    intro t reach
    have inv := View.frameLift_sound (M := R)
      (fun u => (u.cpus c).control) (Advance ns)
      (fun _ _ _ step => advanceStep c (readGuarantee holds step.1 step.2) step.2)
      (initial (Bool.and_eq_true_iff.mp ok).2 start) (preserve admits) t (runs t reach).2
    exact unpoisoned admits inv
  exact ⟨start, fun u _ _ reach _ => marks (post u reach), post, fun _ _ _ => trivial⟩

theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : Verified fn ns) (start : Entry fn (s.cpus c).control)
    (caller : AllAssumptionsHold
      (⟨name, .softwareContract, ContractSatisfied (Hardware.machine p d b) s
        (contract p d b c fn)⟩ :: rest) → goal)
    (holds : AllAssumptionsHold (residual p d b c s ns)) :
    AllAssumptionsHold rest → goal :=
  contract_discharge_sound caller (proof p d b c s start holds)

/-! ### Calls that return

On `Dispatch.returning` a callee may leave shared state arbitrary, including
poison bytes, and return any value. The claim covers the stores of this
invocation only. -/

/-- The control effect of a returning call. -/
private def Resumed (before : Control) (_ : Label) (after : Control) : Prop :=
  ∃ f name a rest t, before = .running f ∧ f.block.body = ⟨name, .call a⟩ :: rest ∧
    (∀ m, name ≠ some m → t.get m = f.rt.get m) ∧ after = resume f rest t

private theorem returnedInv {x y : Control} (inv : Inv ns (checkReturningStmt ns) x)
    (step : Resumed x l y) : Inv ns (checkReturningStmt ns) y := by
  obtain ⟨f, name, a, rest, t, rfl, body, keeps, rfl⟩ := step
  obtain ⟨clean, _, lead, all, blocks⟩ := inv
  rw [body] at lead
  rw [body, List.all_cons, Bool.and_eq_true] at all
  have noPhi := noPhiNext lead rfl
  refine ⟨?_, fun more => by simp [noPhi] at more, leadTail lead, all.2, blocks⟩
  have fresh : name.any ns.keys.contains = false := by
    have ok := all.1
    simp only [checkReturningStmt, Bool.and_eq_true, Bool.not_eq_true'] at ok
    exact ok.2
  intro m key
  rw [keeps m (by rintro rfl; simp [key] at fresh)]
  exact clean m key

def returnResidual (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (s : Hardware.System p d) (ns : Sources) : List Assumption :=
  if ns.loads then
    [⟨"defined load results", .softwareContract,
      ContractSatisfied (Dispatch.returning p d b c) s (reads p d c ns)⟩]
  else []

private theorem returningRead
    (holds : AllAssumptionsHold (returnResidual p d b c s ns))
    {u : Hardware.System p d} (reach : Reachable (Dispatch.returning p d b c) s u)
    (step : Hardware.Interleave p d b u l t) : (reads p d c ns).guarantee u t := by
  unfold returnResidual at holds
  split at holds
  · exact (show ContractSatisfied (Dispatch.returning p d b c) s (reads p d c ns) from
      holds.1).stepGuar u l t reach (.inl step)
  rename_i off
  intro _ f _
  unfold ReadStep
  split
  · unfold LoadResult
    split <;> simp [off]
  · trivial

def VerifiedReturning (fn : Fn) (ns : Sources) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (s : Hardware.System p d), Entry fn (s.cpus c).control →
      AllAssumptionsHold (returnResidual p d b c s ns) →
      ContractSatisfied (Dispatch.returning p d b c) s (contract p d b c fn)

theorem verifiedReturning (ok : checkReturning fn ns = true) : VerifiedReturning fn ns := by
  intro p d b c s start holds
  let M := Dispatch.returning p d b c
  let R : MachineSemantics (DMA.platform (platform p) d) :=
    ⟨fun u l t => Reachable M s u ∧ M.step u l t⟩
  have runs := Reachable.invariant_induction (M := M) (init := s)
    (Inv := fun u => Reachable M s u ∧ Reachable R s u)
    ⟨.refl _, .refl _⟩ (fun _ _ _ h step => ⟨h.1.step step, h.2.step ⟨h.1, step⟩⟩)
  have post : ∀ t, Reachable M s t → NoPoison (t.cpus c).control := by
    intro t reach
    refine unpoisoned admitsReturning (View.frameLift_sound (M := R)
      (Inv := Inv ns (checkReturningStmt ns))
      (fun u => (u.cpus c).control)
      (fun x a y => Advance ns x a y ∨ Resumed x a y) ?_
      (initial (Bool.and_eq_true_iff.mp ok).2 start)
      (fun x a y h step => step.elim (preserve admitsReturning x a y h) (returnedInv h))
      t (runs t reach).2)
    intro u a v step
    rcases step.2 with hw | ret
    · exact (advanceStep c (returningRead holds step.1 hw) hw).imp_right .inl
    · right
      right
      cases ret with
      | resume w f name call rest t pc body external keeps =>
        exact ⟨f, name, call, rest, t, pc, body, keeps, by simp [setControl]⟩
  exact ⟨start, fun u _ _ reach _ => marks (post u reach), post, fun _ _ _ => trivial⟩

theorem VerifiedReturning.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : VerifiedReturning fn ns) (start : Entry fn (s.cpus c).control)
    (caller : AllAssumptionsHold
      (⟨name, .softwareContract, ContractSatisfied (Dispatch.returning p d b c) s
        (contract p d b c fn)⟩ :: rest) → goal)
    (holds : AllAssumptionsHold (returnResidual p d b c s ns)) :
    AllAssumptionsHold rest → goal :=
  contract_discharge_sound caller (proof p d b c s start holds)

end Solver.EndToEnd.DefinedStores
