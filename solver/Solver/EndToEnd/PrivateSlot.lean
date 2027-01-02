import Solver.Flow.AccessOrder
import Solver.Flow.ReadOnly

/-! Function-local `alloca` slots whose address does not escape.

`Effect.Step` sends every access outside `Rt.privateBlocks` to the bus, and no
instruction adds to that list. Here the selected CPU instead runs an integer
access through a non-escaping slot register, and each lifetime marker on it, on
the memory of its own frame.
This is a second machine beside `Hardware.machine`, whose steps and theorems
are unchanged. Other CPUs keep the existing semantics.

Both checks are the existing ones applied to the function without its slot
accesses and markers. No premise about the embedding is needed. -/
namespace Solver.EndToEnd.PrivateSlot
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

/-! ### Escape check -/

/-- Operands that use a value for anything but the address of an access. -/
def operands : Instr → List Val
  | .checked _ _ _ a b | .binop _ _ _ a b | .icmp _ _ a b | .extram _ _ a b
  | .icmpSameSign _ _ a b => [a, b]
  | .zext _ _ v _ | .sext _ _ v | .trunc _ _ v _ | .extractvalue v _ | .freeze _ v
  | .ptrtoint _ v => [v]
  | .select c _ t f => [c, t, f]
  | .gep _ base steps => base :: steps.map (·.value)
  | .load .. => []
  | .store _ _ value _ => [value]
  | .alloca _ count _ => count.toList
  | .phi _ incoming => incoming.map Prod.fst
  | .call c =>
    match c.callee with
    | .indirect v => v :: c.args
    | _ => c.args
  | .insertvalue v x _ => [v, x]

def termOperands : Term → List Val
  | .ret v => v.toList
  | .cbr c _ _ => [c]
  | .switch v _ _ => [v]
  | _ => []

def isAlloca : Instr → Bool
  | .alloca .. => true
  | _ => false

/-- The object of a lifetime marker under one of its two intrinsic names, with
or without the older size argument. Narrower than `lifetimeMarker`, which
matches any callee with a marker prefix. -/
def slotMarker (c : Call) : Option Val :=
  match c.callee with
  | .fn n =>
    if (n == "llvm.lifetime.start.p0" || n == "llvm.lifetime.end.p0") && c.args.length ≤ 2
    then lifetimeMarker c else none
  | _ => none

/-- A lifetime marker on the object that register `n` names. -/
def marks (n : String) : Instr → Bool
  | .call c => slotMarker c == some (.reg n)
  | _ => false

/-- The register has one definition, which is an `alloca`, and its value is
an operand only of lifetime markers on it. Loads and stores may use it only as
their address. -/
def nonEscaping (f : Fn) (n : String) : Bool :=
  !(f.params.any fun a => a.1 == n) &&
  (match (f.blocks.flatMap (·.body)).filter (fun st => st.result == some n) with
    | [st] => isAlloca st.body
    | _ => false) &&
  f.blocks.all fun a =>
    (a.body.all fun st => marks n st.body || !(operands st.body).contains (.reg n)) &&
    !(termOperands a.term).contains (.reg n)

def slotAccess (f : Fn) (st : Stmt) : Bool :=
  match st.body with
  | .load (.i _) (.reg n) _ | .store (.i _) (.reg n) _ _ => nonEscaping f n
  | .call c =>
    match slotMarker c with
    | some (.reg n) => nonEscaping f n
    | _ => false
  | _ => false

def eraseBlock (f : Fn) (a : Block) : Block :=
  { a with body := a.body.filter fun st => !slotAccess f st }

/-- The function as seen by the bus: without its slot accesses. -/
def erase (f : Fn) : Fn := { f with blocks := f.blocks.map (eraseBlock f) }

def eraseFrame (x : Frame) : Frame := ⟨erase x.fn, eraseBlock x.fn x.block, x.rt⟩

def eraseControl : Control → Control
  | .running x => .running (eraseFrame x)
  | x => x

private def eraseOutcome : Outcome → Outcome
  | .ret v => .ret v
  | .tau x => .tau (eraseControl x)
  | .vis req k => .vis req fun res => eraseControl (k res)

def atSlot : Control → Bool
  | .running x =>
    match x.block.body with
    | st :: _ => slotAccess x.fn st
    | [] => false
  | _ => false

private theorem find_erase (f : Fn) (label : String) :
    (erase f).blocks.find? (fun a => a.label == label) =
      (f.blocks.find? (fun a => a.label == label)).map (eraseBlock f) := by
  rw [erase, List.find?_map]
  rfl

/-- Away from a slot access, erasure commutes with the SSA step. -/
private theorem next_erase (resolve : Resolve) (x : Frame)
    (away : atSlot (.running x) = false) :
    Effect.next resolve (eraseFrame x) = eraseOutcome (Effect.next resolve x) := by
  obtain ⟨f, ⟨label, body, term⟩, rt⟩ := x
  have ret : (erase f).ret = f.ret := rfl
  cases body with
  | nil =>
    cases tail : localTerm term
    · simp only [Effect.next, eraseFrame, eraseBlock, List.filter_nil, tail, Bool.not_false,
        ↓reduceIte]
      rfl
    cases exit : finish rt f.ret term with
    | none =>
      simp only [Effect.next, eraseFrame, eraseBlock, List.filter_nil, tail, ret, exit,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    | some out =>
      cases out with
      | done v =>
        simp only [Effect.next, eraseFrame, eraseBlock, List.filter_nil, tail, ret, exit,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, eraseOutcome]
      | jump target =>
        simp only [Effect.next, eraseFrame, eraseBlock, List.filter_nil, tail, ret, exit,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, find_erase]
        cases f.blocks.find? (fun a => a.label == target) <;> rfl
  | cons st rest =>
    have keep : slotAccess f st = false := away
    have same : eraseFrame ⟨f, ⟨label, st :: rest, term⟩, rt⟩ =
        ⟨erase f, ⟨label, st :: rest.filter (fun st => !slotAccess f st), term⟩, rt⟩ := by
      simp [eraseFrame, eraseBlock, keep]
    rw [same]
    simp only [Effect.next]
    cases inside : internal rt st.body
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.body <;> dsimp only <;> repeat' split
      all_goals first
        | rfl
        | (simp only [eraseOutcome]
           congr 1
           funext res
           cases res <;> dsimp only
           all_goals repeat' split
           all_goals rfl)
    · simp only [↓reduceIte]
      cases applyInstr rt st.result st.body <;> rfl

/-! ### Machine -/

/-- One slot access or lifetime marker on the memory of the frame. An access
outside the slot or with an unusable value faults. -/
def slotStep (x : Frame) (st : Stmt) (rest : List Stmt) : Control :=
  match applyInstr x.rt st.result st.body with
  | some t => resume x rest t
  | none => .faulted "invalid instruction"

/-- The slot step is the existing private-access rule for a slot block that is
listed in `Rt.privateBlocks`. -/
theorem slot_agrees (resolve : Resolve) {x : Frame} {st : Stmt} {rest : List Stmt} {n : String}
    {q : Word} {t : Rt}
    (body : x.block.body = st :: rest)
    (access : (∃ w a, st.body = .load (.i w) (.reg n) a) ∨
      ∃ w v a, st.body = .store (.i w) (.reg n) v a)
    (bound : evalVal x.rt 64 (.reg n) = some q) (live : blockOf q ≠ 0)
    (listed : blockOf q ∈ x.rt.privateBlocks)
    (run : applyInstr x.rt st.result st.body = some t) :
    Effect.next resolve x = .tau (slotStep x st rest) := by
  have inside : internal x.rt st.body = true := by
    have priv : privatePtr x.rt (.reg n) = true := by simp [privatePtr, bound, live, listed]
    rcases access with ⟨w, a, eq⟩ | ⟨w, v, a, eq⟩ <;> simp [eq, internal, priv]
  simp [Effect.next, body, inside, run, slotStep]

variable {p : Platform} {d : DeviceSpec}

/-- A step of the selected CPU. Only a slot access or slot marker differs from
`selected`, and it needs no address translation because it issues nothing. -/
inductive Own (b : Binding) (c : CpuId) (s : System p d) : Label → System p d → Prop where
  | slot (x : Frame) (st : Stmt) (rest : List Stmt)
      (pc : (s.cpus c).control = .running x) (body : x.block.body = st :: rest)
      (priv : slotAccess x.fn st = true) :
      Own b c s .tau (setControl s c (slotStep x st rest))
  | shared {l t} (away : atSlot (s.cpus c).control = false)
      (ready : Ready (p := p) (d := d) b s c) (run : selected b c s l t) : Own b c s l t

inductive Interleave (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    System p d → Label → System p d → Prop where
  | hardware {s l t} (h : DMA.Step (platform p) d s l t) : Interleave p d b c s l t
  | other {s l t} (j : CpuId) (ne : j ≠ c) (ready : Ready (p := p) (d := d) b s j)
      (h : selected b j s l t) : Interleave p d b c s l t
  | own {s l t} (h : Own b c s l t) : Interleave p d b c s l t

def machine (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    MachineSemantics (DMA.platform (platform p) d) := ⟨Interleave p d b c⟩

/-- `machine` where a call that leaves the function may also return. -/
def returning (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    MachineSemantics (DMA.platform (platform p) d) :=
  ⟨fun s l t => Interleave p d b c s l t ∨ Dispatch.CallReturn c s l t⟩

variable {b : Binding} {c : CpuId} {s t : System p d} {l : Label}

private theorem local_of_slotAccess {f : Fn} {name : Option String} {a : Call}
    (h : slotAccess f ⟨name, .call a⟩ = true) : localCall a = true := by
  have marker : (lifetimeMarker a).isSome = true := by
    cases found : lifetimeMarker a with
    | some _ => rfl
    | none =>
      have none' : slotMarker a = none := by
        unfold slotMarker
        split
        · split <;> simp [found]
        · rfl
      simp [slotAccess, none'] at h
  simp [localCall, marker]

/-- A slot marker never takes the external-return edge, so its only step on the
selected CPU is `Own.slot`. -/
theorem no_return_at_slot (at_ : atSlot (s.cpus c).control = true) :
    ¬ Dispatch.CallReturn c s l t := by
  intro h
  cases h with
  | resume u x name a rest rt pc body external keeps =>
    rw [pc] at at_
    simp only [atSlot, body] at at_
    rw [local_of_slotAccess at_] at external
    cases external

private theorem frame (step : Interleave p d b c s l t) :
    (t.cpus c).control = (s.cpus c).control ∨ Own b c s l t := by
  cases step with
  | hardware h => exact .inl (DMA.control_frame (base := platform p) (d := d) h c (s.cpus c).control).1
  | other j ne ready h =>
    left
    have ne' : c ≠ j := Ne.symm ne
    cases h with
    | tau | ret => simp [setControl, ne']
    | vis u _ _ _ _ _ _ _ handled =>
      simp only [setControl, ite_eq_right ne']
      rcases Handle.refines handled with hw | ⟨same, _⟩
      · exact (DMA.control_frame (base := platform p) (d := d) hw c (s.cpus c).control).1
      · rw [same]
  | own h => exact .inr h

private theorem enter_erase {f : Fn} {args : List Word} {r : Rt} {x : Control}
    (entry : enter f args r = some x) : enter (erase f) args r = some (eraseControl x) := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at entry ⊢
  obtain ⟨a, found, rfl⟩ := entry
  exact ⟨eraseBlock f a, by rw [find_erase, found]; rfl, rfl⟩

/-! ### Write exclusion -/

private def Good (A : Stmt → Bool) (x : Control) : Prop := ReadOnly.valid A (eraseControl x)

variable {A : Stmt → Bool}

private def Kept (s t : System p d) (l : Label) : Prop :=
  t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ ReadOnly.readLabel l

private theorem ownReads (h : Own b c s l t)
    (safe : ∀ (r : Resolve) (x : Frame), ReadOnly.valid A (.running x) →
      ReadOnly.safe A (Effect.next r x))
    (ok : Good A (s.cpus c).control) : Good A (t.cpus c).control ∧ Kept s t l := by
  cases h with
  | slot x st rest pc body priv =>
    refine ⟨?_, rfl, rfl, trivial⟩
    rw [pc] at ok
    simp only [setControl, ↓reduceIte, slotStep]
    split
    · simpa [Good, ReadOnly.valid, eraseControl, eraseFrame, eraseBlock, resume, body, priv]
        using ok
    · trivial
  | shared away ready run =>
    have moved : ∀ (x : Frame), (s.cpus c).control = .running x →
        ReadOnly.safe A (eraseOutcome (Effect.next (Hardware.resolve b s c) x)) := by
      intro x pc
      rw [pc] at ok away
      rw [← next_erase _ _ away]
      exact safe _ _ ok
    cases run with
    | tau x y pc edge =>
      have good := moved x pc
      rw [edge] at good
      exact ⟨by simpa [setControl, Good] using (show ReadOnly.valid A (eraseControl y) from good),
        rfl, rfl, trivial⟩
    | ret => exact ⟨by simp [setControl, Good, eraseControl, ReadOnly.valid], rfl, rfl, trivial⟩
    | vis u x req k res l pc edge handled =>
      have good := moved x pc
      rw [edge] at good
      exact ⟨by simpa [setControl, Good] using good.2 res,
        ReadOnly.handler (t := u) handled good.1⟩

private theorem callReads (h : Dispatch.CallReturn c s l t)
    (ok : Good (fun st => ReadOnly.acceptsReturning st) (s.cpus c).control) :
    Good (fun st => ReadOnly.acceptsReturning st) (t.cpus c).control := by
  cases h with
  | resume u x name a rest rt pc body external keeps =>
    rw [pc] at ok
    obtain ⟨all, here⟩ := ok
    simp only [setControl, ↓reduceIte]
    refine ⟨all, ?_⟩
    cases slot : slotAccess x.fn ⟨name, .call a⟩ <;>
      simp_all [eraseFrame, eraseBlock]

def writeContract (b : Binding) (c : CpuId) (A : Stmt → Bool) :
    Contract (DMA.platform (platform p) d) where
  pre s := ReadOnly.valid A (eraseControl (s.cpus c).control)
  post s := ∀ l t, Own b c s l t →
    t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ ReadOnly.readLabel l
  rely _ _ := True
  guarantee s t := ReadOnly.valid A (eraseControl (s.cpus c).control) →
    ReadOnly.valid A (eraseControl (t.cpus c).control)
  traceSafe _ := True

/-- No step of this invocation writes shared memory, on either machine. -/
def WritesExcluded (M : ∀ (p : Platform) (d : DeviceSpec), Binding → CpuId →
      MachineSemantics (DMA.platform (platform p) d))
    (A : Stmt → Bool) (f : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (r : Rt),
    ∃ x, enter f args r = some x ∧ ContractSatisfied (M p d b c)
      (setControl (p := DMA.platform p d) s c x) (writeContract b c A)

private theorem excluded {f : Fn}
    {M : ∀ (p : Platform) (d : DeviceSpec), Binding → CpuId →
      MachineSemantics (DMA.platform (platform p) d)}
    (ok : ((erase f).blocks.find? (fun a => a.label == "entry")).isSome = true)
    (blocks : (erase f).blocks.all (fun a => localTerm a.term && a.body.all A) = true)
    (keeps : ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) (s t : System p d) l,
      (M p d b c).step s l t → Good A (s.cpus c).control → Good A (t.cpus c).control)
    (safe : ∀ (r : Resolve) (x : Frame), ReadOnly.valid A (.running x) →
      ReadOnly.safe A (Effect.next r x)) :
    WritesExcluded M A f := by
  intro p d b c s args r
  rw [find_erase, Option.isSome_map] at ok
  obtain ⟨a, found⟩ := Option.isSome_iff_exists.mp ok
  let x := Control.running ⟨f, a, entryState f args r⟩
  have entry : enter f args r = some x := by simp [enter, found, x]
  have start : Good A x := ⟨blocks, List.all_eq_true.mp blocks (eraseBlock f a)
    (List.mem_map_of_mem (List.mem_of_find?_eq_some found))⟩
  let init := setControl (p := DMA.platform p d) s c x
  have initial : Good A (init.cpus c).control := by simpa [init, setControl] using start
  refine ⟨x, entry, initial, fun u l v _ step inv => keeps p d b c u v l step inv, ?_,
    fun _ _ _ => trivial⟩
  intro u reach l t step
  have inv := Reachable.invariant_induction (M := M p d b c) (init := init)
    (Inv := fun u => Good A (u.cpus c).control) initial
    (fun _ _ _ h edge => keeps _ _ _ _ _ _ _ edge h) u reach
  exact (ownReads step safe inv).2

/-- `ReadOnly.check` of the function without its slot accesses and markers. -/
def readOnly (f : Fn) : Bool := ReadOnly.check (erase f)

def readOnlyReturning (f : Fn) : Bool := ReadOnly.checkReturning (erase f)

theorem readOnly_verified {f : Fn} (ok : readOnly f = true) :
    WritesExcluded machine (fun st => ReadOnly.accepts st) f := by
  obtain ⟨existsEntry, blocks⟩ := Bool.and_eq_true_iff.mp ok
  have safe := fun (r : Resolve) (x : Frame) =>
    ReadOnly.safe_next (A := fun st => ReadOnly.accepts st) (f := x) r (fun _ => ReadOnly.accepted)
  refine excluded existsEntry blocks (fun p d b c s t l step inv => ?_) safe
  rcases frame step with same | own
  · rwa [same]
  · exact (ownReads own safe inv).1

theorem readOnly_verifiedReturning {f : Fn} (ok : readOnlyReturning f = true) :
    WritesExcluded returning (fun st => ReadOnly.acceptsReturning st) f := by
  obtain ⟨existsEntry, blocks⟩ := Bool.and_eq_true_iff.mp ok
  have safe := fun (r : Resolve) (x : Frame) =>
    ReadOnly.safe_next (A := fun st => ReadOnly.acceptsReturning st) (f := x) r
      (fun _ => ReadOnly.acceptedReturning)
  refine excluded existsEntry blocks (fun p d b c s t l step inv => ?_) safe
  rcases step with hw | ret
  · rcases frame hw with same | own
    · rwa [same]
    · exact (ownReads own safe inv).1
  · exact callReads ret inv

/-! ### Read before write -/

variable {m : List String} {late returns : Bool} {fn : Fn}

private abbrev Ordered (returns : Bool) (m : List String) (late : Bool) (x : Control) : Prop :=
  AccessOrder.Inv returns m late (eraseControl x)

private def Moves (returns : Bool) (m : List String) (late : Bool) (l : Label) (x : Control) :
    Prop :=
  Ordered returns m late x ∧ (AccessOrder.writes l = true → Ordered returns m true x) ∧
    (late = true → AccessOrder.reads l = false)

private theorem ownOrder (h : Own b c s l t) (ok : Ordered returns m late (s.cpus c).control) :
    Moves returns m late l (t.cpus c).control := by
  cases h with
  | slot x st rest pc body priv =>
    refine ⟨?_, by simp [AccessOrder.writes], fun _ => rfl⟩
    rw [pc] at ok
    simp only [setControl, ↓reduceIte, slotStep]
    split
    · simpa [Ordered, AccessOrder.Inv, eraseControl, eraseFrame, eraseBlock, resume, body, priv]
        using ok
    · trivial
  | shared away ready run =>
    have moved : ∀ (x : Frame), (s.cpus c).control = .running x →
        AccessOrder.Safe returns m late
          (eraseOutcome (Effect.next (Hardware.resolve b s c) x)) := by
      intro x pc
      rw [pc] at ok away
      rw [← next_erase _ _ away]
      exact AccessOrder.progress _ ok
    cases run with
    | tau x y pc edge =>
      have good := moved x pc
      rw [edge] at good
      simp only [setControl, ↓reduceIte]
      exact ⟨good, by simp [AccessOrder.writes], fun _ => rfl⟩
    | ret =>
      simp [Moves, Ordered, eraseControl, AccessOrder.Inv, setControl, AccessOrder.reads,
        AccessOrder.writes]
    | vis u x req k res l pc edge handled =>
      have good := moved x pc
      rw [edge] at good
      simp only [setControl, ↓reduceIte]
      exact AccessOrder.handled (k := fun res => eraseControl (k res)) good handled

private theorem callOrder (h : Dispatch.CallReturn c s l t)
    (ok : Ordered true m late (s.cpus c).control) : Moves true m late l (t.cpus c).control := by
  cases h with
  | resume u x name a rest rt pc body external keeps =>
    rw [pc] at ok
    obtain ⟨all, phase, order, tail⟩ := ok
    have next : Ordered true m late (Effect.resume x rest rt) := by
      refine ⟨all, phase, order, ?_⟩
      cases slot : slotAccess x.fn ⟨name, .call a⟩ <;>
        simp_all [eraseFrame, eraseBlock, AccessOrder.scan]
    simp only [setControl, ↓reduceIte]
    exact ⟨next, by simp [AccessOrder.writes], fun _ => rfl⟩

/-- After a shared write by this invocation, it reads no shared memory. Slot
accesses are neither. -/
def orderContract (b : Binding) (c : CpuId)
    (M : MachineSemantics (DMA.platform (platform p) d)) (fn : Fn) :
    Contract (DMA.platform (platform p) d) where
  pre s := AccessOrder.Entry fn (s.cpus c).control
  post s := ∀ l t, Own b c s l t → AccessOrder.writes l = true →
    ∀ u, Reachable M t u → ∀ label v, Own b c u label v → AccessOrder.reads label = false
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def ReadsFirst (M : ∀ (p : Platform) (d : DeviceSpec), Binding → CpuId →
      MachineSemantics (DMA.platform (platform p) d)) (fn : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d), AccessOrder.Entry fn (s.cpus c).control →
      ContractSatisfied (M p d b c) s (orderContract b c (M p d b c) fn)

private theorem ordered
    {M : ∀ (p : Platform) (d : DeviceSpec), Binding → CpuId →
      MachineSemantics (DMA.platform (platform p) d)}
    (ok : AccessOrder.check (erase fn) m returns = true)
    (moves : ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) (s t : System p d) l
      late, (M p d b c).step s l t → Ordered returns m late (s.cpus c).control →
        Ordered returns m late (t.cpus c).control) :
    ReadsFirst M fn := by
  intro p d b c s start
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  have init : Ordered returns m false (s.cpus c).control := by
    obtain ⟨args, rt, entry⟩ := start
    simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at entry
    obtain ⟨a, found, pc⟩ := entry
    rw [← pc]
    exact AccessOrder.block (a := eraseBlock fn a) ok
      (List.mem_map_of_mem (List.mem_of_find?_eq_some found)) (by simp) _
  have lift {late : Bool} {u v : System p d} (inv : Ordered returns m late (u.cpus c).control)
      (reach : Reachable (M p d b c) u v) : Ordered returns m late (v.cpus c).control :=
    Reachable.invariant_induction (M := M p d b c) (init := u)
      (Inv := fun w => Ordered returns m late (w.cpus c).control) inv
      (fun _ _ _ h edge => moves _ _ _ _ _ _ _ _ edge h) v reach
  intro u reach l t issue write v path label z nextStep
  have after := (ownOrder issue (lift init reach)).2.1 write
  exact (ownOrder nextStep (lift after path)).2.2 rfl

/-- `AccessOrder.check` of the function without its slot accesses and markers. -/
def readsFirst (fn : Fn) (marked : List String) (returns : Bool := false) : Bool :=
  AccessOrder.check (erase fn) marked returns

theorem readsFirst_verified (ok : readsFirst fn m = true) : ReadsFirst machine fn := by
  refine ordered (returns := false) ok (fun p d b c s t l late step inv => ?_)
  rcases frame step with same | own
  · rwa [same]
  · exact (ownOrder own inv).1

theorem readsFirst_verifiedReturning (ok : readsFirst fn m true = true) :
    ReadsFirst returning fn := by
  refine ordered (returns := true) ok (fun p d b c s t l late step inv => ?_)
  rcases step with hw | ret
  · rcases frame hw with same | own
    · rwa [same]
    · exact (ownOrder own inv).1
  · exact (callOrder ret inv).1

end Solver.EndToEnd.PrivateSlot
