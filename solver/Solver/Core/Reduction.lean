/-
  Solver.Core.Reduction — Right-mover reduction over the authoritative
  `MachineSemantics`. Steps of one agent that commute to the right past every
  step of every other agent are fused with that agent's next remaining step.
  The result is again a `MachineSemantics`, so invariants, views and
  certificates apply to it unchanged, and `reduced_safety` returns their
  conclusions to all interleavings of the original machine.

  Only right movers are fused. Classification of steps and the two commutation
  obligations are premises; `private_commutes` discharges them for steps which
  use only one processor's architectural and control state.
-/
import Solver.Core.Step

namespace Solver.Core

variable {P : Platform}

/-- A labelled transition relation owned by one agent. -/
abbrev LabelledStep (P : Platform) := MachineState P → Label → MachineState P → Prop

/-- Finite sequences of unlabelled steps. -/
inductive Chain {α : Type} (Q : α → α → Prop) : α → α → Prop where
  | refl (s : α) : Chain Q s s
  | head {s t u : α} : Q s t → Chain Q t u → Chain Q s u

theorem Chain.tail {α : Type} {Q : α → α → Prop} {s t u : α}
    (h : Chain Q s t) (last : Q t u) : Chain Q s u := by
  induction h with
  | refl => exact .head last (.refl _)
  | head first _ ih => exact .head first (ih last)

theorem Chain.mono {α : Type} {Q Q' : α → α → Prop} (le : ∀ s t, Q s t → Q' s t)
    {s t : α} (h : Chain Q s t) : Chain Q' s t := by
  induction h with
  | refl => exact .refl _
  | head first _ ih => exact .head (le _ _ first) ih

/-- A partition of a machine into agents, each with movable and remaining steps.
Commutation is required only at states reachable from `init`. -/
structure Movers (M : MachineSemantics P) (init : MachineState P) (Agent : Type) where
  move : Agent → LabelledStep P
  commit : Agent → LabelledStep P
  cover : ∀ s l t, M.step s l t → ∃ a, move a s l t ∨ commit a s l t
  move_sound : ∀ a s l t, move a s l t → M.step s l t
  commit_sound : ∀ a s l t, commit a s l t → M.step s l t
  past_move : ∀ a b, a ≠ b → ∀ s t u l m, Reachable M init s →
    move a s l t → move b t m u → ∃ v, move b s m v ∧ move a v l u
  past_commit : ∀ a b, a ≠ b → ∀ s t u l m, Reachable M init s →
    move a s l t → commit b t m u → ∃ v, commit b s m v ∧ move a v l u

namespace Movers
variable {M : MachineSemantics P} {init : MachineState P} {Agent : Type}
variable (R : Movers M init Agent)

def Own (a : Agent) (s t : MachineState P) : Prop := ∃ l, R.move a s l t
def Any (s t : MachineState P) : Prop := ∃ a, R.Own a s t
def Others (b : Agent) (s t : MachineState P) : Prop := ∃ a, a ≠ b ∧ R.Own a s t

/-- One agent's movable steps followed by one of its remaining steps, as a
single transition carrying the label of the latter. -/
def reduced : MachineSemantics P where
  step s l u := ∃ a t, Chain (R.Own a) s t ∧ R.commit a t l u

theorem own_reachable {a : Agent} {s t : MachineState P}
    (h : Chain (R.Own a) s t) (hs : Reachable M init s) : Reachable M init t := by
  induction h with
  | refl => exact hs
  | head first _ ih =>
      obtain ⟨l, step⟩ := first
      exact ih (hs.step (R.move_sound _ _ _ _ step))

/-- Every reduced execution is an execution of the original machine. -/
theorem reduced_reachable {s : MachineState P} (h : Reachable R.reduced init s) :
    Reachable M init s := by
  refine Reachable.invariant_induction (Inv := Reachable M init) (.refl init) ?_ s h
  rintro s l u hs ⟨a, t, moves, last⟩
  exact (R.own_reachable moves hs).step (R.commit_sound _ _ _ _ last)

private theorem move_past_own {a b : Agent} (ne : a ≠ b) {s t u : MachineState P}
    (hs : Reachable M init s) (first : R.Own a s t) (rest : Chain (R.Own b) t u) :
    ∃ v, Chain (R.Own b) s v ∧ R.Own a v u := by
  induction rest generalizing s with
  | refl => exact ⟨s, .refl _, first⟩
  | head next _ ih =>
      obtain ⟨l, hl⟩ := first
      obtain ⟨m, hm⟩ := next
      obtain ⟨v, moved, kept⟩ := R.past_move a b ne _ _ _ _ _ hs hl hm
      obtain ⟨w, chain, last⟩ :=
        ih (hs.step (R.move_sound _ _ _ _ moved)) ⟨l, kept⟩
      exact ⟨w, .head ⟨m, moved⟩ chain, last⟩

/-- Pending movable steps can be ordered with one chosen agent's steps first. -/
private theorem separate (b : Agent) {s u : MachineState P}
    (h : Chain R.Any s u) (hs : Reachable M init s) :
    ∃ t, Chain (R.Own b) s t ∧ Chain (R.Others b) t u := by
  induction h with
  | refl => exact ⟨_, .refl _, .refl _⟩
  | head first _ ih =>
      obtain ⟨a, l, step⟩ := first
      have ht := hs.step (R.move_sound _ _ _ _ step)
      obtain ⟨t, mine, others⟩ := ih ht
      rcases Classical.em (a = b) with rfl | ne
      · exact ⟨t, .head ⟨l, step⟩ mine, others⟩
      · obtain ⟨v, mine', moved⟩ := R.move_past_own ne hs ⟨l, step⟩ mine
        exact ⟨v, mine', .head ⟨a, ne, moved⟩ others⟩

private theorem commit_before {b : Agent} {s t u : MachineState P} {m : Label}
    (h : Chain (R.Others b) s t) (hs : Reachable M init s) (last : R.commit b t m u) :
    ∃ v, R.commit b s m v ∧ Chain R.Any v u := by
  induction h with
  | refl => exact ⟨u, last, .refl _⟩
  | head first _ ih =>
      obtain ⟨a, ne, l, step⟩ := first
      obtain ⟨v, committed, pending⟩ :=
        ih (hs.step (R.move_sound _ _ _ _ step)) last
      obtain ⟨w, early, late⟩ := R.past_commit a b ne _ _ _ _ _ hs step committed
      exact ⟨w, early, .head ⟨a, l, late⟩ pending⟩

/-- Every reachable state is a reduced reachable state followed by movable
steps whose agents have not yet taken their next remaining step. -/
theorem reduction {s : MachineState P} (h : Reachable M init s) :
    ∃ c, Reachable R.reduced init c ∧ Chain R.Any c s := by
  have result : Reachable M init s ∧ ∃ c, Reachable R.reduced init c ∧ Chain R.Any c s := by
    refine Reachable.invariant_induction
      (Inv := fun s => Reachable M init s ∧
        ∃ c, Reachable R.reduced init c ∧ Chain R.Any c s)
      ⟨.refl init, init, .refl init, .refl init⟩ ?_ s h
    rintro s l u ⟨hs, c, hc, pending⟩ step
    refine ⟨hs.step step, ?_⟩
    obtain ⟨a, move | commit⟩ := R.cover s l u step
    · exact ⟨c, hc, pending.tail ⟨a, l, move⟩⟩
    · have cr := R.reduced_reachable hc
      obtain ⟨t, mine, others⟩ := R.separate a pending cr
      obtain ⟨v, committed, rest⟩ :=
        R.commit_before others (R.own_reachable mine cr) commit
      exact ⟨v, hc.step ⟨a, t, mine, committed⟩, rest⟩
  exact result.2

/-- A property proved for reduced executions and preserved by movable steps
holds on every interleaving of the original machine. -/
theorem reduced_safety {Safe : MachineState P → Prop}
    (safe : ∀ c, Reachable R.reduced init c → Safe c)
    (stable : ∀ a s l t, Reachable M init s → R.move a s l t → Safe s → Safe t) :
    ∀ s, Reachable M init s → Safe s := by
  intro s h
  obtain ⟨c, hc, pending⟩ := R.reduction h
  have carry : ∀ {x y : MachineState P}, Chain R.Any x y →
      Reachable M init x → Safe x → Safe y := by
    intro x y chain
    induction chain with
    | refl => exact fun _ hx => hx
    | head first _ ih =>
        obtain ⟨a, l, step⟩ := first
        intro reach hx
        exact ih (reach.step (R.move_sound _ _ _ _ step)) (stable a _ _ _ reach step hx)
  exact carry pending (R.reduced_reachable hc) (safe c hc)

end Movers

/-- Architectural and control state of one processor; translation caches and
pending events stay outside, since other agents may change them. -/
abbrev Registers (P : Platform) := P.ArchState × P.ControlState

def registers (c : CpuId) (s : MachineState P) : Registers P :=
  ((s.cpus c).arch, (s.cpus c).control)

def setRegisters (c : CpuId) (v : Registers P) (s : MachineState P) : MachineState P :=
  { s with cpus := fun d =>
      if d = c then { s.cpus d with arch := v.1, control := v.2 } else s.cpus d }

@[simp] theorem registers_set (c : CpuId) (v : Registers P) (s : MachineState P) :
    registers c (setRegisters c v s) = v := by
  simp [registers, setRegisters]

@[simp] theorem set_set (c : CpuId) (v w : Registers P) (s : MachineState P) :
    setRegisters c v (setRegisters c w s) = setRegisters c v s := by
  unfold setRegisters
  congr 1
  funext d
  by_cases h : d = c <;> simp [h]

@[simp] theorem set_registers (c : CpuId) (s : MachineState P) :
    setRegisters c (registers c s) s = s := by
  have same : (fun d => if d = c then
      { s.cpus d with arch := (registers c s).1, control := (registers c s).2 }
      else s.cpus d) = s.cpus := by
    funext d
    by_cases h : d = c
    · subst h; simp [registers]
    · simp [h]
  simp only [setRegisters, same]

/-- A step determined by, and changing only, processor `c`'s registers. -/
def Private (c : CpuId) (next : Registers P → Label → Registers P → Prop) : LabelledStep P :=
  fun s l t => ∃ v, next (registers c s) l v ∧ t = setRegisters c v s

/-- A step that neither reads nor writes processor `c`'s registers. -/
structure Frames (c : CpuId) (x : LabelledStep P) : Prop where
  keeps : ∀ s l t, x s l t → registers c t = registers c s
  replace : ∀ s l t v, x s l t → x (setRegisters c v s) l (setRegisters c v t)

/-- A private step commutes to the right past any step framing its processor. -/
theorem private_commutes {c : CpuId} {next : Registers P → Label → Registers P → Prop}
    {x : LabelledStep P} (frame : Frames c x) {s t u : MachineState P} {l m : Label}
    (first : Private c next s l t) (second : x t m u) :
    ∃ v, x s m v ∧ Private c next v l u := by
  obtain ⟨w, run, rfl⟩ := first
  have kept : registers c u = w := by simpa using frame.keeps _ _ _ second
  have early := frame.replace _ _ _ (registers c s) second
  rw [set_set, set_registers] at early
  refine ⟨_, early, w, ?_, ?_⟩
  · simpa using run
  · rw [set_set, ← kept, set_registers]

/-- Private steps on distinct processors frame one another. -/
theorem private_frames {c d : CpuId} (ne : c ≠ d)
    (next : Registers P → Label → Registers P → Prop) :
    Frames c (Private d next) := by
  have other : ∀ (v : Registers P) s, registers d (setRegisters c v s) = registers d s := by
    intro v s
    simp [registers, setRegisters, Ne.symm ne]
  constructor
  · rintro s l t ⟨w, _, rfl⟩
    simp [registers, setRegisters, ne]
  · rintro s l t v ⟨w, run, rfl⟩
    refine ⟨w, by rwa [other], ?_⟩
    unfold setRegisters
    congr 1
    funext e
    by_cases hc : e = c
    · subst hc; simp [ne]
    · by_cases hd : e = d <;> simp [hc, hd, Ne.symm ne]

/-- The interleaving of per-processor private steps, per-processor remaining
steps (including delivery of events to that processor) and one environment. -/
def interleaved (next : CpuId → Registers P → Label → Registers P → Prop)
    (commit : CpuId → LabelledStep P) (env : LabelledStep P) : MachineSemantics P where
  step s l t := (∃ c, Private c (next c) s l t ∨ commit c s l t) ∨ env s l t

/-- Both commutation obligations follow from framing: other processors'
remaining steps and the environment do not read or write a processor's
registers. The environment is the agent `none` and has no movable steps. -/
def Movers.ofPrivate (next : CpuId → Registers P → Label → Registers P → Prop)
    (commit : CpuId → LabelledStep P) (env : LabelledStep P) (init : MachineState P)
    (commitFrames : ∀ c d, c ≠ d → Frames c (commit d))
    (envFrames : ∀ c, Frames c env) :
    Movers (interleaved next commit env) init (Option CpuId) where
  move a s l t := match a with
    | some c => Private c (next c) s l t
    | none => False
  commit a := match a with
    | some c => commit c
    | none => env
  cover s l t := by
    rintro (⟨c, h | h⟩ | h)
    · exact ⟨some c, .inl h⟩
    · exact ⟨some c, .inr h⟩
    · exact ⟨none, .inr h⟩
  move_sound a s l t h := by
    cases a with
    | none => exact h.elim
    | some c => exact .inl ⟨c, .inl h⟩
  commit_sound a s l t h := by
    cases a with
    | none => exact .inr h
    | some c => exact .inl ⟨c, .inr h⟩
  past_move a b ne s t u l m _ first second := by
    cases a with
    | none => exact first.elim
    | some c =>
      cases b with
      | none => exact second.elim
      | some d =>
        exact private_commutes
          (private_frames (fun eq => ne (congrArg some eq)) (next d)) first second
  past_commit a b ne s t u l m _ first second := by
    cases a with
    | none => exact first.elim
    | some c =>
      cases b with
      | none => exact private_commutes (envFrames c) first second
      | some d =>
        exact private_commutes
          (commitFrames c d (fun eq => ne (congrArg some eq))) first second

end Solver.Core
