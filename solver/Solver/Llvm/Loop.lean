import Solver.Llvm.Symbolic

/-!
Loop invariants for private LLVM executions. Symbolic replay unrolls a fixed
number of blocks, which cannot cover a trip count taken from an input. Here a
proof supplies an invariant at chosen cut points and a well-founded measure.
Every cut point either returns or reaches another one with a smaller measure.
The conclusion is a successful replay with some finite budget, and therefore
a machine execution. Shared accesses and external calls are not covered.
-/
namespace Klean.Llvm.Loop
open Effect

/-- Outcome of one dynamic block visit. A jump carries the register state
as seen by the phi nodes of its destination. -/
inductive Visit where
  | exit (frame : Frame) (v : Scalar)
  | goto (label : String) (r : Rt)

def visit (f : Fn) (label : String) (r : Rt) : Option Visit := do
  let blk ← f.blocks.find? (fun b => b.label == label)
  guard (localTerm blk.term)
  let t ← runInternal r blk.body
  match ← finish t f.ret blk.term with
  | .done x => return .exit ⟨f, { blk with body := [] }, t⟩ x
  | .jump dest => return .goto dest (t.arrive blk.label)

variable {f : Fn} {label dest last : String} {r t u : Rt} {frame : Frame} {v : Scalar}
  {post : Frame → Scalar → Prop}

/-- Reduce a visit to its terminator once the instructions have run. -/
theorem visit_body {blk : Block}
    (found : f.blocks.find? (fun b => b.label == label) = some blk)
    (ok : localTerm blk.term = true) (run : runInternal r blk.body = some t) :
    visit f label r = (finish t f.ret blk.term).map fun
      | .done x => .exit ⟨f, { blk with body := [] }, t⟩ x
      | .jump dest => .goto dest (t.arrive blk.label) := by
  cases h : finish t f.ret blk.term with
  | none => simp [visit, found, ok, run, h, guard]
  | some out => cases out <;> simp [visit, found, ok, run, h, guard]

theorem run_succ (f : Fn) (fuel : Nat) (r : Rt) (label : String) :
    runLocalFrame f (fuel + 1) r label = (visit f label r).bind fun
      | .exit frame v => some (frame, v)
      | .goto dest t => runLocalFrame f fuel t dest := by
  simp only [runLocalFrame, visit, Option.bind_eq_bind, Option.bind_assoc]
  refine Option.bind_congr fun blk _ => Option.bind_congr fun _ _ =>
    Option.bind_congr fun s _ => Option.bind_congr fun out _ => ?_
  cases out <;> rfl

/-- A larger block budget never changes a successful replay. -/
theorem run_mono {n m : Nat} {res : Frame × Scalar}
    (ok : runLocalFrame f n r label = some res) (le : n ≤ m) :
    runLocalFrame f m r label = some res := by
  induction n generalizing m r label with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [run_succ] at ok ⊢
    cases h : visit f label r with
    | none => simp [h] at ok
    | some out =>
      cases out with
      | exit => simpa [h] using ok
      | goto => exact ih (by simpa [h] using ok) (by omega)

/-- Total correctness from one block: some finite budget returns a state
satisfying the postcondition. Failure and divergence do not satisfy it. -/
def Returns (f : Fn) (label : String) (r : Rt) (post : Frame → Scalar → Prop) : Prop :=
  ∃ fuel frame v, runLocalFrame f fuel r label = some (frame, v) ∧ post frame v

theorem Returns.exit (h : visit f label r = some (.exit frame v)) (ok : post frame v) :
    Returns f label r post :=
  ⟨1, frame, v, by simp [run_succ, h], ok⟩

theorem Returns.goto (h : visit f label r = some (.goto dest t))
    (tail : Returns f dest t post) : Returns f label r post := by
  obtain ⟨fuel, frame, v, run, ok⟩ := tail
  exact ⟨fuel + 1, frame, v, by simp [run_succ, h, run], ok⟩

/-- A finite, nonempty chain of block edges. -/
inductive Reaches (g : Fn) : String → Rt → String → Rt → Prop where
  | edge {a x b y} (h : visit g a x = some (.goto b y)) : Reaches g a x b y
  | step {a x b y c z} (h : visit g a x = some (.goto b y))
      (tail : Reaches g b y c z) : Reaches g a x c z

theorem Returns.reaches (path : Reaches f label r last u)
    (tail : Returns f last u post) : Returns f label r post := by
  induction path with
  | edge h => exact .goto h tail
  | step h _ ih => exact .goto h (ih tail)

/-- The loop rule. Only cut points carry the invariant, so straight-line and
branching blocks between them need no annotation. Nested loops can use a
lexicographic measure. -/
theorem Returns.loop {α : Type} {rel : α → α → Prop} (wf : WellFounded rel)
    (measure : String → Rt → α) (Inv : String → Rt → Prop)
    (step : ∀ label r, Inv label r → Returns f label r post ∨
      ∃ dest t, Reaches f label r dest t ∧ Inv dest t ∧
        rel (measure dest t) (measure label r))
    (h : Inv label r) : Returns f label r post := by
  refine (InvImage.wf (fun c : String × Rt => measure c.1 c.2) wf).induction
    (C := fun c => Inv c.1 c.2 → Returns f c.1 c.2 post) (label, r) ?_ h
  intro c ih inv
  rcases step c.1 c.2 inv with done | ⟨dest, t, path, next, less⟩
  · exact done
  · exact .reaches path (ih (dest, t) less next)

/-- Every successful replay, whatever its budget, satisfies the total
specification, because replay is deterministic. -/
theorem Returns.sound {fuel : Nat} (h : Returns f label r post)
    (run : runLocalFrame f fuel r label = some (frame, v)) : post frame v := by
  obtain ⟨n, other, x, ok, spec⟩ := h
  have a := run_mono ok (Nat.le_max_left n fuel)
  rw [run_mono run (Nat.le_max_right n fuel)] at a
  cases a
  exact spec

/-- Partial correctness needs no measure: an invariant closed under block
edges constrains every successful replay. -/
theorem partial_sound {Inv : String → Rt → Prop}
    (exits : ∀ label r frame v, Inv label r →
      visit f label r = some (.exit frame v) → post frame v)
    (edges : ∀ label r dest t, Inv label r →
      visit f label r = some (.goto dest t) → Inv dest t)
    {fuel : Nat} (h : Inv label r)
    (run : runLocalFrame f fuel r label = some (frame, v)) : post frame v := by
  induction fuel generalizing label r with
  | zero => contradiction
  | succ fuel ih =>
    rw [run_succ] at run
    cases out : visit f label r with
    | none => simp [out] at run
    | some next =>
      cases next with
      | exit =>
        simp [out] at run
        obtain ⟨rfl, rfl⟩ := run
        exact exits _ _ _ _ h out
      | goto => exact ih (edges _ _ _ _ h out) (by simpa [out] using run)

/-- A symbolic path discharges the part of a proof after its last loop. -/
theorem Returns.of_symbolic {ι : Type} {s : Symbolic.State ι} {i : ι} {fuel : Nat}
    (ok : (Symbolic.compile f fuel label s).eval i = some (frame, v))
    (state : s i = some r) (spec : post frame v) : Returns f label r post := by
  have run := Symbolic.compile_sound f fuel label s i ok
  rw [state] at run
  exact ⟨fuel, frame, v, run, spec⟩

theorem Returns.entry_value {args : List Word}
    (h : Returns f "entry" (entryState f args r) post) :
    ∃ fuel frame v, runEntryValue f fuel args r = some v ∧ post frame v := by
  obtain ⟨fuel, frame, v, run, spec⟩ := h
  exact ⟨fuel, frame, v, runFn_of_frame run, spec⟩

open Solver.Core Solver.Machine Effect.Hardware in
/-- The loop proof exhibits an execution of the hardware machine. It is not a
termination guarantee under interference. The binding must keep private
blocks non-escaping. -/
theorem Returns.machine_path {args : List Word}
    (h : Returns f "entry" (entryState f args r) post)
    {p : Platform} {d : DeviceSpec} (b : Binding) (c : CpuId) (s : System p d)
    (pc : enter f args r = some (s.cpus c).control) :
    ∃ frame v n, post frame v ∧
      Steps (Hardware.machine p d b) s (List.replicate n .tau)
        (setControl (p := DMA.platform p d) s c (.halted v)) := by
  obtain ⟨fuel, frame, v, run, spec⟩ := h
  obtain ⟨blk, n, found, path⟩ := frame_path (p := p) (d := d) b c f run
  simp only [enter, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq] at pc
  obtain ⟨steps, ret⟩ := path s pc.symm
  refine ⟨frame, v, n + 1, spec, ?_⟩
  rw [List.replicate_succ']
  exact steps.trans (Steps.single ret)

/-- Register lookups let an invariant speak about loop-carried values
without fixing the order of the register list. -/
theorem get_set_self (r : Rt) (name : String) (v : Scalar) :
    (r.set name v).get name = some v := by simp [Rt.set, Rt.get]

theorem get_set_ne (r : Rt) {name other : String} (v : Scalar) (ne : other ≠ name) :
    (r.set name v).get other = r.get other := by
  simp only [Rt.set, Rt.get, List.find?_cons, beq_eq_false_iff_ne.mpr ne.symm,
    List.find?_filter]
  congr 2
  funext x
  by_cases h : x.1 = other <;> simp [h, ne]

end Klean.Llvm.Loop
