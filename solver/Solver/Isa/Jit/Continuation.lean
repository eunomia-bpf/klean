import Solver.Isa.Dispatch

/-! Calls with a nonempty or empty intervening computation. The table
selects instructions at the current PC. Each row checks its own fetch
and dynamic preconditions. The return link can reside in a register
or in memory. A callee may spill it and restore it before returning. -/
namespace Solver.Isa.Jit.Continuation
open Solver.Core Solver.Isa.Dispatch EnvSpec

variable {p : Platform}

structure Row (p : Platform) where
  ready : p.ArchState → Prop
  label : CpuId → p.ArchState → Label
  run : p.ArchState → p.ArchState
  update : p.ArchState → p.ArchState
  correct : ∀ a, ready a → run a = update a

def Row.rule (r : Row p) (f : p.ArchState → p.ArchState) : CpuRule p :=
  fun i c l d => r.ready c.arch ∧ l = r.label i c.arch ∧ d = { c with arch := f c.arch }

def Row.entry (r : Row p) : Entry p where
  actual := r.rule r.run
  effect := r.rule r.update
  sound := by
    rintro i c l d ⟨h, eq, rfl⟩
    exact ⟨h, eq, by rw [r.correct _ h]⟩

abbrev Word := BitVec 64
abbrev FamilyTable (p : Platform) := Word → Option (Row p)

structure Link (p : Platform) where
  pc : p.ArchState → Word
  call : Row p
  exit : Row p
  next : p.ArchState → Word
  saved : p.ArchState → Word
  save : ∀ a, call.ready a → saved (call.update a) = next a
  resume : ∀ b, exit.ready b → pc (exit.update b) = saved b

namespace Link
variable (k : Link p) (table : FamilyTable p)

def lookup : Lookup p := fun _ c => (table (k.pc c.arch)).map Row.entry

def machine (env : MachineSemantics p) :=
  CpuRule.interleave (issue (k.lookup table) Entry.actual) env

def simulation (env : MachineSemantics p) :
    ForwardSim (k.machine table env)
      (CpuRule.interleave (issue (k.lookup table) Entry.effect) env) some :=
  CpuRule.interleaveSim env (Dispatch.refine _)

def put (r : Row p) (i : CpuId) (s : MachineState p) : MachineState p :=
  replaceCpu s i { s.cpus i with arch := r.update (s.cpus i).arch }

theorem issue_row (env : MachineSemantics p) (r : Row p) (i : CpuId) (s : MachineState p)
    (found : table (k.pc (s.cpus i).arch) = some r) (ready : r.ready (s.cpus i).arch) :
    (k.machine table env).step s (r.label i (s.cpus i).arch) (put r i s) := by
  refine Or.inl ⟨i, _, ⟨r.entry, by simp [lookup, found], ready, rfl, ?_⟩, rfl⟩
  rw [r.correct _ ready]

/-- Every body step may be a different instruction or an environment
event. Only the saved address at the exit must match the call. The
site's own compiler marker follows the return event. -/
theorem replay (env : MachineSemantics p) (site : Asm.Site) (i : CpuId)
    {s t : MachineState p} {tr : Trace}
    (first : table (k.pc (s.cpus i).arch) = some k.call)
    (start : k.call.ready (s.cpus i).arch)
    (body : Steps (k.machine table env) (put k.call i s) tr t)
    (last : table (k.pc (t.cpus i).arch) = some k.exit)
    (done : k.exit.ready (t.cpus i).arch)
    (link : k.saved (t.cpus i).arch = k.saved ((put k.call i s).cpus i).arch) :
    let u := put k.exit i t
    Steps (marked (k.machine table env) site i) s
      (k.call.label i (s.cpus i).arch :: (tr ++ siteTrace site i (k.exit.label i (t.cpus i).arch))) u ∧
    k.pc (u.cpus i).arch = k.next (s.cpus i).arch ∧ (u.cpus i).control = (t.cpus i).control := by
  have lift {a b : MachineState p} {ls : Trace} (h : Steps (k.machine table env) a ls b) :
      Steps (marked (k.machine table env) site i) a ls b := by
    induction h with
    | refl => exact .refl _
    | step step _ ih => exact .step (.inl step) ih
  refine ⟨.step (.inl (k.issue_row table env _ i s first start))
    ((lift body).trans (marked_steps site i (k.issue_row table env _ i t last done))), ?_⟩
  simp only [put, replaceCpu, ite_true] at link ⊢
  exact ⟨(k.resume _ done).trans (link.trans (k.save _ start)), trivial⟩

end Link

/-- Transfer a register or byte relation through the whole body. Families
supply a preservation proof on their updates. Other CPUs stutter on the
local projection. Environment interference is a separate premise. -/
theorem frame (k : Link p) (table : FamilyTable p) (env : MachineSemantics p)
    (i : CpuId) (inv : p.ArchState → Prop)
    (rows : ∀ a r, table (k.pc a) = some r → r.ready a → inv a → inv (r.update a))
    (interference : ∀ s l t, env.step s l t → inv (s.cpus i).arch → inv (t.cpus i).arch)
    {s t : MachineState p} {tr : Trace} (path : Steps (k.machine table env) s tr t)
    (init : inv (s.cpus i).arch) : inv (t.cpus i).arch := by
  apply Steps.invariant_induction (Inv := fun u => inv (u.cpus i).arch) _ path init
  rintro a l b ih (⟨j, d, ⟨e, found, step⟩, rfl⟩ | h)
  · by_cases eq : i = j
    · subst j
      unfold Link.lookup at found
      obtain ⟨r, selected, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨ready, _, rfl⟩ := r.entry.sound _ _ _ _ step
      simpa only [replaceCpu, ite_true] using rows _ r selected ready ih
    · simpa only [replaceCpu, ite_eq_right eq] using ih
  · exact interference _ _ _ h ih

end Solver.Isa.Jit.Continuation
