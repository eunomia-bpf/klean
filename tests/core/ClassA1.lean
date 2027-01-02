import Solver.Core.CallerContracts
import Solver.Machine.Memory
import Solver.Resource.Capabilities

namespace Tests.ClassA1
open Solver.Core ByteEffects Separation CallerContracts
open Solver.Resource ContextTyping Capabilities

private theorem frame_after_write (m : PhysicalMemory) (a : PhysAddr) (width : Nat)
    (data : Nat → UInt8) (visible : Region) (apart : Disjoint (span a width) visible) :
    Agree visible (write m a width data) m :=
  frame_preserve apart (write_visible_frame fun _ h => h)

private theorem preserve_field {α : Type} (m : PhysicalMemory) (a b : PhysAddr)
    (i j : Nat) (data : Nat → UInt8) (view : PhysicalMemory → α)
    (locality : Local (span b j) view) (before : a.toNat + i ≤ b.toNat)
    (fits : b.toNat + j ≤ 2 ^ 64) :
    view (write m a i data) = view m :=
  disjoint_read locality (disjoint_spans before fits) (write_visible_frame fun _ h => h)

-- The existing memory commit supplies a concrete one-byte instance.
private theorem commit_frame {P : Platform} {mode : Solver.Machine.Memory.MemoryModel}
    (x : Solver.Machine.Memory.State P mode) (cpu : CpuId) (a : PhysAddr) (b : UInt8)
    (visible : Region) (apart : Disjoint (fun p => p = a) visible) :
    Agree visible (Solver.Machine.Memory.commit x cpu a b).memory x.memory := by
  apply frame_preserve apart
  intro p out
  exact ite_eq_right out

private def store (P : Platform) (a : PhysAddr) : Body P Nat Nat :=
  fun arg x result y used => result = arg + 1 ∧
    y = { x with memory := write x.memory a 1 (fun _ => UInt8.ofNat arg) } ∧ used = span a 1

private def spec (P : Platform) (a : PhysAddr) (minArg : Nat) : Spec P Nat Nat where
  pre arg _ := minArg ≤ arg
  post arg _ result _ := result = arg + 1
  frame x y := y.cpus = x.cpus
  writes := span a 1

private theorem store_ok (P : Platform) (a : PhysAddr) (n : Nat) :
    Implements (store P a) (spec P a n) := by
  rintro arg x _ _ _ _ ⟨rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, fun _ h => h, ?_⟩
  exact write_visible_frame (base := a) (width := 1)
    (data := fun _ => UInt8.ofNat arg) fun _ h => h

private theorem two_calls {P : Platform} (a b : PhysAddr) (arg : Nat)
    (x y : MachineState P) (result : Nat) (used visible : Region)
    (left : Disjoint (span a 1) visible) (right : Disjoint (span b 1) visible)
    (run : CallerContracts.seq (store P a) (store P b) arg x result y used) :
    result = arg + 2 ∧ y.cpus = x.cpus ∧ Agree visible y.memory x.memory := by
  have checked := (store_ok P a 0).seq (store_ok P b 1) (by
    intro value _ mid _ post
    change mid = value + 1 at post
    change 1 ≤ mid
    omega)
  have caller : CallerMeets (fun _ _ => True) ((spec P a 0).seq (spec P b 1)) :=
    fun _ _ _ => Nat.zero_le _
  have h := call_rule checked caller trivial run
  obtain ⟨mid, _, h₁, h₂⟩ := h.post
  obtain ⟨_, f₁, f₂⟩ := h.frame
  exact ⟨(show result = mid + 1 from h₂).trans (congrArg Nat.succ h₁),
    Eq.trans f₂ f₁, h.preserve (disjoint_union left right)⟩

private theorem nested_sleep (c : Context) (s : State) :
    (sleepAllowed (c.nest .task) s ↔ sleepAllowed c s) ∧
    ¬ sleepAllowed (c.nest .softirq) s ∧ ¬ sleepAllowed (c.nest .hardirq) s ∧
    ¬ sleepAllowed (c.nest .nmi) s := by
  simp [sleep_nested]

private theorem acquisition_blocks_sleep {T : Type} {t : Tree} {c : Context}
    {count n f b rest mark stack} {u : State} {op : Operation T} {held : List T}
    (positive : 0 < n)
    (step : Step t ⟨count, false, ⟨f, b, .acq n :: rest, mark⟩ :: stack⟩ u)
    (h : Permitted op c u held) : op.maySleep = false :=
  h.non_sleeping (acquire_no_sleep positive step)

private theorem grant_monotonicity {T : Type} {op : Operation T} {c : Context} {s : State}
    {small large : List T} (sub : small ⊆ large) (ok : Permitted op c s small) :
    Permitted op c s large ∧ op.requires ⊆ large :=
  ⟨ok.mono sub, (ok.mono sub).1⟩

private theorem atomic_containment {T : Type} {t : Tree} {op : Operation T} {c : Context}
    {s u : State} {held kept limit : List T} (atomic : c.atomic = true)
    (step : CapabilityStep t op c s u held kept) (sub : held ⊆ limit) :
    op.maySleep = false ∧ op.requires ⊆ limit ∧ kept ⊆ limit :=
  ⟨step.permitted.non_sleeping (atomic_no_sleep atomic), capability_preservation step sub⟩

example : Permitted (Token := Nat) ⟨[1], true⟩ ⟨.task, false, false⟩ ⟨0, false, []⟩ [1, 2] :=
  by decide +kernel

example : span 0xffffffffffffffff 2 0 := by decide +kernel
example : ¬ span 0xffffffffffffffff 1 0 := by decide +kernel

#print axioms frame_after_write
#print axioms preserve_field
#print axioms commit_frame
#print axioms store_ok
#print axioms two_calls
#print axioms nested_sleep
#print axioms acquisition_blocks_sleep
#print axioms grant_monotonicity
#print axioms atomic_containment

end Tests.ClassA1
