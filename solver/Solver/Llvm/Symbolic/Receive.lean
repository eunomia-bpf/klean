import Solver.Machine.DMA.Receive
import Solver.Llvm.Symbolic.Ram

/-!
Connect a checked inbound DMA window to symbolic LLVM execution.
The window may interleave other CPUs and hardware. Replay keeps the actual
endpoint's registers, translations and all bytes outside the selected region.
-/
namespace Klean.Llvm.Symbolic.Receive
open Solver.Core Solver.Machine Effect Effect.Hardware DMA.Receive

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t init : System p d} {r : Region} {tr : Trace} {out : Writes}

theorem projection (p : Platform) (d : DeviceSpec) (b : Binding) :
    Projects (base := platform p) (d := d) (Hardware.machine p d b) := by
  suffices ∀ (s t u : System p d) a r l, Represents (base := platform p) (d := d) r s t a →
      Interleave p d b t l u → quiet r l = true →
      Represents (base := platform p) (d := d) r s u (advance a l) from this
  intro s t u a r l inv step ok
  cases step with
  | hardware hw => exact inv.step hw ok
  | cpu cpu _ h =>
    cases h with
    | tau | ret => exact ⟨inv.unique, inv.tracks, inv.agrees⟩
    | vis _ _ _ _ _ _ _ _ handled =>
      rcases handled.refines with hw | ⟨rfl, why, rfl⟩
      · have nextInv := inv.step hw ok
        exact ⟨nextInv.unique, nextInv.tracks, nextInv.agrees⟩
      · exact ⟨inv.unique, inv.tracks, inv.agrees⟩

/-- No uniqueness assumption on a supplied queue snapshot is needed if
the snapshot is reachable from an empty queue. -/
theorem received (empty : init.iommu.outstanding = [])
    (reach : Reachable (Hardware.machine p d b) init s)
    (run : Steps (Hardware.machine p d b) s tr t)
    (ok : check r s.iommu.outstanding tr = some out) :
    Agrees (base := platform p) (d := d) r s t out ∧
      ∀ x ∈ t.iommu.outstanding, writes r x = false := by
  have uniq := DMA.Drain.unique_reachable (queue_projection p d b)
    (by simp [DMA.Drain.Unique, DMA.Drain.multiplicity, empty]) reach
  exact check_sound (projection p d b) run uniq ok

def overlay (r : Region) (s t : System p d) (out : Writes) : System p d :=
  { t with
    memory := fun pa => if r pa then out[pa]?.getD (s.memory pa) else t.memory pa
    memorySys := { t.memorySys with
      poison := fun pa => if r pa then out[pa]?.isNone && s.memorySys.poison pa else t.memorySys.poison pa } }

theorem overlay_eq (h : Agrees (base := platform p) (d := d) r s t out) :
    overlay (p := p) (d := d) r s t out = t := by
  have bytes : (fun pa => if r pa then out[pa]?.getD (s.memory pa) else t.memory pa) = t.memory := by
    funext pa
    split
    · exact (h pa (by assumption)).1.symm
    · rfl
  have marks : (fun pa => if r pa then out[pa]?.isNone && s.memorySys.poison pa
      else t.memorySys.poison pa) = t.memorySys.poison := by
    funext pa
    split
    · exact (h pa (by assumption)).2.symm
    · rfl
  unfold overlay
  rw [bytes, marks]

/-- The summary is usable for any translated LLVM path, including a loop
with a symbolic trip count. Failure to reconstruct the bytes is not a proof. -/
def Consumes (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (r : Region) (s : System p d) (tr : Trace) (t : System p d) (post : Ram.Post p d)
    (io : Option (Ram.Samples d) := none) : Prop :=
  ∃ out, check r s.iommu.outstanding tr = some out ∧
    ∃ fuel, Ram.Returns p d b c fuel (overlay (p := p) (d := d) r s t out) post io

variable {post : Ram.Post p d} {io : Option (Ram.Samples d)}

/-- For each matching prefix, exhibit one uninterrupted LLVM continuation.
The binding still decides whether a virtual access observes the buffer. -/
theorem machine_path (empty : init.iommu.outstanding = [])
    (reach : Reachable (Hardware.machine p d b) init s)
    (run : Steps (Hardware.machine p d b) s tr t)
    (cert : Consumes p d b c r s tr t post io) :
    ∃ tail u x, Steps (Hardware.machine p d b) s (tr ++ tail) u ∧
      u.iommu = t.iommu ∧ (∀ tx ∈ u.iommu.outstanding, writes r tx = false) ∧
      (u.cpus c).control = .halted x ∧ post tail u x := by
  obtain ⟨_, ok, _, consume⟩ := cert
  obtain ⟨agree, done⟩ := received empty reach run ok
  rw [overlay_eq agree] at consume
  obtain ⟨tail, u, x, path, _, pins, halt, result⟩ := Ram.machine_path consume
  exact ⟨_, _, _, run.trans path, pins, by rw [pins]; exact done, halt, result⟩

/-- Outstanding reads can still pin the region. Require the full drain
check and release of CPU references before revoking and flushing mappings. -/
theorem reclaim (empty : init.iommu.outstanding = [])
    (reach : Reachable (Hardware.machine p d b) init s)
    (run : Steps (Hardware.machine p d b) s tr t)
    (cert : Consumes p d b c r s tr t
      (fun tail u x => post tail u x ∧ ∀ cpu, (u.memorySys.refs cpu).any r = false) io)
    (drain : DMA.Drain.check r s.iommu.outstanding tr = true) :
    ∃ tail u x z, Steps (Hardware.machine p d b) s (tr ++ tail) u ∧
      (u.cpus c).control = .halted x ∧ post tail u x ∧
      Steps (Hardware.machine p d b) u [.tau, .tau, .tau] z ∧
      DMA.Free (base := platform p) (d := d) z r ∧
      ∀ rest v, Steps (Hardware.machine p d b) z rest v →
        DMA.Isolated (base := platform p) (d := d) v r ∧ (∀ l ∈ rest, DMA.Avoids r l) ∧
        ∀ pa, r pa = true → v.memory pa = u.memory pa ∧
          v.memorySys.poison pa = u.memorySys.poison pa := by
  obtain ⟨tail, u, x, path, pins, _, halt, result, refs⟩ := machine_path empty reach run cert
  have none := DMA.Drain.check_sound (queue_projection p d b) run drain
  have ready : DMA.drained (base := platform p) (d := d) u r := by
    refine ⟨refs, ?_⟩
    rw [pins]
    exact List.any_eq_false.mpr fun tx mem => by simp [none tx mem]
  have safe := DMA.teardown_isolated (base := platform p) (d := d) u r ready
  have release := DMA.Step.free (DMA.flushAll (DMA.revokeRegion u r)) r
  have steps := Steps.step (M := DMA.machine (platform p) d) (.revokeAll u r)
    (.step (.flushCaches _) (.single release))
  refine ⟨_, _, _, _, path, halt, result, hardware_steps b steps, ?_, ?_⟩
  · intro pa hp
    simp [hp]
  intro rest v suffix
  have freed := DMA.isolated_step safe release
  obtain ⟨isolated, avoid, same⟩ := isolated_trace freed suffix
  exact ⟨isolated, avoid, fun pa hp =>
    ⟨same pa hp, isolated_marks_trace freed suffix pa hp⟩⟩

theorem narrow {w n m : Nat} {x : BitVec w} (size : m = 2^w) (eq : n = x.toNat) :
    n % m = x.toNat := by rw [size, eq, Nat.mod_eq_of_lt x.isLt]

/-- Resolve the queue and trace before entering the ordinary symbolic
path solver. The fuel applies only to the LLVM continuation. -/
macro "llvm_receive " fuel:term : tactic => `(tactic|
  (refine ⟨_, by rfl, $fuel, ?_⟩
   llvm_ram
   all_goals repeat' first | apply And.intro | rfl | assumption | (symm; assumption) | apply congrArg Scalar.word
   all_goals try simp only [Scalar.freeze, Scalar.concrete, Option.getD_none,
     Rt.bindResult, Rt.set, entryState, Rt.arrive, maskU, Nat.mod_eq_of_lt (BitVec.isLt _)]
   all_goals try solve
     | refine narrow (by rfl) ?_
       try simp only [BitVec.toNat_xor, BitVec.toNat_or, BitVec.toNat_and]
       rfl))

end Klean.Llvm.Symbolic.Receive
