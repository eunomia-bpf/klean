import Solver.Resource.CounterSchedule

open Solver.Core Solver.Core.ByteEffects Solver.Certificate.CounterSchedule

namespace PeerTests

example : ∃ (p : Platform) (s u : World p), PeerStep 0 (span 0 8) s u ∧ u.memory ≠ s.memory :=
  peer_changes_memory

example {p : Platform} {s h u t : World p} {i : CpuId} {img pc slot c q cfg r key x}
    (receipt : Interleaved img pc slot c q cfg r key)
    (start : cpu s i = x) (loaded : Solver.Machine.Image.Loaded img s.memory)
    (input : domain c q pc slot x = true) (extra : Region) :
    let addr := x.isa.gsBase + slot
    let frame := protectedBytes q (UInt64.ofNat addr.toNat) extra
    ∀ n l k, InterleavedRuns i frame n q.first s h → InterleavedRuns i frame l q.second h u →
      InterleavedRuns i frame k q.last u t →
      count i addr h = count i addr s + 1 ∧ count i addr t = count i addr s ∧
      Separation.Agree frame t.memory s.memory := by
  intro addr frame n l k first second last
  obtain ⟨_, result, agree⟩ := peer_interleaved receipt start loaded input
    (fun _ ha => .inl ha) first second last
  exact ⟨result.concrete.interior.2.2.1, result.concrete.restored, agree⟩

example {p : Platform} (s : World p) (data : Nat → UInt8) :
    PeerStep 0 (span 16 8) s {s with memory := write s.memory 0 16 data} :=
  peer_write (Separation.disjoint_spans (by decide +kernel) (by decide +kernel)) data

example (data : Nat → UInt8) (m : PhysicalMemory) :
    Separation.Agree (span 48 16) (write m 40 8 data) m :=
  Separation.frame_preserve (Separation.disjoint_spans (by decide +kernel) (by decide +kernel))
    (write_visible_frame fun _ h => h)

example (m : PhysicalMemory) (data : Nat → UInt8) :
    write m 80 4 data 84 = m 84 := write_frame (by decide +kernel)

open Solver.CallGraph Solver.CallGraph.Field Solver.CallGraph.Relocation

private def symbol : Symbol := ⟨0, 0, 4096, 8⟩
private def entry : Entry := ⟨3, [], [], 0, 0, 0, symbol, symbol, symbol, symbol, 0, 42⟩
private def family : Installation := ⟨1, "reg", 16, [entry]⟩
private def fid : FieldId := ⟨"Table", 16⟩
private def writer := Runtime.event fid entry
private def table := Runtime.delta fid family [writer]
private def callback : FieldContract fid Nat Unit where
  width := 8
  ready j := j = entry.implementation
  invoke _ j _ _ n writes := n = j ∧ ∀ i, ¬ writes i
  stepBound := 3
  pre _ := True
  post _ _ := True
  footprint _ := False
  balance _ _ := True

deriving instance DecidableEq for Solver.CallGraph.Field.Write

private theorem valid : WorldInv callback table := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro w hw
  have eq : w = writer := List.mem_singleton.mp hw
  subst w
  refine ⟨rfl, rfl, entry.implementation, rfl, rfl, ?_⟩
  rintro _ _ _ _ _ _ _ ⟨rfl, empty⟩
  exact ⟨trivial, by decide +kernel, fun i h => (empty i h).elim, trivial⟩

example {p : Platform} (s : Solver.Certificate.CounterSchedule.World p)
    (data : Nat → UInt8) {d : Field.World Nat} (ext : WorldExtension callback table d) :
    let m := Runtime.install 16 entry s.memory
    WorldInv callback (table.link d) ∧
    Runtime.readSlot family 16 (write m 24 8 data) = some entry.implementation ∧
    Satisfies callback (table.link d) entry.implementation := by
  intro m
  have apart : Separation.Disjoint (span 24 8) (span 16 8) :=
    Separation.disjoint_symm (Separation.disjoint_spans (by decide +kernel) (by decide +kernel))
  have step := peer_write (s := {s with memory := m}) (i := 0) apart data
  exact step.dispatch valid Runtime.read_local (Runtime.read_install (by decide +kernel))
    ⟨writer, .head _, rfl, rfl⟩ ext

example : Runtime.readSlot family 16
    (write (Runtime.install 16 entry (fun _ => 0)) 24 8 (fun _ => 255)) =
    some entry.implementation := by decide +kernel

private def leaf : Klean.Llvm.Fn := ⟨"leaf", [], .void, [⟨"entry", [], .ret none⟩], false⟩

example : Solver.EndToEnd.StepBound.VerifiedReturning leaf [] 1 :=
  Solver.EndToEnd.StepBound.verifiedReturning (by decide +kernel)

example {g img obj linked a fp limit writers}
    (checked : Runtime.Checked fid g img obj linked a fp limit writers) :
    Runtime.Safe fid g img a fp limit writers := checked.safe

#print axioms peer_interleaved
#print axioms peer_changes_memory
#print axioms PeerStep.dispatch
#print axioms Runtime.Checked.publish
#print axioms Runtime.Checked.close
#print axioms valid

end PeerTests
