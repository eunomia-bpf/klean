import Solver.Certificate.LinkedArrayDecode
import Solver.Certificate.LinkedArrayPartial

/-! Repeated writes during a partially completed ELF64 import batch. -/
namespace Solver.Certificate.LinkedArray
open Solver.Binary.Artifact Solver.Binary.Import Solver.Machine.Image X86

variable {client provider : File} {c p : Image} {bias : Nat}
  {text : Mapping} {array : Symbol} {targets : List Symbol} {rows : List Row}

/-- The certificate still lists each slot once. Only the write schedule
may repeat a row, with the same provider and bias throughout. -/
structure RetryFetch (client provider : File) (c p : Image) (bias : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol)
    (done todo schedule : List Row) : Prop where
  reads : ∀ (m : Mem) (base q : Val),
    (install m base schedule).read q = (install m base done).read q
  fetch : JointFetch client provider c p bias text array targets schedule
  pending : Pending schedule todo

/-- A repeated schedule decodes exactly as the completed batch: the dispatch
and import fetches used by `jointDecode` are byte reads, and `coveringReads`
identifies the schedule memory with the completed one at every byte. -/
structure RetryDecode (client provider : File) (c p : Image) (bias : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol)
    (done todo schedule : List Row) : Prop where
  decode : JointDecode client provider c p bias text array targets schedule
  fetch : JointFetch client provider c p bias text array targets schedule
  pending : Pending schedule todo

theorem retryDecode (stages : PartialFetch client provider c p bias text array targets rows)
    {done todo schedule : List Row} (cut : rows.Perm (done ++ todo))
    (cover : Covers schedule done) :
    RetryDecode client provider c p bias text array targets done todo schedule := by
  obtain ⟨joint, pending⟩ := stages done todo cut
  have slots := joint.imports.slots.2
  have reads := fun {xs} (h : Covers xs done) (m : Mem) (base : Val) =>
    coveringReads h m base (fun r hr => (slots m base done (.refl _) r hr).2)
  have receipts := joint.imports.subset cover.1
  have fetch' : JointFetch client provider c p bias text array targets schedule := by
    refine jointFetch (fetched joint.imports.consumer joint.imports.library joint.imports.layout
      ⟨receipts, ?_⟩) (joint.clientCode.restrict cover.1 receipts)
    intro m base order perm r hr
    have reordered : Covers order done :=
      ⟨fun _ h => cover.1 (perm.mem_iff.mpr h), fun _ h => perm.mem_iff.mp (cover.2 h)⟩
    obtain ⟨bound, word⟩ := slots m base done (.refl _) r (cover.1 hr)
    refine ⟨bound, Eq.trans ?_ word⟩
    exact Mem.readN_congr _ _ _ _ fun _ _ => reads reordered m base _
  refine ⟨jointDecode fetch', fetch', ?_⟩
  intro m base r hr
  refine Eq.trans ?_ (pending m base r hr)
  exact Mem.readN_congr _ _ _ _ fun _ _ => reads cover m base _

/-- Apply the partial installation certificate to any interleaving of the
completed writes and their retries. The rest of the batch stays pending. -/
theorem retryFetch (stages : PartialFetch client provider c p bias text array targets rows)
    {done todo schedule : List Row} (cut : rows.Perm (done ++ todo))
    (cover : Covers schedule done) :
    RetryFetch client provider c p bias text array targets done todo schedule := by
  obtain ⟨joint, pending⟩ := stages done todo cut
  have slots := joint.imports.slots.2
  have reads := fun {xs} (h : Covers xs done) (m : Mem) (base : Val) =>
    coveringReads h m base (fun r hr => (slots m base done (.refl _) r hr).2)
  have receipts := joint.imports.subset cover.1
  refine ⟨reads cover, ?_, ?_⟩
  · refine jointFetch (fetched joint.imports.consumer joint.imports.library joint.imports.layout
      ⟨receipts, ?_⟩) (joint.clientCode.restrict cover.1 receipts)
    intro m base order perm r hr
    have reordered : Covers order done :=
      ⟨fun _ h => cover.1 (perm.mem_iff.mpr h), fun _ h => perm.mem_iff.mp (cover.2 h)⟩
    obtain ⟨bound, word⟩ := slots m base done (.refl _) r (cover.1 hr)
    refine ⟨bound, Eq.trans ?_ word⟩
    exact Mem.readN_congr _ _ _ _ fun _ _ => reads reordered m base _
  · intro m base r hr
    refine Eq.trans ?_ (pending m base r hr)
    exact Mem.readN_congr _ _ _ _ fun _ _ => reads cover m base _

end Solver.Certificate.LinkedArray
