import Solver.Certificate.LinkedArrayReloc

/-! Dispatch and import reads at intermediate ELF64 installation boundaries. -/
namespace Solver.Certificate.LinkedArray
open Solver.Binary Solver.Binary.Artifact Solver.Binary.Import Solver.Machine.Image
open Solver.EndToEnd Solver.EndToEnd.LinkedBlock X86

/-- The pending slots still contain their original eight bytes. -/
def Pending (done todo : List Row) : Prop :=
  ∀ (m : Mem) (bias : Val) (r : Row), r ∈ todo →
    (install m bias done).readSize .q (BitVec.ofNat 64 r.site) =
      m.readSize .q (BitVec.ofNat 64 r.site)

private theorem pending {done todo : List Row}
    (apart : ∀ s ∈ done, ∀ r ∈ todo,
      Save.Separate (BitVec.ofNat 64 s.site) (BitVec.ofNat 64 r.site)) :
    Pending done todo := by
  intro m bias r hr
  induction done generalizing m with
  | nil => rfl
  | cons s ss ih =>
    change (install (m.writeSize .q (BitVec.ofNat 64 s.site)
      (bias + BitVec.ofNat 64 s.pc)) bias ss).readSize .q _ = _
    refine (ih (fun x hx => apart x (.tail _ hx)) _).trans ?_
    have sep := apart s (.head _) r hr
    have word := Save.preserved m (BitVec.ofNat 64 r.site) (BitVec.ofNat 64 s.site) 0#64
      (bias + BitVec.ofNat 64 s.pc) (by rw [BitVec.add_zero]; exact sep.symm)
    rw [BitVec.add_zero] at word
    exact word

variable {client provider : File} {c p : Image} {bias : Nat}
  {text : Mapping} {array : Symbol} {targets : List Symbol} {rows : List Row}

theorem PreservedCode.restrict (stable : PreservedCode client provider c text array targets rows)
    {done : List Row} (sub : done ⊆ rows) (imports : Imports client provider done) :
    PreservedCode client provider c text array targets done := by
  have sites : done.map Row.site ⊆ rows.map Row.site := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map_of_mem (sub hr)
  obtain ⟨⟨initial, _, load⟩, valid, mem, code⟩ := stable
  exact ⟨⟨initial, imports, fun m hm ws hw => load m hm ws (fun w h => sites (hw w h))⟩,
    valid, mem, fun m hm ws hw => code m hm ws (fun w h => sites (hw w h))⟩

theorem Fetched.subset (bindings : Fetched client provider c p bias rows)
    {done : List Row} (sub : done ⊆ rows) : Imports client provider done := by
  induction done with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨_, proof⟩ := bindings.witness r (sub (.head _))
    exact .cons proof (ih (fun _ h => sub (.tail _ h)))

/-- At every cut of every installation order, dispatch and the completed
imports share a store. Unwritten slots retain the words present before
installation, with no assumption about their initial contents. -/
def PartialFetch (client provider : File) (c p : Image) (bias : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol) (rows : List Row) : Prop :=
  ∀ done todo, rows.Perm (done ++ todo) →
    JointFetch client provider c p bias text array targets done ∧ Pending done todo

theorem partialFetch (joint : JointFetch client provider c p bias text array targets rows)
    (ok : checkSlots rows = true) :
    PartialFetch client provider c p bias text array targets rows := by
  intro done todo perm
  have sub : done ⊆ rows := fun _ h => perm.mem_iff.mpr (List.mem_append_left _ h)
  have receipts := joint.imports.subset sub
  simp only [checkSlots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have pair := (perm.map (fun r => BitVec.ofNat 64 r.site)).pairwise ok.2 (fun h => h.symm)
  rw [List.map_append, List.pairwise_append] at pair
  have checked : checkSlots done = true := by
    simp only [checkSlots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun r hr => ok.1 r (sub hr), pair.1⟩
  exact ⟨jointFetch (fetched joint.imports.consumer joint.imports.library joint.imports.layout
    (installed receipts checked)) (joint.clientCode.restrict sub receipts),
    pending (fun _ hs _ hr => pair.2.2 _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem hr))⟩


/-- The certificate still lists each slot once. Only the write schedule
may repeat a row, with the same provider and bias throughout. -/
structure RetryFetch (client provider : File) (c p : Image) (bias : Nat)
    (text : Mapping) (array : Symbol) (targets : List Symbol)
    (done todo schedule : List Row) : Prop where
  reads : ∀ (m : Mem) (base q : Val),
    (install m base schedule).read q = (install m base done).read q
  fetch : JointFetch client provider c p bias text array targets schedule
  pending : Pending schedule todo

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
