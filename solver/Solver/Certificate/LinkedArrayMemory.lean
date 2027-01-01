import Solver.Certificate.LinkedArrayReloc

/-! Memory preserved by import writes in a checked two-file placement. -/
namespace Solver.Certificate.LinkedArray
open Solver.Binary Solver.Binary.Import Solver.Binary.Artifact Solver.Machine.Image
open Solver.EndToEnd Solver.EndToEnd.LinkedBlock X86

/-- A byte outside all eight-byte import slots of the client. -/
def OutsideSlots (rows : List Row) (a : Nat) : Prop :=
  ∀ r ∈ rows, a < r.site ∨ r.site + 8 ≤ a

/-- The three regions of a checked placement after any sequence of writes
to the listed import slots. Segment bytes include the zero-filled tail. -/
structure MemoryPreserved (c p : Image) (bias : Nat) (rows : List Row)
    (prior m : Mem) : Prop where
  client : ∀ g ∈ c.segments, ∀ a, g.covers a = true → OutsideSlots rows a →
    mirror m (UInt64.ofNat a) = g.byte a
  provider : ∀ g ∈ p.segments, ∀ a, g.covers a = true →
    mirror m (UInt64.ofNat (a + bias)) = g.byte a
  outside : ∀ a : UInt64, Solver.Machine.Image.find (joined c p bias) a.toNat = none →
    mirror m a = mirror prior a

/-- The checked slot extents lie inside client segments. Neither the values
written nor the order, multiplicity or completeness of the writes matters. -/
theorem memoryPreserved {client provider : File} {c p : Image} {bias : Nat} {rows : List Row}
    (cert : Fetched client provider c p bias rows)
    (prior : Mem) (writes : List (Nat × Val))
    (sites : ∀ w ∈ writes, w.1 ∈ rows.map Row.site) :
    MemoryPreserved c p bias rows prior
      (relocate (LinkedPointer.store (joined c p bias) prior) writes) := by
  let m := LinkedPointer.store (joined c p bias) prior
  have loaded := LinkedPointer.store_loaded cert.layout prior
  obtain ⟨bounds, sep⟩ := Bool.and_eq_true_iff.mp cert.layout
  have limit (g : Segment) (hg : g ∈ (joined c p bias).segments) : g.base + g.size ≤ 2^64 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds g hg)).2
  have slot (r : Row) (hr : r ∈ rows) :
      ∃ g ∈ c.segments, g.base ≤ r.site ∧ r.site + 8 ≤ g.base + g.size := by
    obtain ⟨_, receipt⟩ := cert.witness r hr
    obtain ⟨img, parsed, g, mem, _, lo, hi⟩ := receipt.2.1
    have : img = c := Option.some.inj (parsed.symm.trans cert.consumer)
    subst img
    exact ⟨g, mem, lo, hi⟩
  have frame (a : UInt64) (away : OutsideSlots rows a.toNat) :
      mirror (relocate m writes) a = mirror m a := by
    apply relocate_byte
    intro w hw
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp (sites w hw)
    obtain ⟨g, mem, _, hi⟩ := slot r hr
    rw [← eq]
    exact ⟨Nat.le_trans hi (limit g (List.mem_append_left _ mem)), away r hr⟩
  have covered (g : Segment) (hg : g ∈ (joined c p bias).segments) (a : Nat)
      (cov : g.covers a = true) (away : OutsideSlots rows a) :
      mirror (relocate m writes) (UInt64.ofNat a) = g.byte a := by
    have hi := limit g hg
    have lt := of_decide_eq_true (Bool.and_eq_true_iff.mp cov).2
    refine (frame _ ?_).trans (loaded g hg a cov)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show a < 2^64 by omega)]
  constructor
  · exact fun g hg => covered g (List.mem_append_left _ hg)
  · intro g hg a cov
    let shifted := { g with base := g.base + bias }
    have mem : shifted ∈ p.segments.map (fun s => { s with base := s.base + bias }) :=
      List.mem_map_of_mem hg
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at cov
    have hit : shifted.covers (a + bias) = true := by
      simp only [Segment.covers, shifted, Bool.and_eq_true, decide_eq_true_eq]
      omega
    refine (covered shifted (List.mem_append_right _ mem) _ hit ?_).trans ?_
    · intro r hr
      obtain ⟨s, hs, lo, hi⟩ := slot r hr
      have d := segments_apart sep hs mem
      simp only [disjoint, shifted, Bool.or_eq_true, decide_eq_true_eq] at d
      omega
    · simp only [Segment.byte, shifted, show a + bias - (g.base + bias) = a - g.base by omega]
  · intro a hole
    refine (frame a ?_).trans (LinkedPointer.store_outside prior a hole)
    intro r hr
    obtain ⟨g, hg, lo, hi⟩ := slot r hr
    have miss := List.find?_eq_none.mp hole g (List.mem_append_left _ hg)
    simp only [Segment.covers, Bool.and_eq_true, decide_eq_true_eq] at miss
    omega

end Solver.Certificate.LinkedArray
