import Solver.Core

namespace Solver.Machine
open Solver.Core

/-- Addresses denote translation granules. The client chooses granularity
and supplies a flattened page table. No identity map on a missed walk. -/
structure CpuVA where
  addr : VirtAddr
  deriving DecidableEq, Repr

abbrev Region := PhysAddr → Bool
abbrev PageTable := CpuVA → Option PhysAddr
abbrev Tlb := CpuVA → Option PhysAddr

namespace MMU

def walk (pt : PageTable) (v : CpuVA) : Option PhysAddr := pt v

/-- A hit can outlive a page-table edit. Only a successful walk fills the cache. -/
def translate (pt : PageTable) (cache : Tlb) (v : CpuVA) : Option PhysAddr × Tlb :=
  match cache v with
  | some pa => (some pa, cache)
  | none =>
    let p := walk pt v
    (p, fun k => if k = v then p else cache k)

/-- Byte-granular specialization for contiguous scalar bus transactions.
Every byte must hit, including after a partial shootdown. Neither address
range may wrap. No page-table consistency is assumed for a cached entry. -/
def hitRange (cache : Tlb) (v : CpuVA) (p : PhysAddr) (width : Nat) : Bool :=
  0 < width && width ≤ 8 && v.addr.toNat + width ≤ 2^64 && p.toNat + width ≤ 2^64 &&
    (List.range width).all fun i =>
      cache ⟨(v.addr.toNat + i).toUInt64⟩ == some (p.toNat + i).toUInt64

theorem hitRange_byte {cache : Tlb} {v : CpuVA} {p : PhysAddr} {w : Nat}
    (hit : hitRange cache v p w = true) (i : Nat) (hi : i < w) :
    cache ⟨(v.addr.toNat + i).toUInt64⟩ = some (p.toNat + i).toUInt64 := by
  simp [hitRange, List.all_eq_true] at hit
  simpa using hit.2 i hi

def invlpg (cache : Tlb) (v : CpuVA) : Tlb :=
  fun k => if k = v then none else cache k

/-- Only CPUs that have acknowledged the invalidation lose their entry. -/
def shootdown (cache : CpuId → Tlb) (ack : CpuId → Bool) (v : CpuVA) : CpuId → Tlb :=
  fun c => if ack c then invlpg (cache c) v else cache c

/-- Acknowledging even one invalidation in a scalar access forces
a miss on that CPU, regardless of the other cached bytes. -/
theorem shootdown_blocks_range (cache : CpuId → Tlb) (ack : CpuId → Bool)
    (v : CpuVA) (p : PhysAddr) (w i : Nat) (hi : i < w) (c : CpuId) (done : ack c = true) :
    hitRange (shootdown cache ack ⟨(v.addr.toNat + i).toUInt64⟩ c) v p w = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have h := hitRange_byte hit i hi
  simp [shootdown, done, invlpg] at h

theorem stale_hit_without_ack (pt : PageTable) (cache : CpuId → Tlb)
    (ack : CpuId → Bool) (c : CpuId) (v : CpuVA) (p : PhysAddr)
    (h : cache c v = some p) (miss : ack c = false) :
    (translate pt (shootdown cache ack v c) v).1 = some p := by
  simp [translate, shootdown, miss, h]

theorem no_stale_translation_after_reclaim (pt : PageTable) (cache : CpuId → Tlb)
    (ack : CpuId → Bool) (v : CpuVA) (unmapped : walk pt v = none)
    (covered : ∀ c, cache c v ≠ none → ack c = true) (c : CpuId) :
    (translate pt (shootdown cache ack v c) v).1 = none := by
  by_cases h : cache c v = none
  · cases ha : ack c <;> simp [translate, shootdown, ha, invlpg, h, unmapped]
  · simp [translate, shootdown, covered c h, invlpg, unmapped]

end MMU
end Solver.Machine
