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

def invlpg (cache : Tlb) (v : CpuVA) : Tlb :=
  fun k => if k = v then none else cache k

/-- Only CPUs that have acknowledged the invalidation lose their entry. -/
def shootdown (cache : CpuId → Tlb) (ack : CpuId → Bool) (v : CpuVA) : CpuId → Tlb :=
  fun c => if ack c then invlpg (cache c) v else cache c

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
