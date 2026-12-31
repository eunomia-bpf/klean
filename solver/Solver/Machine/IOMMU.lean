import Solver.Core

namespace Solver.Machine
open Solver.Core

structure DeviceVA where
  addr : Iova
  deriving DecidableEq, Repr

structure Mapping where
  pa : PhysAddr
  read : Bool
  write : Bool
  deriving DecidableEq, Repr

/-- Pinned destination survives domain detach, table edits and invalidation. -/
structure Transfer where
  dev : DeviceId
  id : Nat
  va : DeviceVA
  pa : PhysAddr
  /-- None requests a read. Transactions are one byte each. -/
  payload : Option UInt8
  deriving DecidableEq, Repr

structure IommuState where
  domains : DeviceId → Option Nat
  translations : Nat → DeviceVA → Option Mapping
  iotlb : DeviceId → DeviceVA → Option Mapping
  outstanding : List Transfer

namespace IommuState

def lookup (s : IommuState) (d : DeviceId) (v : DeviceVA) : Option Mapping :=
  s.iotlb d v <|> (s.domains d).bind (fun n => s.translations n v)

def invalidate (s : IommuState) (d : DeviceId) (v : Option DeviceVA) : IommuState :=
  { s with iotlb := fun k a =>
      if k = d ∧ (v = none ∨ v = some a) then none else s.iotlb k a }

/-- Unmapping has no implicit cache or transaction effects. -/
def unmap (s : IommuState) (domain : Nat) (v : DeviceVA) : IommuState :=
  { s with translations := fun n a =>
      if n = domain ∧ a = v then none else s.translations n a }

def submit (s : IommuState) (d : DeviceId) (id : Nat) (v : DeviceVA)
    (payload : Option UInt8) : Option (Transfer × IommuState) := do
  let m ← s.lookup d v
  guard (if payload.isSome then m.write else m.read)
  guard (!s.outstanding.any (fun t => t.dev == d && t.id == id))
  let t := { dev := d, id, va := v, pa := m.pa, payload : Transfer }
  return (t, { s with
    outstanding := t :: s.outstanding
    iotlb := fun k a => if k = d ∧ a = v then some m else s.iotlb k a })

/-- The pinned physical byte and the newly cached translation both come
from the same lookup, which can itself have used a stale IOTLB entry. -/
theorem submit_spec {s next : IommuState} {d : DeviceId} {id : Nat}
    {v : DeviceVA} {data : Option UInt8} {tx : Transfer}
    (h : s.submit d id v data = some (tx, next)) :
    ∃ m, s.lookup d v = some m ∧ tx.pa = m.pa ∧
      next.outstanding = tx :: s.outstanding ∧ next.translations = s.translations ∧
      next.iotlb = fun k a => if k = d ∧ a = v then some m else s.iotlb k a := by
  cases hm : s.lookup d v with
  | none => simp [submit, hm] at h
  | some m =>
    simp only [submit, hm, Option.bind_eq_bind, Option.bind_some, guard, failure] at h
    repeat' first | simp at h | split at h
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m, rfl, rfl, rfl, rfl, rfl⟩

theorem unmap_preserves_hit (s : IommuState) (n : Nat) (d : DeviceId)
    (v : DeviceVA) (m : Mapping) (hit : s.iotlb d v = some m) :
    (s.unmap n v).lookup d v = some m := by
  simp [lookup, unmap, hit]

theorem invalidate_preserves_dma (s : IommuState) (d : DeviceId) (v : Option DeviceVA) :
    (s.invalidate d v).outstanding = s.outstanding := rfl

end IommuState
end Solver.Machine
