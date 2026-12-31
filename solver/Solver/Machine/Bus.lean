import Solver.Machine.Device

namespace Solver.Machine.Bus
open Solver.Core

structure Access where
  space : Space
  addr : UInt64
  width : Nat
  value : UInt64
  write : Bool

def Access.event (a : Access) (cpu : CpuId) (dev : DeviceId) : Event :=
  match a.space, a.write with
  | .pio, false => .portIn cpu a.addr.toUInt16 a.width a.value
  | .pio, true => .portOut cpu a.addr.toUInt16 a.width a.value
  | .mmio, false => .mmioRead cpu dev a.addr a.width a.value
  | .mmio, true => .mmioWrite cpu dev a.addr a.width a.value

abbrev Queue := List (Register × UInt64)

/-- Reads are readbacks. They wait for posted writes to the device to drain.
The supplied read sample is validated by the specification. -/
def issue (d : DeviceSpec) (s : d.State) (q : Queue) (a : Access) :
    Option (d.State × Queue) := do
  let r ← d.addressMap.find? fun r =>
    r.address == a.addr && r.space == a.space && r.width == a.width
  guard (r.fits a.value)
  if a.write && r.posted then return (s, q ++ [(r, a.value)])
  guard q.isEmpty
  if a.write then return (d.write s r a.value, [])
  return (← d.read s r a.value, [])

/-- Completion of the oldest posted write is an independent bus step. -/
def flush (d : DeviceSpec) (s : d.State) : Queue → Option (d.State × Queue)
  | [] => none
  | (r, v) :: rest => some (d.write s r v, rest)

theorem posted_invisible (d : DeviceSpec) (s : d.State) (q : Queue) (a : Access)
    (r : Register) (h : d.addressMap.find? (fun x =>
      x.address == a.addr && x.space == a.space && x.width == a.width) = some r)
    (fit : r.fits a.value = true) (w : a.write = true) (p : r.posted = true) :
    issue d s q a = some (s, q ++ [(r, a.value)]) := by
  simp [issue, h, fit, w, p, guard]

end Solver.Machine.Bus
