import Solver.Machine.Bus

/-! Bus readback queue discipline for an arbitrary `DeviceSpec`. A sampled
read, deterministic or not, requires an empty input queue and leaves it
empty; a pending posted write therefore blocks every read. -/
namespace Tests.BusReadQueue
open Solver.Machine Solver.Machine.Bus Solver.Core

private def tx : Register where
  space := .pio
  address := 0
  width := 1
  reset := 0
  r2c := false
  w1c := false
  posted := true
  nondeterministic := false

private def status : Register where
  space := .pio
  address := 5
  width := 1
  reset := 0
  r2c := false
  w1c := false
  posted := false
  nondeterministic := true

/-- One posted transmit byte and one nondeterministic status byte. -/
private def cfg : DeviceConfig where
  name := "queue-regression"
  registers := [tx, status]
  dmaFirst := 0
  dmaLast := 0
  dmaRead := false
  dmaWrite := false
  vector := 0
  completionBeforeIrq := true
  resettable := false
  cancellable := true

private def writeBuf : Access := ⟨.pio, 0, 1, 7, true⟩
private def readStatus : Access := ⟨.pio, 5, 1, 3, false⟩

private theorem tx_found : cfg.spec.addressMap.find? (fun r =>
    r.address == writeBuf.addr && r.space == writeBuf.space &&
      r.width == writeBuf.width) = some tx := by
  simp [cfg, DeviceConfig.spec, tx, status, writeBuf]
  decide

private theorem status_found : cfg.spec.addressMap.find? (fun r =>
    r.address == readStatus.addr && r.space == readStatus.space &&
      r.width == readStatus.width) = some status := by
  simp [cfg, DeviceConfig.spec, tx, status, readStatus]
  decide

private theorem write_fits : tx.fits writeBuf.value = true := by
  simp [tx, Register.fits, writeBuf]

private theorem read_fits : status.fits readStatus.value = true := by
  simp [status, Register.fits, readStatus]

/-- A posted write is accepted and buffered; the bank keeps the old value. -/
theorem posted_pending :
    issue cfg.spec cfg.initial [] writeBuf = some (cfg.initial, [(tx, 7)]) :=
  posted_invisible cfg.spec cfg.initial [] writeBuf tx tx_found write_fits rfl rfl

/-- The pending posted write keeps the sampled read off the bus, even
though the status register is nondeterministic. -/
theorem busy_status_read :
    issue cfg.spec cfg.initial [(tx, 7)] readStatus = none :=
  pending_read_fails cfg.spec cfg.initial (tx, 7) [] readStatus rfl

/-- Once the queue is empty the same sampled read succeeds and returns
an empty queue with the sampled value unconstrained. -/
theorem drained_status_read :
    issue cfg.spec cfg.initial [] readStatus =
      some (cfg.initial, []) :=
  (read_iff_nondeterministic cfg cfg.initial cfg.initial [] [] status
    readStatus.value status_found rfl).mpr
      ⟨rfl, read_fits, by simp [status], rfl⟩

/-- The queue discipline does not depend on the register table: every
pending entry blocks every read of an arbitrary specification. -/
theorem any_pending_blocks (d : DeviceSpec) (s : d.State)
    (w : Register × UInt64) (rest : Queue) (a : Access)
    (hread : a.write = false) : issue d s (w :: rest) a = none :=
  pending_read_fails d s w rest a hread

/-- And every successful read starts and ends with an empty queue. -/
theorem success_empty (d : DeviceSpec) (s : d.State) (q : Queue)
    (a : Access) (t : d.State) (q' : Queue) (hread : a.write = false)
    (h : issue d s q a = some (t, q')) : q = [] ∧ q' = [] :=
  read_queue d s q a t q' hread h

private def bar : Register where
  space := .mmio
  address := 4096
  width := 4
  reset := 0
  r2c := true
  w1c := false
  posted := false
  nondeterministic := true

private def read : Access := ⟨.mmio, 4096, 4, 9, false⟩

/-- A bare specification that accepts a read with an empty queue and any
sample (a nondeterministic status word), and clears on read. -/
private def bare : DeviceSpec where
  name := "bare-queue"
  State := Unit
  init := ()
  addressMap := [bar]
  read := fun s _ _ => some s
  write := fun s _ _ => s
  transition := fun _ _ _ => True
  dmaAllowed := fun _ _ _ => false
  invariant := fun _ => True

/-- The same bare specification reads successfully from an empty queue. -/
theorem bare_empty_read : issue bare () [] read = some ((), []) := by
  have hfind : bare.addressMap.find? (fun r =>
      r.address == read.addr && r.space == read.space &&
        r.width == read.width) = some bar := by
    simp [bare, bar, read]
    decide
  have hfits : bar.fits read.value = true := by
    simp [bar, Register.fits, read]
  unfold issue
  rw [hfind]
  simp only [Option.bind_eq_bind, Option.bind_some, guard, failure]
  rw [hfits]
  simp only [show read.write = false from rfl, Bool.false_and,
    Bool.false_eq_true, ite_false]
  simp [bare, read]

/-- With one arbitrary pending entry the same read fails, so the exclusion
comes from the queue alone. -/
theorem pending_bare :
    issue bare () [(bar, 1)] read = none :=
  pending_read_fails bare () (bar, 1) [] read rfl

end Tests.BusReadQueue
