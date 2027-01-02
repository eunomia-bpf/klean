import Solver.Certificate.Transaction

/-! Negative soundness tests for the single-transaction checker
(`Solver.Machine.Transaction.check` / `possible`), which no other
suite pins: dropping a mask, a lock, a release, or a drain, or
flipping `releaseOrders` / `resetDrains`, must reject the program
even though the foreground op sequence looks unchanged. Each
rejection is paired with the untampered program at the same fuel,
and `possible` pins the concrete fault witnesses the checker
rejects on. Fuel counts steps, so the honest program needs one
more tick than its op count and a one-tick-short fuel rejects. -/

open Solver.Machine.Transaction

private def P (ops : List Op) (ro rd : Bool) : Program := ⟨ops, [], ro, rd⟩

-- The untampered transaction: mask, lock, write, release, publish,
-- ring, stop, unlock, restore, drain, reset, reclaim. A lock taken
-- while unmasked faults immediately.
example : check (P [.mask, .lock, .write, .release, .publish, .ring, .stop,
  .unlock, .restore, .drainIrq, .reset, .reclaim] true true) 20 = true := by decide
example : check (P [.lock, .unlock] true true) 4 = false := by decide
example : check (P [.mask, .lock, .unlock] true true) 4 = true := by decide

-- Dropping the release makes `publish` fault (nothing is visible),
-- and claiming `releaseOrders = false` makes the release itself a
-- no-op so the same program faults downstream.
example : check (P [.mask, .lock, .write, .publish, .ring] true true) 8 = false := by decide
example : check (P [.mask, .lock, .write, .release, .publish, .ring] false true) 10 = false :=
  by decide
example : check (P [.mask, .lock, .write, .release, .publish, .ring] true true) 10 = true :=
  by decide

-- Reclaiming without draining the interrupt, or claiming
-- `resetDrains = false`, leaves the device holding rights and the
-- reclaim faults; both tampers reject at the honest fuel.
example : check (P [.mask, .lock, .write, .release, .publish, .ring, .stop,
  .unlock, .restore, .reset, .reclaim] true true) 20 = false := by decide
example : check (P [.mask, .lock, .write, .release, .publish, .ring, .stop,
  .unlock, .restore, .drainIrq, .reset, .reclaim] true false) 20 = false := by decide
example : check (P [.mask, .lock, .write, .release, .publish, .ring, .stop,
  .unlock, .restore, .drainIrq, .reset, .reclaim] true true) 18 = true := by decide
-- One tick below the exact fuel rejects: the last step is not
-- replayed, so exhaustion fails even though every prefix is safe.
example : check (P [.mask, .lock, .write, .release, .publish, .ring, .stop,
  .unlock, .restore, .drainIrq, .reset, .reclaim] true true) 10 = false := by decide

-- `possible` witnesses: an unmasked lock faults within two steps
-- while a masked lock never does, and visibility needs the release
-- on a released-ordered program.
example : possible (P [.lock] true true) (fun s => s.cpuFault) 2
    (initial (P [.lock] true true)) = true := by decide
example : possible (P [.mask, .lock] true true) (fun s => s.cpuFault) 3
    (initial (P [.mask, .lock] true true)) = false := by decide
example : possible (P [.mask, .lock, .write, .release, .publish] true true)
    (fun s => s.visible) 6
    (initial (P [.mask, .lock, .write, .release, .publish] true true)) = true := by decide
example : possible (P [.mask, .lock, .write, .publish] true true)
    (fun s => s.visible) 5
    (initial (P [.mask, .lock, .write, .publish] true true)) = false := by decide
example : possible (P [.mask, .lock] true true) (fun s => s.locks = 1) 3
    (initial (P [.mask, .lock] true true)) = true := by decide
example : possible (P [.mask, .lock] true true) (fun s => s.locks = 2) 3
    (initial (P [.mask, .lock] true true)) = false := by decide
