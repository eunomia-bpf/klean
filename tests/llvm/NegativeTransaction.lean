import Solver.Certificate.Transaction

/-! Negative soundness tests for the single-transaction replay checker
(`Solver.Machine.Transaction.check`), which the other negative suites do
not pin: the checker's soundness is consumed by proofs that assume a
`check p n = true` hypothesis, but no suite asserted that a tampered
program is *rejected*. A handler delivered while the foreground still
holds its `unlock` step, a write outside the lock, a publication
before the release ordering, a doorbell before publication, or a
reset that does not drain rights must make `check` return `false`
even at ample depth, while the untampered program is accepted at its
exact termination depth. Each rejection is a kernel computation paired
with the honest program, so a checker that rejected everything would
fail the suite, and a checker that accepted everything would fail the
rejections. The depth pins also matter: `replay` returns `false` at
depth `0`, so the honest acceptances below are exact termination
bounds, not merely "some depth works". -/

open Solver.Machine.Transaction

-- The honest foreground: mask interrupts, take the lock, write, order
-- the write with a release, publish, ring the doorbell, then unlock,
-- detach the handler with `drainIrq`, restore the mask, and stop. The
-- handler consumes while masked and locked. Every interleaving
-- terminates safely within 14 steps; at 13 the longest interleaving
-- is one step short.
private def honest : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop], [.consume], true, true⟩

example : check honest 14 = true := by decide +kernel
example : check honest 13 = false := by decide +kernel

-- Dropping `drainIrq` lets the device deliver the handler after the
-- mask is restored but before the foreground's `unlock` has run, and
-- `consume` faults unlocked. Dropping the `lock` faults the same way
-- on every delivery, and writing before the acquisition faults on
-- the write itself.
private def noDrain : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .restore,
    .stop], [.consume], true, true⟩

example : check noDrain 20 = false := by decide +kernel

private def noLock : Program :=
  ⟨[.mask, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop], [.consume], true, true⟩

example : check noLock 20 = false := by decide +kernel

private def writeUnlocked : Program :=
  ⟨[.mask, .write, .lock, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop], [.consume], true, true⟩

example : check writeUnlocked 20 = false := by decide +kernel

-- Publication requires a release-ordered write: with
-- `releaseOrders` off the release does not make the write visible,
-- so `publish` faults on `!visible`.
private def unreleased : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop], [.consume], false, true⟩

example : check unreleased 20 = false := by decide +kernel

-- Ringing before publishing faults on `!published`: the doorbell
-- must follow the publication it announces. Publishing before the
-- write faults on `!visible`, and writing after the ring strands the
-- doorbell on a stale write.
private def ringEarly : Program :=
  ⟨[.mask, .lock, .write, .release, .ring, .publish, .unlock, .drainIrq,
    .restore, .stop], [.consume], true, true⟩

example : check ringEarly 20 = false := by decide +kernel

private def publishEarly : Program :=
  ⟨[.mask, .lock, .publish, .write, .release, .ring, .unlock, .drainIrq,
    .restore, .stop], [.consume], true, true⟩

example : check publishEarly 20 = false := by decide +kernel

private def writeLate : Program :=
  ⟨[.mask, .lock, .release, .publish, .ring, .write, .unlock, .drainIrq,
    .restore, .stop], [.consume], true, true⟩

example : check writeLate 20 = false := by decide +kernel

-- A lock taken while unmasked faults: the mask must precede the
-- acquisition.
private def lockUnmasked : Program :=
  ⟨[.lock, .mask, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop], [.consume], true, true⟩

example : check lockUnmasked 20 = false := by decide +kernel

-- An empty handler is the control for the handler tampering: the
-- same foreground without any handler op is accepted at depth 14,
-- the same exact bound as the honest program.
private def noHandler : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop], [], true, true⟩

example : check noHandler 14 = true := by decide +kernel
example : check noHandler 13 = false := by decide +kernel

-- A reset that does not drain rights leaves the device able to fault
-- on the freed allocation: resetting after the ring, then reclaiming
-- while rights still hold, lets the outstanding bus advance fault on
-- `freed`. The honest drain clears rights and idles the bus, so the
-- same sequence is accepted at its exact depth of 17.
private def resetNoDrain : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop, .reset, .reclaim], [.consume], true, false⟩

private def resetDrains : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop, .reset, .reclaim], [.consume], true, true⟩

example : check resetNoDrain 20 = false := by decide +kernel
example : check resetDrains 17 = true := by decide +kernel
example : check resetDrains 16 = false := by decide +kernel

-- Reclaiming without a preceding reset is rejected the other way:
-- `reclaim` frees the allocation while the bus may still be
-- outstanding, and `cpuSafe` faults on the freed state until the
-- foreground drains, so the sequence must end after a draining
-- reset. Dropping the reset from the draining program rejects it.
private def reclaimNoReset : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop, .reclaim], [.consume], true, true⟩

example : check reclaimNoReset 20 = false := by decide +kernel
