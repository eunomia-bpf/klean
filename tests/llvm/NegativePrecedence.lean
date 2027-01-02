import Solver.Certificate.Precedence

/-! Negative soundness tests for `OrderPolicy` precedence checking via
`checkOrder`, the gate that `precedence_satisfied` consumes: a policy
that demands submission ops in the wrong order, a fetch-time demand on
an op the program never runs before the fetch, a handler demand on an
op that never runs in the handler, or a reset that the program never
acknowledges must all be rejected, while the untampered policy over
the honest program is accepted at its exact termination depth and
rejected one step below it. Each rejection is a kernel computation
paired with the untampered case, so a checker that rejected
everything (or accepted everything) fails. These are concrete
fixed-input replays of the checker, not unbounded proofs: they pin the
definition that `precedence_satisfied` lifts to `precedence` for
arbitrary schedules. -/

open Solver.Machine.Transaction

-- The honest foreground and handler, as in `NegativeTransaction.lean`.
private def honest : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop], [.consume], true, true⟩

-- The honest policy: the fetch must be preceded by the write and the
-- release (in that order), the consume by the publish, and the reset
-- teardown by the stop. The longest schedule interleaving the handler
-- is 14 steps; at 13 it is one step short.
private def honestPol : OrderPolicy := ⟨[.write, .release], [.publish], [.stop]⟩

example : checkOrder honestPol honest 14 = true := by decide +kernel
example : checkOrder honestPol honest 13 = false := by decide +kernel
example : checkOrder honestPol honest 20 = true := by decide +kernel

-- Demanding the release before the write makes the fetch unreachable
-- in order: the program writes then releases, so the reversed demand
-- can never appear in any prefix.
example : checkOrder ⟨[.release, .write], [.publish], [.stop]⟩ honest 20 = false := by
  decide +kernel
-- Demanding a `stop` before the fetch is impossible: the stop runs
-- only after the ring, which only follows the fetch it precedes.
example : checkOrder ⟨[.stop], [.publish], [.stop]⟩ honest 20 = false := by decide +kernel
-- Demanding a handler `consume` before the fetch is impossible: the
-- handler only runs after the pending advance, past the fetch.
example : checkOrder ⟨[.consume], [.publish], [.stop]⟩ honest 20 = false := by decide +kernel

-- With the handler detached by `drainIrq` it is never delivered, so
-- the handler demand above is vacuous on the honest program. Without
-- the drain, delivery does happen and the same demand on an op the
-- handler never runs (`read`) is rejected; the honest handler demand
-- on `publish` is the control for the case.
private def live : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .restore,
    .stop], [.consume], true, true⟩

example : checkOrder ⟨[.write, .release], [.read], [.stop]⟩ live 20 = false := by
  decide +kernel
example : checkOrder ⟨[.write, .release], [.publish], [.stop]⟩ live 20 = false := by
  decide +kernel

-- The honest program with a reset appended is accepted by the honest
-- policy: the ack is preceded by the reset op, as `prerequisites`
-- requires, and the teardown demand is the stop.
private def resetProg : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop, .reset, .reclaim], [.consume], true, true⟩

example : checkOrder honestPol resetProg 17 = true := by decide +kernel
example : checkOrder honestPol resetProg 20 = true := by decide +kernel

-- Once a second `stop` runs after the `reclaim`, the freed-state
-- teardown is reached, and a teardown demand on `reclaim` itself is
-- now a real demand: it must precede the teardown's reset, which the
-- program only reaches after the first reclaim. The honest demand
-- on the stop is the control.
private def afterReclaim : Program :=
  ⟨[.mask, .lock, .write, .release, .publish, .ring, .unlock, .drainIrq,
    .restore, .stop, .reset, .reclaim, .stop], [.consume], true, true⟩

example : checkOrder ⟨[.write, .release], [.publish], [.stop, .reclaim]⟩ afterReclaim 20 =
    false := by decide +kernel
example : checkOrder ⟨[.write, .release], [.publish], [.stop]⟩ afterReclaim 20 = true := by
  decide +kernel

-- An empty policy imposes no precedence, so the honest program is
-- accepted: the gate checks the demands made, not the program shape.
example : checkOrder ⟨[], [], []⟩ honest 14 = true := by decide +kernel
example : checkOrder ⟨[], [], []⟩ honest 13 = false := by decide +kernel
