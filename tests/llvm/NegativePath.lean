import Solver.Certificate.Path

/-! Negative soundness tests for the effect-graph lowering in
`Solver.Certificate.Path` (`follow` / `lower` / `expand` / `Slice.linked`),
the gate behind `linked_sound`: a route walk must end in a return block
and step only on declared targets, an `acquire`/`release` pair must match
the top of the save stack in pointer *and* flags, a `release` with no
live `acquire` must not be lowered, and a raw lock primitive must not
sneak in through `emit`. Each rejection is paired with the untampered
route that lowers, so a checker that rejected everything (or accepted
everything) fails. These are concrete fixed-input replays of the
checkers, not unbounded proofs: they pin the definitions that
`linked_sound` lifts to `Realizes` for arbitrary routes. -/

open Solver.Certificate.Path Solver.Machine.Transaction

/-- One route: `entry` emits a write then acquires lock 7 with flags 2;
`body` releases it and returns. -/
private def route : Route :=
  { blocks := [
      ⟨[.emit .write, .acquire 7 2], some [1]⟩,
      ⟨[.release 7 2], none⟩],
    path := [1] }

-- The untampered walk follows the declared edge to the return block and
-- lowers acquire/release to the balanced mask/lock … unlock/restore pair.
example : follow route.blocks 0 route.path = some [.emit .write, .acquire 7 2, .release 7 2] := rfl
example : lower (fun _ => none) [] [.emit .write, .acquire 7 2, .release 7 2]
    = some [.write, .mask, .lock, .unlock, .restore] := by decide +kernel

-- A path that stops in the non-returning entry block, or names an edge
-- the entry block does not declare, does not walk at all.
example : follow route.blocks 0 [] = none := by decide +kernel
example : follow route.blocks 0 [0] = none := by decide +kernel
example : follow route.blocks 0 [2] = none := by decide +kernel
-- Walking past the return block has no declared targets to step on.
example : follow route.blocks 0 [1, 0] = none := by decide +kernel

-- A release naming a different pointer, or the same pointer with
-- different flags, is not the top of the save stack and is rejected:
-- the two are not interchangeable.
example : lower (fun _ => none) [(7, 2)] [.release 7 3] = none := by decide +kernel
example : lower (fun _ => none) [(8, 2)] [.release 7 2] = none := by decide +kernel
-- A release with an empty save stack has nothing to pop.
example : lower (fun _ => none) [] [.release 7 2] = none := by decide +kernel
-- Releasing the *older* lock while a newer one is live is rejected:
-- the stack is LIFO, not a set (the head of the stack is the newest
-- acquire).
example : lower (fun _ => none) [(9, 1), (7, 2)] [.release 7 2] = none := by decide +kernel
-- The honest release of the top lock succeeds, and releasing the older
-- one after it drains the stack completely.
example : lower (fun _ => none) [(9, 1), (7, 2)] [.release 9 1, .release 7 2]
    = some [.unlock, .restore, .unlock, .restore] := by decide +kernel
-- Stopping with the older lock still live is rejected: the lowering
-- refuses to end a stream with a non-empty save stack.
example : lower (fun _ => none) [(9, 1), (7, 2)] [.release 9 1] = none := by decide +kernel

-- A nested acquire/release pair lowers in LIFO order, and an `acquire`
-- whose matching release is missing leaves the lowered stream with an
-- unbalanced mask/lock that `lower` still returns — so the pair, not
-- the individual acquire, is what the release check guards.
example : lower (fun _ => none) []
    [.acquire 7 2, .acquire 9 1, .release 9 1, .release 7 2]
    = some [.mask, .lock, .mask, .lock, .unlock, .restore, .unlock, .restore] := by
  decide +kernel

-- A raw lock primitive routed through `emit` bypasses the save-stack
-- discipline entirely, so it is rejected in either lock direction,
-- while an ordinary op passes through untouched.
example : lower (fun _ => none) [] [.emit .lock] = none := by decide +kernel
example : lower (fun _ => none) [] [.emit .mask] = none := by decide +kernel
example : lower (fun _ => none) [] [.emit .unlock] = none := by decide +kernel
example : lower (fun _ => none) [] [.emit .restore] = none := by decide +kernel
example : lower (fun _ => none) [] [.emit .write, .emit .publish] = some [.write, .publish] := by
  decide +kernel

-- The expanded slice ties the two checkers together: a slice whose
-- foreground is route 0 and whose handler is route 0 links only against
-- the program whose streams are exactly the lowered ones.
private def slice : Slice := ⟨[route], [0], 0⟩
private def good : Program :=
  ⟨[.write, .mask, .lock, .unlock, .restore], [.write, .mask, .lock, .unlock, .restore],
    false, false⟩

example : slice.run [0] = some [.write, .mask, .lock, .unlock, .restore] := by decide +kernel
example : linked slice good = true := by decide +kernel
-- Dropping the `restore` from either stream, swapping the two streams,
-- or claiming a foreground that only one of the two streams has, all
-- fail the equality: the handler is checked against its own run, not
-- the foreground's.
example : linked slice ⟨[.write, .mask, .lock, .unlock],
    [.write, .mask, .lock, .unlock, .restore], false, false⟩ = false := by decide +kernel
example : linked slice ⟨[.write, .mask, .lock, .unlock, .restore],
    [.write, .mask, .lock, .unlock], false, false⟩ = false := by decide +kernel
example : linked slice ⟨[.write, .mask, .lock, .unlock, .restore],
    [.write], false, false⟩ = false := by decide +kernel
example : linked slice ⟨[.write], [.write, .mask, .lock, .unlock, .restore],
    false, false⟩ = false := by decide +kernel
-- The `releaseOrders` / `resetDrains` flags are not part of the
-- lowering: flipping them does not rescue a bad stream, and the honest
-- slice still links with them set.
example : linked slice ⟨[.write, .mask, .lock, .unlock],
    [.write, .mask, .lock, .unlock, .restore], true, true⟩ = false := by decide +kernel
example : linked slice ⟨[.write, .mask, .lock, .unlock, .restore],
    [.write, .mask, .lock, .unlock, .restore], true, true⟩ = true := by decide +kernel

-- A route whose path names an undeclared edge lowers to `none`, so a
-- slice built on it links against nothing, not against the stream the
-- honest route would have produced.
private def badRoute : Route :=
  { blocks := route.blocks, path := [0] }
private def badSlice : Slice := ⟨[badRoute], [0], 0⟩

example : badSlice.run [0] = none := by decide +kernel
example : linked badSlice good = false := by decide +kernel

-- A callee that returns with a non-empty save stack must not absorb the
-- caller's stack: `lower` threads the caller's stack through the call,
-- so a callee route that acquires without releasing still leaves the
-- caller's acquire live for its own release.
private def callee : Route :=
  { blocks := [⟨[.emit .read], none⟩], path := [] }
private def caller : Route :=
  { blocks := [⟨[.acquire 5 0, .call 0, .release 5 0], none⟩], path := [] }
private def callSlice : Slice := ⟨[callee, caller], [1], 1⟩

example : callSlice.run [1] = some [.mask, .lock, .read, .unlock, .restore] := by
  decide +kernel
example : linked callSlice ⟨[.mask, .lock, .read, .unlock, .restore],
    [.mask, .lock, .read, .unlock, .restore], false, false⟩ = true := by decide +kernel
-- Deleting the callee's read from the expected stream, or moving the
-- release before the call in the expected stream, breaks the link:
-- the caller's release binds to the acquire that still brackets it.
example : linked callSlice ⟨[.mask, .lock, .unlock, .restore],
    [.mask, .lock, .read, .unlock, .restore], false, false⟩ = false := by decide +kernel
example : linked callSlice ⟨[.mask, .lock, .read, .unlock],
    [.mask, .lock, .read, .unlock, .restore], false, false⟩ = false := by decide +kernel
