import Solver.EndToEnd.PostedRetryReturn

namespace PostedEmptyAttemptsTest
open Solver.Core Solver.Machine Solver.EndToEnd Solver.Machine.PolledOutput

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Three copied bytes, then a source fault. Only the first two are sent.
def q : UserCopy.Request :=
  ⟨{ window 31 with permit := fun v _ => v < 34 }, window 80⟩
def short := UserCopy.run q ram 4
def sender : UserCopy.Window := { window 180 with table := fun v => some (v.addr - 100) }

def ports : Config := ⟨.pio 7 8, 1⟩

-- One completed write: ready poll, posted write, drain.
def send (b : UInt64) : List Trace :=
  [[.vis (.portIn 1 8 1 1)], [.vis (.portOut 1 7 1 b)], [.tau]]

-- Empty attempts `[]` on both sides of the single non-empty attempt,
-- and an empty chunk `[]` inside that attempt.
def attempts : List (List Trace) := [[], ([] : List Trace) ++ send 31 ++ send 32, []]

-- The same two writes, but the second completion is missing from the
-- non-empty attempt; the following attempt starts with it.
def missing : List (List Trace) := [[], (send 31).take 2, send 32]

example : short.done = 3 ∧ short.fault = some 34 ∧
    PostedRetry.check ports 1 0 sender short attempts = some [33] ∧
    PostedRetryReturn.sent ports 1 0 attempts = [31, 32] ∧
    PostedRetry.check ports 1 0 sender short missing = none := by decide +kernel

-- Splitting off the leading empty attempt leaves the residual
-- unchanged, and replaying the remainder resumes on it.
example : PostedRetry.check ports 1 0 sender short [[]] = some [31, 32, 33] ∧
    PostedRetry.retry ports 1 0 [31, 32, 33]
      [([] : List Trace) ++ send 31 ++ send 32, []] = some [33] ∧
    PostedRetryReturn.sent ports 1 0 [[]] = [] := by
  have acc : PostedRetry.check ports 1 0 sender short
      ([[]] ++ [([] : List Trace) ++ send 31 ++ send 32, []]) = some [33] := by decide +kernel
  obtain ⟨h1, h2⟩ := PostedRetryReturn.split ports 1 0 [[]]
    [([] : List Trace) ++ send 31 ++ send 32, []] acc
  exact ⟨by decide +kernel, h2, by rfl⟩

end PostedEmptyAttemptsTest
