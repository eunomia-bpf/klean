import Solver.EndToEnd.PostedRetryReturn

namespace PostedEmptyAttemptsTest
open Solver.Core Solver.Machine Solver.Machine.Privilege
open Solver.EndToEnd Solver.EndToEnd.WritePath
open Solver.EndToEnd.TranslatedPort (buffer)

-- A small source and a translated destination buffer. Bytes 0, 1 and 2 of
-- the destination window at 0x4000.. live in three non-adjacent frames.
private def pages : PageTable := fun v =>
  if v.addr = 0x4000 then some 0x8000
  else if v.addr = 0x4001 then some 0x9000
  else if v.addr = 0x4002 then some 0xa000
  else none

private def allow : VirtAddr → PhysAddr → Bool :=
  fun _ pa => pa == 0x8000 || pa == 0x9000 || pa == 0xa000

private def cold : Tlb := fun _ => none

private def dst : UserCopy.Window := ⟨0x4000, pages, cold, allow⟩

private def src : UserCopy.Window :=
  ⟨0x7000, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

private def ram : PhysicalMemory := fun a =>
  if a = 0x7000 then 31 else if a = 0x7001 then 32 else if a = 0x7002 then 33
  else a.toUInt8

private def q : UserCopy.Request := ⟨src, dst⟩
private def copied := UserCopy.run q ram 3

private def cfg : PolledOutput.Config := ⟨.mmio 10 11, 2⟩
private def ready : Label := .vis (.mmioRead 1 3 11 1 2)
private def write (b : UInt64) : Label := .vis (.mmioWrite 1 3 10 1 b)
private def first : Trace := [ready, write 31, .tau]
private def second : Trace := [ready, write 32, .tau]

-- One attempt carries two completed writes, with an empty chunk at either
-- end and between them.
private def pair : List Trace := [[], first, [], second, []]

-- Empty attempts (no chunks, or one empty chunk) surround the writing
-- attempt on both sides.
private def attempts : List (List Trace) := [[], [[]], pair, [], [[]]]

-- The three copied bytes are visible through the translated buffer.
example : copied.done = 3 ∧ copied.fault = none ∧
    buffer pages (fun _ _ => true) copied.ram cold 0x4000 3 = some [31, 32, 33] := by
  decide +kernel

-- Both completed writes are observed and only the residual byte remains.
example : PostedRetryReturn.sent cfg 1 3 attempts = [31, 32] ∧
    PostedRetry.check cfg 1 3 dst copied attempts = some [33] ∧
    PostedRetry.check cfg 1 3 dst copied (attempts ++ [[[]]]) = some [33] ∧
    PostedRetry.check cfg 1 3 dst copied ([[]] ++ attempts) = some [33] := by
  decide +kernel

-- An empty boundary keeps every copied byte residual. The split at the
-- empty attempts before the writing attempt returns the whole buffer.
example :
    buffer pages (fun _ _ => true) copied.ram cold 0x4000 3 = some [31, 32, 33] ∧
    PostedRetry.check cfg 1 3 dst copied [[], [[]]] = some [31, 32, 33] ∧
    PostedRetry.retry cfg 1 3 [31, 32, 33] [pair, [], [[]]] = some [33] := by
  have h := PostedRetryReturn.split cfg 1 3 (sender := dst) (r := copied) (rest := [33])
    (xs := [[], [[]]]) (ys := [pair, [], [[]]]) (by decide +kernel)
  have s : PostedRetryReturn.sent cfg 1 3 [pair, [], [[]]] = [31, 32] := by decide +kernel
  rw [s] at h
  exact ⟨by decide +kernel, h.1, h.2⟩

-- After the writing attempt the residual is the third copied byte, still
-- visible in its own translated frame. Trailing empty attempts keep it.
example :
    PostedRetry.check cfg 1 3 dst copied [[], [[]], pair] = some [33] ∧
    PostedRetry.retry cfg 1 3 [33] [[], [[]]] = some [33] ∧
    buffer pages (fun _ _ => true) copied.ram cold 0x4002 1 = some [33] := by
  have h := PostedRetryReturn.split cfg 1 3 (sender := dst) (r := copied) (rest := [33])
    (xs := [[], [[]], pair]) (ys := [[], [[]]]) (by decide +kernel)
  have s : PostedRetryReturn.sent cfg 1 3 [[], [[]]] = [] := by decide +kernel
  rw [s] at h
  exact ⟨h.1, h.2, by decide +kernel⟩

-- Missing the completion of the second write rejects the attempt; the
-- next attempt opening with that completion does not repair the boundary.
-- Flattening the chunks would accept it, so the attempt glue is load
-- bearing here.
private def late : List (List Trace) :=
  [[], [[], first, [], [ready, write 32]], [[.tau], []], []]

example : PostedRetry.retry cfg 1 3 [31, 32, 33] late = none ∧
    PostedRetry.check cfg 1 3 dst copied late = none ∧
    PostedRetry.check cfg 1 3 dst copied attempts = some [33] ∧
    PostedCopy.check cfg 1 3 dst copied late.flatten = some [33] := by
  decide +kernel

-- A completion is rejected at the start of an attempt or chunk when no
-- write is awaiting one.
example :
    PostedRetry.check cfg 1 3 dst copied [[], pair, [[.tau]]] = none ∧
    PostedRetry.retry cfg 1 3 [31, 32, 33] [[], [[], first, [.tau], []], []] = none ∧
    PostedRetry.check cfg 1 3 dst copied [[], pair, [[]], [[.tau], []], []] = none := by
  decide +kernel

-- A source fault after the third byte leaves the same residual when the
-- sender reads the destination through a distinct virtual alias.
private def short := UserCopy.run
  ⟨{ src with permit := fun v _ => v < 0x7003 }, dst⟩ ram 4
private def sender : UserCopy.Window :=
  ⟨0x5000, fun v => pages ⟨v.addr - 0x1000⟩, cold, allow⟩
private def ports : PolledOutput.Config := ⟨.pio 7 8, 1⟩
private def send (b : UInt64) : List Trace :=
  [[.vis (.portIn 1 8 1 1)], [.vis (.portOut 1 7 1 b)], [.tau]]

example : short.done = 3 ∧ short.fault = some 0x7003 ∧
    PostedRetry.check ports 1 0 sender short [[], send 31 ++ [[]] ++ send 32, []] = some [33] ∧
    PostedRetry.check ports 1 0 sender short [[], (send 31).take 2, send 32] = none := by
  decide +kernel

end PostedEmptyAttemptsTest
