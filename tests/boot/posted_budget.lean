import Solver.EndToEnd.PolledRoundtrip

namespace PostedBudgetTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def cfg : Config := ⟨.pio 11 12, 4⟩
def pollByte (v : UInt64) : Label := .vis (.portIn 1 12 1 v)
def writeByte (v : UInt64) : Label := .vis (.portOut 1 11 1 v)

def polls : List (List UInt8) := [[5], [0, 2], [], [4, 6], [4]]
def payload : List UInt8 := [31, 32]
def runs := PostedBudget.attempts cfg 1 3 payload polls

-- One busy retry and one empty batch separate the writes. Neither the
-- unused sample in the fourth batch nor the last batch produces traffic.
example : runs = [[[pollByte 5, writeByte 31, .tau]], [[pollByte 0, pollByte 2]],
      [[]], [[pollByte 4, writeByte 32, .tau]], [[]]] ∧
    PostedRetry.retry cfg 1 3 payload runs = some [] ∧
    PostedRetry.retry cfg 1 3 payload (runs.take 3) = some [32] ∧
    observe cfg 1 3 runs.flatten.flatten = payload := by decide +kernel

def ram : PhysicalMemory := fun a => a.toUInt8
def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩
def sender := window 80
def q : UserCopy.Request := ⟨window 31, { sender with permit := fun v _ => v < 82 }⟩
def short := UserCopy.run q ram 3

-- A fully drained sender can still be one byte short of the request.
-- There are four ready samples but the stale third byte is never sent.
example : polls.flatten.countP cfg.ready = 4 ∧ short.done = 2 ∧ short.fault = some 82 ∧
    short.ram 82 = 82 ∧ PostedRetry.check cfg 1 3 sender short runs = some [] ∧
    PostedRetry.check cfg 1 3 sender short (PostedBudget.attempts cfg 1 3 [31, 32, 82] polls) =
      none := by decide +kernel

-- For a request of two the very same copy windows and polls suffice.
-- With just one ready sample the sender retains the last byte.
example : (UserCopy.run q ram 2).fault = none ∧
    PostedRetry.check cfg 1 3 sender (UserCopy.run q ram 2) runs = some [] ∧
    PostedRetry.check cfg 1 3 sender (UserCopy.run q ram 2)
      (PostedBudget.attempts cfg 1 3 payload (polls.take 3)) = some [32] := by decide +kernel

example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (z : DMA.State p (cfg.registerBank true).spec) (same : z.memory = short.ram)
    (empty : z.bus 3 = []) :
    (observe cfg 1 3 runs.flatten.flatten).length ≠ 3 ∧
    ∃ t, PostedRetry.Drained cfg 1 3 z runs t ∧ t.bus 3 = [] ∧ t.memory = short.ram ∧
      t.devices 3 = payload.foldl (applyByte cfg) (z.devices 3) := by
  have safe : UserCopy.Safe q 3 := by
    have apart : ∀ j < 3, ∀ i < j,
        q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
    refine ⟨by decide, by decide, fun i j d lt hj hit => ?_⟩
    rw [← hit]
    exact apart j hj i lt
  have alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst short.done := by
    have agree : ∀ j < short.done,
        (MMU.translate sender.table sender.cache ⟨(sender.base+j).toUInt64⟩).1 =
          q.dst.resolve j := by decide +kernel
    exact ⟨by decide +kernel, fun j hj _ hit => ⟨(agree j hj).trans hit, rfl⟩⟩
  obtain ⟨_, _, bs, src, _, _, seen, full, t, drained, _, clear, mem, bank⟩ :=
    PostedBudget.execute cfg 1 3 (by decide +kernel) s safe sender
      (by rw [start]; exact alias) polls z (by rw [start]; exact same) empty
  rw [start] at src full mem
  have read : CopyOut.source q ram short.done = some payload := by decide +kernel
  obtain rfl : bs = payload := Option.some.inj (src.symm.trans read)
  rw [seen] at bank
  exact ⟨fun h => (by decide +kernel : short.fault ≠ none) (full.mp h).1,
    t, drained, clear, mem, bank⟩

end PostedBudgetTest
