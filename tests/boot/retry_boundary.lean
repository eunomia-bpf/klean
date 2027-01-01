import Solver.EndToEnd.PostedRetryReturn

namespace RetryBoundaryTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd
open Solver.EndToEnd.RetryBoundary

def cfg : Config := ⟨.pio 7 8, 4⟩
def busy : Label := .vis (.portIn 1 8 1 2)
def ready : Label := .vis (.portIn 1 8 1 6)
def write : Label := .vis (.portOut 1 7 1 40)

def capture : List Trace := [[busy, ready], [write, .tau, busy]]
def validCuts : List (List Trace) :=
  [[], [[busy], []], [[ready], [write], [.tau]], [[]], [[busy]]]
def afterReady : List (List Trace) := [[[busy, ready]], [], [[write, .tau, busy]]]
def afterWrite : List (List Trace) := [[[busy, ready, write], []], [[.tau, busy]]]

-- A ready poll has an empty queue but commits the next request to a write.
-- The write consumes the byte but still requires its own completion.
example : validCuts.flatten.flatten = capture.flatten ∧
    afterReady.flatten.flatten = capture.flatten ∧
    afterWrite.flatten.flatten = capture.flatten ∧
    boundaries cfg validCuts = true ∧ boundaries cfg afterReady = false ∧
    boundaries cfg afterWrite = false ∧
    PostedRetry.retry cfg 1 2 [40, 41] validCuts = some [41] ∧
    PostedRetry.retry cfg 1 2 [40, 41] afterReady = none ∧
    PostedRetry.retry cfg 1 2 [40, 41] afterWrite = none := by decide +kernel

-- Repartition across the original chunk edges and recover a drained run.
example {p : Platform} (s : Memory.State p .sc) {q : UserCopy.Request}
    (safe : UserCopy.Safe q 2)
    (alias : CopyOut.Alias q.dst.table q.dst.permit q.dst.cache q.dst.base q.dst
      (UserCopy.run q s.memory 2).done)
    (flat : PostedCopy.check cfg 1 2 q.dst (UserCopy.run q s.memory 2) capture = some [41])
    (z : DMA.State p (cfg.registerBank true).spec)
    (same : z.memory = (UserCopy.run q s.memory 2).ram) (empty : z.bus 2 = []) :
    CopyOut.source q s.memory (UserCopy.run q s.memory 2).done = some [40, 41] ∧
    ∃ t, PostedRetry.Drained cfg 1 2 z validCuts t ∧ t.bus 2 = [] ∧
      t.devices 2 = applyByte cfg (z.devices 2) 40 := by
  obtain ⟨src, t, drained, _, clear, _, bank⟩ :=
    execute cfg 1 2 (by decide +kernel) s safe q.dst alias flat
      (attempts := validCuts) rfl (by decide +kernel) z same empty
  exact ⟨src, t, drained, clear, bank⟩

def mmio : Config := ⟨.mmio 0x100000007 0x100000008, 128⟩
def read : Label := .vis (.mmioRead 1 2 0x100000008 1 129)
def store : Label := .vis (.mmioWrite 1 2 0x100000007 1 40)

-- Legal end labels alone cannot validate an extra completion.
example : boundaries mmio [[[read], [store, .tau]], [[.tau]]] = true ∧
    PostedRetry.retry mmio 1 2 [40] [[[read], [store, .tau]], [[.tau]]] = none ∧
    PostedRetry.retry mmio 1 2 [40] [[[read], [store, .tau]], []] = some [] ∧
    boundaries mmio [[[read]], [[store, .tau]]] = false ∧
    boundaries mmio [[[read, store]], [[.tau]]] = false := by decide +kernel

end RetryBoundaryTest
