import Solver.EndToEnd.CopyReplay

namespace CopyReplayTest
open Solver.Core Solver.Machine Solver.Machine.PolledOutput Solver.EndToEnd

def ram : PhysicalMemory := fun a => a.toUInt8
def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- A source fault leaves two bytes in a buffer accessed through a different mapping.
def q : UserCopy.Request :=
  ⟨{ window 31 with permit := fun v _ => v < 33 }, window 80⟩
def short := UserCopy.run q ram 3
def sender : UserCopy.Window := { window 180 with table := fun v => some (v.addr - 100) }

def mapped : Config := ⟨.mmio 12 13, 4⟩
def busy : Label := .vis (.mmioRead 1 2 13 1 0)
def ready : Label := .vis (.mmioRead 1 2 13 1 4)
def write : Label := .vis (.mmioWrite 1 2 12 1 31)
def chunks : List Trace := [[busy, ready], [write], [], [.tau, busy]]
def misplaced : List Trace := [[busy, ready], [write], [busy, .tau]]
def requests : Trace := [busy, ready, write, busy]

example : short.done = 2 ∧ short.fault = some 33 ∧
    chunks.flatten.filter (· != .tau) = requests ∧
    misplaced.flatten.filter (· != .tau) = requests ∧
    PolledCopy.replay mapped 1 2 sender short requests = some [0, 4, 0] ∧
    PostedCopy.check mapped 1 2 sender short chunks = some [32] ∧
    PostedCopy.check mapped 1 2 sender short misplaced = none := by decide +kernel

-- Full PIO consumption still requires the last completion.
def ports : Config := ⟨.pio 9 10, 1⟩
def pair : Trace := [.vis (.portIn 1 10 1 1), .vis (.portOut 1 9 1 31),
  .vis (.portIn 1 10 1 1), .vis (.portOut 1 9 1 32)]

example : PolledCopy.replay ports 1 2 sender short pair = some [1, 1] ∧
    PostedCopy.check ports 1 2 sender short [schedule ports 1 2 true pair] = some [] ∧
    PostedCopy.check ports 1 2 sender short [(schedule ports 1 2 true pair).dropLast] = none := by
  decide +kernel

-- The first byte reaches both banks. The second stays unsent after the busy poll.
example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (x : DMA.State p mapped.bank.spec) (y : DMA.State p (mapped.registerBank true).spec)
    (copied : x.memory = short.ram) (same : y.memory = x.memory)
    (banks : x.devices 2 = y.devices 2) (syncEmpty : x.bus 2 = []) (postedEmpty : y.bus 2 = []) :
    ∃ u v, Steps (DMA.machine p mapped.bank.spec) x requests u ∧
      Steps (DMA.machine p (mapped.registerBank true).spec) y chunks.flatten v ∧
      u.bus 2 = [] ∧ v.bus 2 = [] ∧ u.memory = short.ram ∧ v.memory = short.ram ∧
      u.devices 2 = v.devices 2 ∧ v.devices 2 = applyByte mapped (y.devices 2) 31 := by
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
  obtain ⟨_, _, _, _, runs⟩ := CopyReplay.execute mapped 1 2 sender (by decide +kernel) s safe
    (by rw [start]; exact alias) (chunks := chunks) (rest := [32])
    (by rw [start]; decide +kernel) x y (by rw [start]; exact copied) same banks syncEmpty postedEmpty
  rw [start] at runs
  exact runs

end CopyReplayTest
