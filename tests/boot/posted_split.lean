import Solver.EndToEnd.PolledRoundtrip

namespace PostedSplitTest
open Solver.Core Solver.Machine Solver.EndToEnd Solver.Machine.PolledOutput
open Solver.Machine.PostedOutput.Stream

def ram : PhysicalMemory := fun a => a.toUInt8

def window (base : Nat) : UserCopy.Window :=
  ⟨base, fun v => some v.addr, fun _ => none, fun _ _ => true⟩

-- Three copied bytes, then a source fault. The sender can still read the
-- old fourth byte through a different virtual address.
def q : UserCopy.Request :=
  ⟨{ window 31 with permit := fun v _ => v < 34 }, window 80⟩
def short := UserCopy.run q ram 4
def sender : UserCopy.Window := { window 180 with table := fun v => some (v.addr - 100) }

theorem safe : UserCopy.Safe q 4 := by
  have apart : ∀ j < 4, ∀ i < j,
      q.src.resolve j ≠ q.dst.resolve i ∧ q.dst.resolve j ≠ q.dst.resolve i := by decide +kernel
  refine ⟨by decide, by decide, fun i j d lt hj hit => ?_⟩
  rw [← hit]
  exact apart j hj i lt

theorem alias : CopyOut.Alias sender.table sender.permit sender.cache sender.base q.dst short.done := by
  have agree : ∀ j < short.done,
      (MMU.translate sender.table sender.cache ⟨(sender.base+j).toUInt64⟩).1 =
        q.dst.resolve j := by decide +kernel
  exact ⟨by decide +kernel, fun j hj _ hit => ⟨(agree j hj).trans hit, rfl⟩⟩

def ports : Config := ⟨.pio 7 8, 1⟩
def pollReady : Trace := [.vis (.portIn 1 8 1 1)]
def issued : Trace := [.vis (.portOut 1 7 1 31), .tau]

-- A cut after the ready poll retains the reserved byte, even though the
-- checker would reject a capture ending at that poll.
example : short.done = 3 ∧ short.fault = some 34 ∧ short.ram 83 = 83 ∧
    PostedCopy.check ports 1 0 sender short [pollReady] = none := by decide +kernel

example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (z : DMA.State p (ports.registerBank true).spec) (same : z.memory = short.ram)
    (empty : z.bus 0 = []) :
    ∃ u t, Steps (DMA.machine p (ports.registerBank true).spec) z pollReady u ∧
      u.bus 0 = [] ∧ u.devices 0 = z.devices 0 ∧
      Steps (DMA.machine p (ports.registerBank true).spec) u issued t ∧
      t.bus 0 = [] ∧ t.devices 0 = applyByte ports (z.devices 0) 31 := by
  have runs := PostedSplit.execute ports 1 0 (by decide +kernel) s safe sender
    (by rw [start]; exact alias) (chunks := [pollReady, issued]) (rest := [32, 33])
    (by rw [start]; decide +kernel) (xs := pollReady) (ys := issued) rfl z
    (by rw [start]; exact same) empty
  obtain ⟨_, _, bs, mid, u, t, _, _, hit, before, after, left, _, state, _, right, _,
    clear, final⟩ := runs
  rw [before, after] at hit
  have cursor : feed ports 1 0 ⟨.polling [31, 32, 33], false⟩ pollReady =
      some ⟨.pending 31 [32, 33], false⟩ := by decide +kernel
  obtain rfl := Option.some.inj (hit.symm.trans cursor)
  obtain ⟨queue, bank⟩ := state
  exact ⟨u, t, left, queue, bank, right, clear, final⟩

def mapped : Config := ⟨.mmio 10 11, 2⟩
def ready : Label := .vis (.mmioRead 1 3 11 1 2)
def write (b : UInt64) : Label := .vis (.mmioWrite 1 3 10 1 b)
def chunks : List Trace := [[ready, write 31], [], [.tau, ready, write 32, .tau]]
def requests : Trace := [ready, write 31, .tau, ready, write 32]

example : PostedCopy.check mapped 1 3 sender short [requests] = none ∧
    PostedCopy.check mapped 1 3 sender short
      (chunks ++ [[ready, write 33, .tau, ready, write 83, .tau]]) = none := by decide +kernel

-- Split inside the last chunk. Byte 31 has reached the bank, byte 32
-- is in the FIFO and byte 33 remains unsent after the final completion.
example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (z : DMA.State p (mapped.registerBank true).spec) (same : z.memory = short.ram)
    (empty : z.bus 3 = []) :
    (∃ path, Steps (Memory.semantics p .sc) s path { s with memory := short.ram } ∧
      path.length = 6) ∧
    ∃ u t, Steps (DMA.machine p (mapped.registerBank true).spec) z requests u ∧
      u.memory = short.ram ∧ u.bus 3 = [(mapped.dataRegister true, 32)] ∧
      u.devices 3 = applyByte mapped (z.devices 3) 31 ∧
      Steps (DMA.machine p (mapped.registerBank true).spec) u [.tau] t ∧
      t.memory = short.ram ∧ t.bus 3 = [] ∧
      t.devices 3 = applyByte mapped (u.devices 3) 32 := by
  have runs := PostedSplit.execute mapped 1 3 (by decide +kernel) s safe sender
    (by rw [start]; exact alias) (chunks := chunks) (rest := [33])
    (by rw [start]; decide +kernel) (xs := requests) (ys := [.tau]) rfl z
    (by rw [start]; exact same) empty
  rw [start] at runs
  obtain ⟨_, path, bs, mid, u, t, src, _, hit, _, _, left, mem, state, _, right, keep,
    clear, final⟩ := runs
  have read : CopyOut.source q ram short.done = some [31, 32, 33] := by decide +kernel
  obtain rfl := Option.some.inj (src.symm.trans read)
  have cursor : feed mapped 1 3 ⟨.polling [31, 32, 33], false⟩ requests =
      some ⟨.polling [33], true⟩ := by decide +kernel
  obtain rfl := Option.some.inj (hit.symm.trans cursor)
  obtain ⟨committed, b, split, _, fifo, bank⟩ := state
  change [31] ++ [32] = committed ++ [b] at split
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
  refine ⟨path, u, t, left, mem, fifo, bank, right, keep, clear, ?_⟩
  rw [bank]
  exact final

end PostedSplitTest
