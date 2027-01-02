import Solver.Llvm.Equiv

/-! Negative soundness tests for the `Handoff.check` queue-state gate in
`Solver.Llvm.Equiv`, which no other negative suite pins: the entry-point
requirement, the per-block dirty fold, the successor table, and the
readback / fence discharge rules. A successor listed with the wrong
dirty flag, a fence demoted to an ordinary call, a readback with a
tampered operand, a `callbr`, a missing entry point, or a block that
absent from one side must be rejected, while the untampered pair —
both versions carrying the same fence and the same successor table —
is accepted. Each rejection is paired with that acceptance, so a
gate that rejected or accepted everything fails the suite. These are
concrete fixed-input replays of the checker, not unbounded proofs:
they pin the definitions that `check_sound` lifts to `Safe`. -/

open Klean.Llvm Klean.Llvm.Handoff Solver.Machine Solver.Machine.Memory
  Solver.Machine.Memory.Handoff Solver.Core

-- A store dirties the queue; a declared zero-argument fence with a
-- draining order cleans it on the CPU channel.
private def storeFn : Fn :=
  { name := "store", params := [], ret := Ty.i 32,
    blocks := [⟨"entry", [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩], .ret (some (.int 32 0))⟩] }

private def fencedFn : Fn :=
  { name := "fenced", params := [], ret := Ty.i 32,
    blocks := [⟨"entry",
      [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩,
       ⟨none, .call ⟨.fn "fence", [], none, false⟩⟩], .ret (some (.int 32 0))⟩] }

private def cpuPolicy : Policy := ⟨.sc, [("fence", .dmaWmb)], none⟩

-- Entry is dirty; the fence discharges it, so the pair accepts.
example : check cpuPolicy .cpu (fencedFn, fencedFn) [("entry", true)] = true := by decide +kernel
example : check cpuPolicy .cpu (fencedFn, fencedFn) [("entry", true), ("entry", false)] = true :=
  by decide +kernel
-- A store without a fence leaves the block dirty at `ret`.
example : check cpuPolicy .cpu (storeFn, storeFn) [("entry", true)] = false := by decide +kernel
-- The same fence, but the declared order is a no-op (`relaxed` never
-- drains), so the block still returns dirty.
example : check ⟨.sc, [("fence", .relaxed)], none⟩ .cpu (fencedFn, fencedFn) [("entry", true)] = false :=
  by decide +kernel
-- A fence call with an argument is an ordinary write, not a barrier.
example : check cpuPolicy .cpu
    ({ fencedFn with blocks := [⟨"entry",
      [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩,
       ⟨none, .call ⟨.fn "fence", [.int 32 0], none, false⟩⟩],
      .ret (some (.int 32 0))⟩] }, fencedFn) [("entry", true)] = false := by decide +kernel
-- On the device model a `smpMb` fence does not drain, while `dmaWmb`
-- does: demoting the declared order rejects.
example : check ⟨.device, [("fence", .smpMb)], none⟩ .cpu (fencedFn, fencedFn) [("entry", true)] = false :=
  by decide +kernel
example : check ⟨.device, [("fence", .dmaWmb)], none⟩ .cpu (fencedFn, fencedFn) [("entry", true)] = true :=
  by decide +kernel
-- An undeclared zero-argument call is a write, not a fence.
example : check ⟨.sc, [], none⟩ .cpu (fencedFn, fencedFn) [("entry", true)] = false := by decide +kernel
-- A `callbr` is never a handoff successor, whatever the table says.
example : check cpuPolicy .cpu
    ({ fencedFn with blocks := [⟨"entry",
      [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩],
      .callbr ⟨.fn "fence", [], none, false⟩ "entry" []⟩] }, fencedFn)
    [("entry", true), ("entry", false)] = false := by decide +kernel

-- A two-block pair: `entry` stores and branches to `tail`, which
-- fences before returning. The successor must be listed with the
-- dirty flag the store leaves, and both sides must carry the same
-- block.
private def branchFn : Fn :=
  { name := "branch", params := [], ret := Ty.i 32, blocks := [
    ⟨"entry", [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩], .br "tail"⟩,
    ⟨"tail", [⟨none, .call ⟨.fn "fence", [], none, false⟩⟩], .ret (some (.int 32 0))⟩] }

example : check cpuPolicy .cpu (branchFn, branchFn)
    [("entry", true), ("tail", true)] = true := by decide +kernel
-- Listing the successor clean hides the pending store.
example : check cpuPolicy .cpu (branchFn, branchFn)
    [("entry", true), ("tail", false)] = false := by decide +kernel
-- Dropping the entry point rejects even though every block is present.
example : check cpuPolicy .cpu (branchFn, branchFn) [("tail", true)] = false := by decide +kernel
-- An empty table has no entry point at all.
example : check cpuPolicy .cpu (branchFn, branchFn) [] = false := by decide +kernel
-- A table point naming no block in the pair rejects.
example : check cpuPolicy .cpu (branchFn, branchFn)
    [("entry", true), ("tail", true), ("ghost", true)] = false := by decide +kernel
-- One side missing the successor block rejects, even with a table
-- that otherwise matches.
example : check cpuPolicy .cpu (branchFn, { branchFn with blocks := branchFn.blocks.take 1 })
    [("entry", true), ("tail", true)] = false := by decide +kernel
-- One side fences in `entry` instead of storing: its successor is
-- clean, so the shared dirty table entry no longer describes it.
example : check cpuPolicy .cpu
    (branchFn, { branchFn with blocks := [⟨"entry",
      [⟨none, .call ⟨.fn "fence", [], none, false⟩⟩], .br "tail"⟩,
      branchFn.blocks[1]!] })
    [("entry", true), ("tail", true)] = false := by decide +kernel

-- A conditional branch: both arms must be listed, each with the
-- dirty flag the block leaves; each arm fences before returning.
private def condFn : Fn :=
  { name := "cond", params := [], ret := Ty.i 32, blocks := [
    ⟨"entry", [⟨some "c", .icmp .eq (.int 32) (.reg "p") (.int 32 0)⟩], .cbr (.reg "c") "yes" "no"⟩,
    ⟨"yes", [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩,
      ⟨none, .call ⟨.fn "fence", [], none, false⟩⟩], .ret (some (.int 32 0))⟩,
    ⟨"no", [⟨none, .call ⟨.fn "fence", [], none, false⟩⟩], .ret (some (.int 32 0))⟩] }

example : check cpuPolicy .cpu (condFn, condFn)
    [("entry", true), ("yes", true), ("no", true)] = true := by decide +kernel
-- The `yes` arm is dirty at its `ret`; claiming it clean rejects.
example : check cpuPolicy .cpu (condFn, condFn)
    [("entry", true), ("yes", false), ("no", true)] = false := by decide +kernel
-- Dropping the `no` successor leaves the branch unclosed.
example : check cpuPolicy .cpu (condFn, condFn)
    [("entry", true), ("yes", true)] = false := by decide +kernel

-- A switch: the default and every case target must be listed.
private def switchFn : Fn :=
  { name := "switch", params := [], ret := Ty.i 32, blocks := [
    ⟨"entry", [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩],
      .switch (.reg "p") "other" [⟨0, "zero"⟩]⟩,
    ⟨"zero", [⟨none, .call ⟨.fn "fence", [], none, false⟩⟩], .ret (some (.int 32 0))⟩,
    ⟨"other", [⟨none, .call ⟨.fn "fence", [], none, false⟩⟩], .ret (some (.int 32 0))⟩] }

example : check cpuPolicy .cpu (switchFn, switchFn)
    [("entry", true), ("zero", true), ("other", true)] = true := by decide +kernel
-- A case target listed clean hides the pending store.
example : check cpuPolicy .cpu (switchFn, switchFn)
    [("entry", true), ("zero", false), ("other", true)] = false := by decide +kernel
-- Dropping the default successor rejects.
example : check cpuPolicy .cpu (switchFn, switchFn)
    [("entry", true), ("zero", true)] = false := by decide +kernel

-- The posted channel: fences never discharge the obligation, only
-- a readback matching the declared operands does.
private def readbackFn : Fn :=
  { name := "readback", params := [], ret := Ty.i 32, blocks := [
    ⟨"entry", [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩,
      ⟨none, .call ⟨.fn "rb", [.reg "p"], none, false⟩⟩], .ret (some (.int 32 0))⟩] }

private def postedPolicy : Policy := ⟨.sc, [("fence", .dmaWmb)], some ("rb", [.reg "p"])⟩

example : check postedPolicy .posted (readbackFn, readbackFn) [("entry", true)] = true :=
  by decide +kernel
-- On the CPU channel a readback leaves `dirty` untouched, so the
-- pending store still dirties the return.
example : check postedPolicy .cpu (readbackFn, readbackFn) [("entry", true)] = false :=
  by decide +kernel
-- A readback with a tampered operand is an ordinary write on the
-- posted channel, so the obligation survives to `ret`.
example : check postedPolicy .posted
    ({ readbackFn with blocks := [⟨"entry",
      [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩,
       ⟨none, .call ⟨.fn "rb", [.reg "q"], none, false⟩⟩],
      .ret (some (.int 32 0))⟩] }, readbackFn) [("entry", true)] = false := by decide +kernel
-- A readback of the wrong name is likewise an ordinary write.
example : check postedPolicy .posted
    ({ readbackFn with blocks := [⟨"entry",
      [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩,
       ⟨none, .call ⟨.fn "other", [.reg "p"], none, false⟩⟩],
      .ret (some (.int 32 0))⟩] }, readbackFn) [("entry", true)] = false := by decide +kernel
-- A fence on the posted channel leaves the obligation in place.
example : check postedPolicy .posted (fencedFn, fencedFn) [("entry", true)] = false := by decide +kernel
-- An indirect call is a write, never a declared barrier.
example : check cpuPolicy .cpu
    ({ fencedFn with blocks := [⟨"entry",
      [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩,
       ⟨none, .call ⟨.indirect (.reg "fp"), [], none, false⟩⟩],
      .ret (some (.int 32 0))⟩] }, fencedFn) [("entry", true)] = false := by decide +kernel
-- An `unreachable` terminator has no successors to close.
example : check cpuPolicy .cpu
    ({ fencedFn with blocks := [⟨"entry",
      [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩,
       ⟨none, .call ⟨.fn "fence", [], none, false⟩⟩], .unreachable⟩] }, fencedFn)
    [("entry", true)] = true := by decide +kernel
example : check cpuPolicy .cpu
    ({ fencedFn with blocks := [⟨"entry",
      [⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩], .unreachable⟩] }, fencedFn)
    [("entry", true)] = true := by decide +kernel

-- The queue-state fold itself: a write dirties, a draining fence
-- cleans, a readback keeps the CPU state and discharges the posted
-- one, and a non-draining fence keeps both.
example : Memory.Handoff.update .sc true .write = true := by decide +kernel
example : Memory.Handoff.update .sc true (Action.fence .dmaWmb) = false := by decide +kernel
example : Memory.Handoff.update .device true (Action.fence .smpMb) = true := by decide +kernel
example : Memory.Handoff.update .sc true .readback = true := by decide +kernel
example : Memory.Handoff.update .sc false .readback = false := by decide +kernel
example : Memory.Handoff.postedUpdate true (Action.fence .dmaWmb) = true := by decide +kernel
example : Memory.Handoff.postedUpdate true .readback = false := by decide +kernel
example : Memory.Handoff.postedUpdate true .write = true := by decide +kernel
example : Memory.Handoff.postedUpdate false .write = true := by decide +kernel

-- The effect projection: only direct zero-argument calls on the
-- fence list are barriers, a readback needs the exact operands,
-- and every other call or store is a write.
example : effect cpuPolicy ⟨none, .call ⟨.fn "fence", [], none, false⟩⟩ =
    some (Memory.Handoff.Action.fence .dmaWmb) := by decide +kernel
example : effect cpuPolicy ⟨none, .call ⟨.fn "fence", [.int 32 0], none, false⟩⟩ =
    some Memory.Handoff.Action.write := by decide +kernel
example : effect cpuPolicy ⟨none, .call ⟨.indirect (.reg "fp"), [], none, false⟩⟩ =
    some Memory.Handoff.Action.write := by decide +kernel
example : effect cpuPolicy ⟨none, .store (.i 32) (.reg "p") (.int 32 0) 4⟩ =
    some Memory.Handoff.Action.write := by decide +kernel
example : effect cpuPolicy ⟨some "x", .binop .add {} 32 (.reg "p") (.int 32 1)⟩ = none :=
  by decide +kernel
example : effect postedPolicy ⟨none, .call ⟨.fn "rb", [.reg "p"], none, false⟩⟩ =
    some Memory.Handoff.Action.readback := by decide +kernel
example : effect postedPolicy ⟨none, .call ⟨.fn "rb", [.reg "q"], none, false⟩⟩ =
    some Memory.Handoff.Action.write := by decide +kernel
example : effect postedPolicy ⟨none, .call ⟨.fn "rb", [], none, false⟩⟩ =
    some Memory.Handoff.Action.write := by decide +kernel
