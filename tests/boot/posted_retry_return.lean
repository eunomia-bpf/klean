import Solver.EndToEnd.PostedRetryReturn

namespace PostedRetryReturnTest
open Solver.Core Solver.Machine Solver.Machine.Privilege Solver.EndToEnd Solver.EndToEnd.WritePath

-- The fourth byte lies outside the user mapping.
private def space : Privilege.Space := ⟨fun v => some v.addr, fun v => decide (v.addr < 10)⟩
private def priv : Region := fun a => !space.permitted ⟨a⟩
private def cold : Tlb := fun _ => none
private def dst : UserCopy.Window := ⟨60, space.kernel, cold, fun _ _ => true⟩
private def caller : Arch.X86.State :=
  ⟨{ regs := (({} : _root_.X86.Regs).set .rsi 7).set .rdx 4, rip := 1 }, .user,
    fun _ => 0, (fun | .efer => 1 | .lstar => 80 | _ => 0), 0, false, []⟩

private def site : UserCopy.Site := ⟨16, 16, 32, 32, 5, 44, 1, 0, 0⟩
private def ram : PhysicalMemory := fun a =>
  if a = 16 then 0xf3 else if a = 17 then 0xa4
  else if 32 ≤ a ∧ a < 44 then
    [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0][a.toNat - 32]?.getD 0
  else if a = 80 then 0x48 else if a = 81 then 0x0f else if a = 82 then 7
  else a.toUInt8

private def short := UserCopy.run (request space cold caller dst) ram (count caller)
private def ports : PolledOutput.Config := ⟨.pio 5 6, 2⟩
private def send (b : UInt64) : List Trace :=
  [[.vis (.portIn 0 6 1 2)], [.vis (.portOut 0 5 1 b)], [.tau]]
private def first := [send 7, [[.vis (.portIn 0 6 1 0)]]]
private def attempts := first ++ [send 8]

-- Stopping during a write cannot justify a return, nor can replaying
-- the first byte after a busy attempt.
example : short.done = 3 ∧ short.fault = some 10 ∧
    PostedRetry.check ports 0 1 dst short attempts = some [9] ∧
    PostedRetry.check ports 0 1 dst short (first ++ [(send 8).take 2]) = none ∧
    PostedRetry.check ports 0 1 dst short (first ++ [send 7]) = none := by decide +kernel

private theorem separate : Separate space cold priv := by
  intro v pa ok hit
  rcases hit with walk | cached
  · change some v.addr = some pa at walk
    cases walk
    simp [priv, ok]
  · cases cached

private theorem bounds : CopyBounds priv caller dst := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have distinct : ∀ j < 4, ∀ i < j, ∀ d, dst.resolve i = some d → dst.resolve j ≠ some d :=
    by decide +kernel
  exact fun i j d lt hj => distinct j hj i lt d

private def handler (p : Platform) (w : LinkedBlock.State p) : LinkedBlock.State p :=
  let a := Arch.X86.syscall caller
  { w with memory := short.ram, cpus := fun j =>
      { w.cpus j with arch := { a with isa := a.isa.setReg .q .rax 2 }, tlb := fun _ => none } }

-- A single byte has completed at the busy boundary. SYSRET reports
-- both completed sends, with the third copied byte still readable.
example {p : Platform} (s : Memory.State p .sc) (start : s.memory = ram)
    (z : DMA.State p (ports.registerBank true).spec) (same : z.memory = short.ram)
    (empty : z.bus 1 = []) (w : LinkedBlock.State p) (cfg : Arch.X86.Config) :
    UserCopy.Recovery site.pc site.target 10 ∧
    PostedRetry.check ports 0 1 dst short first = some [8, 9] ∧
    (∃ t, PostedRetry.Drained ports 0 1 z attempts t ∧ t.memory = short.ram) ∧
    ∃ u, (SyscallEntry.returnMachine p space cfg 0).step
        (handler p w) (.vis (.syscallReturn 0)) u ∧
      ((u.cpus 0).arch.isa.regs.get .rax).toNat = 2 ∧
      prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch 3 = some [7, 8, 9] ∧
      prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch
        ((u.cpus 0).arch.isa.regs.get .rax).toNat = some [7, 8] := by
  have verified : UserCopy.Verified site s.memory := by
    rw [start]
    exact UserCopy.verified (by rfl) (by decide +kernel) (by decide)
  have alias : CopyOut.Alias dst.table dst.permit dst.cache dst.base dst short.done := by
    refine ⟨by decide +kernel, fun j _ b hit => ⟨?_, rfl⟩⟩
    simpa [UserCopy.Window.resolve, UserCopy.Window.va, dst, guard] using hit
  obtain ⟨_, recover, _, _, _, cuts, t, drained, _, _, mem, _, leave⟩ :=
    PostedRetryReturn.execute ports 0 1 (by decide +kernel) s verified separate bounds
      (by unfold UserCopy.Protected; decide +kernel) (by unfold UserCopy.Protected; decide +kernel)
      dst attempts [9] (by rw [start]; exact alias) (by rw [start]; decide +kernel) z
      (by rw [start]; exact same) empty
  rw [start] at recover cuts mem leave
  have saved : Saved caller ((handler p w).cpus 0).arch := by
    intro r h
    cases r <;> first | rfl | contradiction
  have maps : TranslatedBlock.Maps space.kernel cold 80 80 3 := by
    unfold TranslatedBlock.Maps
    decide +kernel
  have bytes : (Image.fetch short.ram 80 3).map UInt8.toBitVec =
      Solver.Isa.Syscall.Direction.leave.bytes := by decide +kernel
  have back : TranslatedBlock.Maps space.user (space.restrict cold) 3 3 1 := by
    unfold TranslatedBlock.Maps
    decide +kernel
  have sce : (((handler p w).cpus 0).arch.read .efer)[0] = true := by
    change (1#64)[0] = true
    simp
  obtain ⟨u, step, _, _, amount, full, read⟩ :=
    leave cfg (handler p w) mem.symm saved rfl rfl rfl sce (by decide +kernel)
      80 3 maps bytes back separate (fun _ _ => rfl)
  exact ⟨recover _ (by decide +kernel), (cuts first [send 8] rfl).2.1,
    ⟨t, drained, mem⟩, u, step, amount, full, read⟩

end PostedRetryReturnTest
