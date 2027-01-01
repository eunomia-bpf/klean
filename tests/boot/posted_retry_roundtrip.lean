import Solver.EndToEnd.PostedRetryRoundtrip

namespace PostedRetryRoundtripTest
open Solver.Core Solver.Machine Solver.Machine.Privilege Solver.EndToEnd Solver.EndToEnd.WritePath

-- A two-byte SYSCALL at 1, a short jump at LSTAR and SYSRETQ at 80.
-- Only three bytes of the four-byte buffer at 7 are accessible to the caller.
private def p : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
private def space : Privilege.Space := ⟨fun v => some v.addr, fun v => decide (v.addr < 10)⟩
private def priv : Region := fun a => !space.permitted ⟨a⟩
private def cold : Tlb := fun _ => none
private def dst : UserCopy.Window := ⟨60, space.kernel, cold, fun _ _ => true⟩
private def caller : Arch.X86.State :=
  ⟨{ regs := (({} : _root_.X86.Regs).set .rsi 7).set .rdx 4, rip := 1 }, .user,
    fun _ => 0, (fun | .efer => 1 | .lstar => 78 | _ => 0), 0, false, []⟩
private def stub : Solver.Binary.Chunks := [[0x0f, 5]]
private def site : UserCopy.Site := ⟨16, 16, 32, 32, 5, 44, 1, 0, 0⟩
private def ram : PhysicalMemory := fun a =>
  if a = 1 then 0x0f else if a = 2 then 5
  else if a = 16 then 0xf3 else if a = 17 then 0xa4
  else if 32 ≤ a ∧ a < 44 then
    [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0][a.toNat - 32]?.getD 0
  else if a = 78 then 0xeb else if a = 79 then 0
  else if a = 80 then 0x48 else if a = 81 then 0x0f else if a = 82 then 7
  else a.toUInt8

private def start : LinkedBlock.State p where
  cpus := fun _ => ⟨caller, [[0xeb, 0]], fun _ => none, ()⟩
  memory := ram
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

private def initial : Memory.State p .sc where
  cpus := fun _ => ⟨(), (), (), ()⟩
  memory := ram
  memorySys := Memory.empty ram (fun _ _ => false)
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

private def short := UserCopy.run (request space cold caller dst) ram (count caller)
private def handler : LinkedBlock.State p :=
  let a := Arch.X86.syscall caller
  { start with memory := short.ram, cpus := fun _ =>
      ⟨{ a with isa := (a.isa.setRip 80).setReg .q .rax 2 }, [], fun _ => none, ()⟩ }

private theorem entry : Entry space start 0 caller stub [] 78 := by
  have lifted : Solver.Binary.lift (Solver.Binary.layout 1 stub) =
      some (Solver.Binary.chain 1 (Solver.Binary.Stub.entry [])) := by decide +kernel
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, by decide +kernel,
    by unfold TranslatedBlock.Maps; decide +kernel, by decide +kernel⟩
  · change Solver.Binary.summarize 1 stub = _
    rw [Solver.Binary.summarize, lifted]
    rfl
  · intro x hx
    change x ∈ [⟨1, [0x0f, 5]⟩] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨1, by unfold TranslatedBlock.Maps; decide +kernel, by decide +kernel⟩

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

private def dev : PolledOutput.Config := ⟨.mmio 13 14, 2⟩
private def send (b : UInt64) : List Trace :=
  [[.vis (.mmioRead 0 1 14 1 2)], [.vis (.mmioWrite 0 1 13 1 b)], [.tau]]
private def busy : List Trace := [[.vis (.mmioRead 0 1 14 1 0)]]
private def attempts := [send 7, busy, send 8]

-- A busy poll leaves the second byte outstanding. A repeated byte or
-- a completion carried into another attempt invalidates the capture.
example : short.done = 3 ∧ short.fault = some 10 ∧
    PostedRetry.check dev 0 1 dst short [send 7, busy, send 7] = none ∧
    PostedRetry.check dev 0 1 dst short [send 7, busy, (send 8).take 2, [[.tau]]] = none := by
  decide +kernel

example (cfg : Arch.X86.Config) (z : DMA.State p (dev.registerBank true).spec)
    (same : z.memory = short.ram) (empty : z.bus 1 = []) :
    Entered space start 0 caller stub [] initial dst ∧
    UserCopy.Recovery site.pc site.target 10 ∧
    (∃ f, PostedRetry.Drained dev 0 1 z attempts f ∧ f.memory = short.ram) ∧
    PostedRetry.check dev 0 1 dst short [send 7, busy] = some [8, 9] ∧
    ∃ u, (SyscallEntry.returnMachine p space cfg 0).step handler (.vis (.syscallReturn 0)) u ∧
      ((u.cpus 0).arch.isa.regs.get .rax).toNat = 2 ∧
      prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch 3 = some [7, 8, 9] ∧
      (prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch 1).map
        (List.drop 1) = some [] ∧
      (prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch 2).map
        (List.drop 1) = some [8] := by
  have verified : UserCopy.Verified site ram :=
    UserCopy.verified (by rfl) (by decide +kernel) (by decide)
  have alias : CopyOut.Alias dst.table dst.permit dst.cache dst.base dst short.done := by
    refine ⟨by decide +kernel, fun j _ b hit => ⟨?_, rfl⟩⟩
    simpa [UserCopy.Window.resolve, UserCopy.Window.va, dst, guard] using hit
  have saved : Saved caller (handler.cpus 0).arch := by
    intro r h
    cases r <;> first | rfl | contradiction
  obtain ⟨entered, _, recover, _, _, _, f, u, drained, _, _, mem, _, ret, _, _, _,
      amount, full, _, cuts⟩ :=
    PostedRetryRoundtrip.execute entry initial rfl verified separate dst dst dev 1
      (by decide +kernel) attempts [9] z empty cfg handler 80 3 bounds
      (by unfold UserCopy.Protected; decide +kernel)
      (by unfold UserCopy.Protected; decide +kernel) alias (by decide +kernel)
      same rfl saved (by decide +kernel) rfl rfl rfl (by decide +kernel)
      (by unfold TranslatedBlock.Maps; decide +kernel) (by decide +kernel)
      (by unfold TranslatedBlock.Maps; decide +kernel) separate (fun _ _ => rfl)
  obtain ⟨remaining, _, stalled⟩ := cuts [send 7] busy [send 8] rfl
  exact ⟨entered, recover _ (by decide +kernel), ⟨f, drained, mem⟩, remaining,
    u, ret, amount, full, stalled, (cuts [send 7, busy] (send 8) [] rfl).2.2⟩

end PostedRetryRoundtripTest
