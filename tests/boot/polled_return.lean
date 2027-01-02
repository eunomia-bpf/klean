import Solver.EndToEnd.PolledRoundtrip

namespace PolledReturnTest
open Solver.Core Solver.Machine Solver.Machine.Privilege Solver.EndToEnd Solver.EndToEnd.WritePath

-- A three-byte request faults at the first supervisor address.
private def space : Privilege.Space := ⟨fun v => some v.addr, fun v => decide (v.addr < 9)⟩
private def priv : Region := fun a => !space.permitted ⟨a⟩
private def cold : Tlb := fun _ => none
private def dst : UserCopy.Window := ⟨60, space.kernel, cold, fun _ _ => true⟩
private def caller : Arch.X86.State :=
  ⟨{ regs := (({} : _root_.X86.Regs).set .rsi 7).set .rdx 3, rip := 1 }, .user,
    fun _ => 0, (fun | .efer => 1 | .lstar => 80 | _ => 0), 0, false, []⟩

private def site : UserCopy.Site := ⟨16, 16, 32, 32, 5, 44, 1, 0, 0⟩
private def ram : PhysicalMemory := fun a =>
  if a = 16 then 0xf3 else if a = 17 then 0xa4
  else if 32 ≤ a ∧ a < 44 then
    [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0][a.toNat - 32]?.getD 0
  else if a = 80 then 0x48 else if a = 81 then 0x0f else if a = 82 then 7
  else a.toUInt8

private def base : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
private def initial : Memory.State base .sc where
  cpus := fun _ => ⟨(), (), (), ()⟩
  memory := ram
  memorySys := Memory.empty ram (fun _ _ => false)
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

private def short := UserCopy.run (request space cold caller dst) ram (count caller)
private def handler (n : Nat) : LinkedBlock.State base where
  cpus := fun _ =>
    let a := Arch.X86.syscall caller
    ⟨{ a with isa := a.isa.setReg .q .rax (BitVec.ofNat 64 n) }, [], fun _ => none, ()⟩
  memory := short.ram
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

private theorem separate : Separate space cold priv := by
  intro v pa ok hit
  rcases hit with walk | cached
  · change some v.addr = some pa at walk
    cases walk
    simp [priv, ok]
  · cases cached

private theorem bounds : CopyBounds priv caller dst := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have distinct : ∀ j < 3, ∀ i < j, ∀ d, dst.resolve i = some d → dst.resolve j ≠ some d :=
    by decide +kernel
  exact fun i j d lt hj => distinct j hj i lt d

private def Returns (c : PolledOutput.Config) (d : DeviceId) (tr : Trace) (sent : List UInt8) : Prop :=
  ∀ (cfg : Arch.X86.Config) (z : DMA.State base c.bank.spec),
    z.memory = short.ram → z.bus d = [] →
    UserCopy.Recovery site.pc site.target 9 ∧
    (∃ t, Steps (DMA.machine base c.bank.spec) z tr t ∧
      t.bus d = [] ∧ t.memory = short.ram ∧
      t.devices d = sent.foldl (PolledOutput.applyByte c) (z.devices d)) ∧
    ∃ u, (SyscallEntry.returnMachine base space cfg 0).step
        (handler sent.length) (.vis (.syscallReturn 0)) u ∧
      ((u.cpus 0).arch.isa.regs.get .rax).toNat = sent.length ∧
      prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch 2 = some [7, 8] ∧
      prefixBytes space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch
        ((u.cpus 0).arch.isa.regs.get .rax).toNat = some sent

private theorem check {c : PolledOutput.Config} {d : DeviceId} {tr : Trace} {sent : List UInt8}
    (vs : List UInt8) (valid : c.valid = true)
    (accepted : PolledCopy.replay c 0 d dst short tr = some vs)
    (seen : PolledOutput.observe c 0 d tr = sent) : Returns c d tr sent := by
  subst sent
  intro cfg z same empty
  let w := handler (PolledOutput.observe c 0 d tr).length
  have verified : UserCopy.Verified site initial.memory :=
    UserCopy.verified (by rfl) (by decide +kernel) (by decide)
  have alias : CopyOut.Alias dst.table dst.permit dst.cache dst.base dst short.done := by
    refine ⟨by decide +kernel, fun j _ b hit => ⟨?_, rfl⟩⟩
    simpa [UserCopy.Window.resolve, UserCopy.Window.va, dst, guard] using hit
  obtain ⟨_, recover, _, _, rest, before, _, t, run, drained, mem, bank, leave⟩ :=
    PolledReturn.execute initial 0 verified separate bounds
      (by unfold UserCopy.Protected; decide +kernel) (by unfold UserCopy.Protected; decide +kernel)
      c d valid dst tr vs alias accepted z same empty
  have saved : Saved caller (w.cpus 0).arch := by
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
  have sce : ((w.cpus 0).arch.read .efer)[0] = true := by
    change (1#64)[0] = true
    simp
  obtain ⟨u, step, _, _, amount, full, read⟩ :=
    leave cfg w mem.symm saved rfl rfl rfl sce (by decide +kernel)
      80 3 maps bytes back separate (fun _ _ => rfl)
  exact ⟨recover _ (by decide +kernel), ⟨t, run, drained, mem, bank⟩, u, step, amount,
    full.trans (before.symm.trans (by decide +kernel)), read⟩

private def ports : PolledOutput.Config := ⟨.pio 5 6, 2⟩
private def partialTrace : Trace :=
  [.vis (.portIn 0 6 1 2), .vis (.portOut 0 5 1 7), .vis (.portIn 0 6 1 0)]

-- Three requested, two copied, one accepted. The handler reports only
-- the sent byte, although the caller can still read the unsent byte.
example : Returns ports 0 partialTrace [7] :=
  check [2, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- A busy poll alone cannot account for either copied byte.
example : Returns ports 0 [.vis (.portIn 0 6 1 0)] [] :=
  check [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def mapped : PolledOutput.Config := ⟨.mmio 10 11, 4⟩
private def ready : Label := .vis (.mmioRead 0 1 11 1 4)
private def allBytes : Trace :=
  [ready, .vis (.mmioWrite 0 1 10 1 7), ready, .vis (.mmioWrite 0 1 10 1 8)]

-- Exhausting the copied prefix precludes even one additional poll.
example : Returns mapped 1 allBytes [7, 8] :=
  check [4, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : PolledCopy.replay mapped 0 1 dst short (allBytes ++ [ready]) = none ∧
    PolledCopy.replay mapped 0 1 dst short (allBytes ++ [ready, .vis (.mmioWrite 0 1 10 1 62)]) =
      none := by decide +kernel

end PolledReturnTest
