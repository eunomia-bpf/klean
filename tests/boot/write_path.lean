import Solver.EndToEnd.WritePath
import Solver.EndToEnd.PostedRoundtrip
import Solver.EndToEnd.LinkedWrite

namespace WritePathCheck
open Solver.Core Solver.Machine Solver.Machine.Privilege Solver.EndToEnd Solver.EndToEnd.WritePath
open Solver.EndToEnd.TranslatedPort (Live Sink Calls cache output)

def data : List UInt8 := [104, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 10]

-- The user buffer crosses a page boundary between two nonadjacent frames.
def pages : PageTable := fun v =>
  if v.addr < 0x1000 then some (v.addr - 0x700)
  else if v.addr < 0x2000 then some (v.addr - 0xb00)
  else some (v.addr - 0x1900)

-- The seven bytes immediately before the buffer hold the user stub.
def space : Privilege.Space := ⟨pages, fun v => decide (0xff3 ≤ v.addr ∧ v.addr < 0x1006)⟩

-- The supervisor frame which receives the copy.
def priv : Region := fun a => decide (0x700 ≤ a ∧ a < 0x800)

def dst : UserCopy.Window := ⟨0x2000, pages, fun _ => none, fun _ _ => true⟩

def trap : Solver.Machine.Arch.X86.State :=
  ⟨{ regs := (({} : _root_.X86.Regs).set .rsi 0xffa).set .rdx 12 }, .user, fun _ => 0, fun _ => 0,
    0, false, []⟩

def memory : PhysicalMemory := fun a =>
  if a = 0x100 then 0xf3
  else if a = 0x101 then 0xa4
  else if a = 0x200 then 0xee
  else if 32 ≤ a ∧ a < 44 then
    [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0][a.toNat - 32]?.getD 0
  else if 0x8fa ≤ a ∧ a < 0x900 then data[a.toNat - 0x8fa]?.getD 0
  else if 0x500 ≤ a ∧ a < 0x506 then data[a.toNat - 0x500 + 6]?.getD 0
  else 0

def site : UserCopy.Site := ⟨16, 0x100, 32, 32, 5, 44, 1, 0, 0⟩

theorem separate : Separate space (fun _ => none) priv := by
  intro v pa ok hit
  simp only [space, decide_eq_true_eq] at ok
  obtain ⟨lo, hi⟩ := ok
  have walk : pages v = some pa := by
    rcases hit with h | h
    · exact h
    · cases h
  have lo' : 0xff3 ≤ v.addr.toNat := UInt64.le_iff_toNat_le.mp lo
  have hi' : v.addr.toNat < 0x1006 := UInt64.lt_iff_toNat_lt.mp hi
  have all : ∀ j < 19, ∀ b, pages ⟨(0xff3 + j).toUInt64⟩ = some b → priv b = false := by
    decide +kernel
  refine all (v.addr.toNat - 0xff3) (by omega) pa ?_
  rw [show 0xff3 + (v.addr.toNat - 0xff3) = v.addr.toNat by omega]
  simpa using walk

theorem buffers : Buffers space (fun _ => none) priv trap dst := by
  have len : count trap = 12 := by decide +kernel
  have owned : ∀ j < 12, ∀ d, dst.resolve j = some d → priv d = true := by decide +kernel
  have distinct : ∀ j < 12, ∀ i < j, ∀ d, dst.resolve i = some d → dst.resolve j ≠ some d := by
    decide +kernel
  have mapped : ∀ j < 12, ((userWindow space (fun _ => none) trap).resolve j).isSome ∧
      (dst.resolve j).isSome := by decide +kernel
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_, ?_⟩, ?_⟩
  · rw [len]; exact owned
  · intro i j d lt hj
    exact distinct j (len ▸ hj) i lt d
  · rw [len]; exact mapped

theorem checked : ∃ bs, Sent 0x7000 0x200 space (fun _ => none) memory trap dst bs :=
  sent (site := site) (UserCopy.verified (by rfl) (by decide +kernel) (by decide)) (by decide)
    (by decide +kernel) separate buffers (by unfold UserCopy.Protected; decide +kernel)
    (by unfold UserCopy.Protected; decide +kernel) (by unfold UserCopy.Protected; decide +kernel)

-- The bytes named by the trap registers are the ones sent.
example : ∀ bs, Sent 0x7000 0x200 space (fun _ => none) memory trap dst bs → bs = data := by
  intro bs sent
  exact Option.some.inj (sent.1.symm.trans
    (show buffer space (fun _ => none) memory trap = some data by decide +kernel))

-- A destination which user code can reach violates the handler obligations.
example : ¬ Buffers space (fun _ => none) priv trap { dst with base := 0xffa } := by
  intro b
  have := b.owned 0 (by decide +kernel) 0x8fa (by decide +kernel)
  revert this
  decide +kernel

#guard buffer space (fun _ => none) memory trap == some data

-- A return with a warm hit on each side of the page boundary and one
-- unrelated supervisor fill. SYSRETQ is fetched at VA 0x2100, PA 0x800.
private def warm : Tlb :=
  ([⟨0xfff⟩, ⟨0x1000⟩, ⟨0x2000⟩] : List CpuVA).foldl
    (fun c v => (MMU.translate space.kernel c v).2) (fun _ => none)

private def caller : Arch.X86.State :=
  { trap with isa := trap.isa.setRip 0xff8
              msrFile := fun | .efer => 1 | .lstar => 0x2100 | _ => 0 }

private def base : Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

private def stub : Solver.Binary.Chunks := [[0xba, 12, 0, 0, 0], [0x0f, 5]]

private def handler : LinkedBlock.State base where
  cpus := fun _ => ⟨Arch.X86.syscall caller, [], fun a => warm ⟨a⟩, ()⟩
  memory := fun a =>
    if 0x8f3 ≤ a ∧ a < 0x8fa then
      stub.flatten[a.toNat - 0x8f3]?.getD 0
    else if a = 0x7fe then 0xeb
    else if a = 0x800 then 0x48 else if a = 0x801 then 0x0f else if a = 0x802 then 7 else memory a
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

example (cfg : Arch.X86.Config) :
    ∃ u, (SyscallEntry.returnMachine base space cfg 0).step handler (.vis (.syscallReturn 0)) u ∧
      buffer space (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch = some data := by
  have mapping : SameBufferMapping space (fun _ => none) (TranslatedBlock.tlb handler 0) caller :=
    SameBufferMapping.fills space _ caller [⟨0xfff⟩, ⟨0x1000⟩, ⟨0x2000⟩]
  have saved : Saved caller (handler.cpus 0).arch := fun _ _ => rfl
  let u := replaceCpu handler 0 { handler.cpus 0 with arch := Arch.X86.sysret (handler.cpus 0).arch }
  have step : (SyscallEntry.returnMachine base space cfg 0).step handler (.vis (.syscallReturn 0)) u :=
    ⟨rfl, ⟨_, rfl⟩, 0, _, ⟨.sysret, ⟨rfl, rfl⟩, ⟨rfl, rfl, by decide +kernel⟩, rfl⟩, rfl⟩
  refine ⟨u, step, (returned_buffer step saved mapping).trans ?_⟩
  decide +kernel

-- A stale hit can point to another public byte. Separation alone does
-- not preserve the caller's buffer, even when RAM is unchanged.
private def stale : Tlb := fun v => if v.addr = 0x1000 then some 0x501 else none

example : Separate space stale priv := by
  intro v pa ok hit
  rcases hit with walk | cached
  · exact separate v pa ok (.inl walk)
  · unfold stale at cached
    split at cached
    · cases cached
      decide +kernel
    · cases cached

example : ¬ SameBufferMapping space (fun _ => none) stale trap := by
  intro mapping
  have same := mapping.read memory
  revert same
  decide +kernel

-- Deny the first byte of the second page. The following byte still maps,
-- and its translation changes before return.
private def hole : Privilege.Space :=
  { space with permitted := fun v => space.permitted v && v.addr != 0x1000 }

private def initial : Memory.State base .sc where
  cpus := fun _ => ⟨(), (), (), ()⟩
  memory := handler.memory
  memorySys := Memory.empty handler.memory (fun _ _ => false)
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

private def short : UserCopy.Result :=
  UserCopy.run (request hole (fun _ => none) caller dst) initial.memory (count caller)

private def exitState : LinkedBlock.State base :=
  { handler with
    memory := short.ram
    cpus := fun i => { handler.cpus i with tlb := fun a => if a = 0x1001 then some 0x502 else none } }

example : (short.done, short.fault, short.ram 0x705, short.ram 0x706) =
    (6, some 0x1000, 32, 0) := by decide +kernel

example : ¬ SameBufferMapping hole (fun _ => none) (TranslatedBlock.tlb exitState 0) caller := by
  intro h
  have bad := h 7 (by decide +kernel)
  revert bad
  decide +kernel

private theorem holeSeparate : Separate hole (fun _ => none) priv :=
  fun v pa ok => separate v pa (Bool.and_eq_true_iff.mp ok).1

private theorem shortBounds : CopyBounds priv caller dst :=
  ⟨buffers.srcFit, buffers.dstFit, buffers.owned, buffers.distinct⟩

private theorem shortVerified : UserCopy.Verified site initial.memory :=
  UserCopy.verified (by rfl) (by decide +kernel) (by decide)

example (cfg : Arch.X86.Config) :
    UserCopy.Recovery site.pc site.target 0x1000 ∧
    (∃ tr, Steps (Memory.semantics base .sc) initial tr { initial with memory := short.ram } ∧
      tr.length = 12) ∧
    ∃ u, (SyscallEntry.returnMachine base hole cfg 0).step exitState (.vis (.syscallReturn 0)) u ∧
      prefixBytes hole (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch 6 = some (data.take 6) := by
  obtain ⟨_, _, recover, tr, bs, path, len, read, _, returned⟩ :=
    copy_return (p := base) initial 0 shortVerified holeSeparate shortBounds
      (by unfold UserCopy.Protected; decide +kernel)
      (by unfold UserCopy.Protected; decide +kernel)
  have saved : Saved caller (exitState.cpus 0).arch := fun _ _ => rfl
  let u := replaceCpu exitState 0
    { exitState.cpus 0 with arch := Arch.X86.sysret (exitState.cpus 0).arch }
  have step : (SyscallEntry.returnMachine base hole cfg 0).step exitState (.vis (.syscallReturn 0)) u :=
    ⟨rfl, ⟨_, rfl⟩, 0, _, ⟨.sysret, ⟨rfl, rfl⟩, ⟨rfl, rfl, by decide +kernel⟩, rfl⟩, rfl⟩
  have mapping : SamePrefixMapping hole (fun _ => none) (TranslatedBlock.tlb exitState 0) caller 6 := by
    unfold SamePrefixMapping
    decide +kernel
  refine ⟨recover _ (by decide +kernel), ⟨tr, path, len.trans (by decide +kernel)⟩, u, step, ?_⟩
  exact (returned rfl saved step mapping).trans (read.symm.trans (by decide +kernel))

-- A changed hit on the last completed byte changes the prefix itself.
private def inside : Tlb := fun v => if v.addr = 0xfff then some 0x500 else none

example : ¬ SamePrefixMapping hole (fun _ => none) inside caller short.done := by
  intro h
  have same := h.read initial.memory
  revert same
  decide +kernel

-- The copy faults after six bytes, but the sender stops after completing
-- two writes. Split both completions across capture boundaries.
private def ports : PolledOutput.Config := ⟨.pio 5 6, 2⟩
private def ready : Label := .vis (.portIn 0 6 1 2)
private def pending : List Trace :=
  [[ready, .vis (.portOut 0 5 1 104)], [.tau, ready], [.vis (.portOut 0 5 1 101)]]
private def chunks := pending ++ [[.tau]]

example : PostedCopy.check ports 0 0 dst short pending = none := by decide +kernel

private def reported : LinkedBlock.State base :=
  { exitState with cpus := fun i =>
    let c := exitState.cpus i
    { c with arch := { c.arch with isa := { c.arch.isa with regs := c.arch.isa.regs.set .rax 2 } } } }

-- MOV EDX, 12 replaces an initial zero count before SYSCALL. A short
-- jump at LSTAR (VA 0x20fe) ends at the return site (VA 0x2100).
private def moves : List Solver.Binary.Stub.Move := [⟨.d, .rdx, .imm 12, 5⟩]
private def before : Arch.X86.State :=
  { caller with isa := { caller.isa with rip := 0xff3, regs := caller.isa.regs.set .rdx 0 }
                msrFile := fun | .lstar => 0x20fe | r => caller.msrFile r }

private def entry : LinkedBlock.State base :=
  { handler with cpus := fun _ => ⟨before, [[0xeb, 0]], fun _ => none, ()⟩ }

private theorem boundFor (view : Privilege.Space) (which : view = hole ∨ view = space) :
    SyscallEntry.BoundText view (TranslatedBlock.tlb entry 0)
    entry.memory (Solver.Binary.layout 0xff3 stub) := by
  intro x hx
  change x ∈ [⟨0xff3, [0xba, 12, 0, 0, 0]⟩, ⟨0xff8, [0x0f, 5]⟩] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases which with rfl | rfl <;> rcases hx with rfl | rfl
  all_goals first
    | exact ⟨0x8f3, by unfold TranslatedBlock.Maps; decide +kernel, by decide +kernel⟩
    | exact ⟨0x8f8, by unfold TranslatedBlock.Maps; decide +kernel, by decide +kernel⟩

private theorem bound : SyscallEntry.BoundText hole (TranslatedBlock.tlb entry 0)
    entry.memory (Solver.Binary.layout 0xff3 stub) := boundFor hole (.inl rfl)

private theorem lifted : Solver.Binary.lift (Solver.Binary.layout 0xff3 stub) =
    some (Solver.Binary.chain 0xff3 (Solver.Binary.Stub.entry moves)) := by decide +kernel

private theorem decoded : Solver.Binary.summarize 0xff3 stub = some (.entry moves) := by
  rw [Solver.Binary.summarize, lifted]
  rfl

-- Fetch and execute MOV before the trap. Replay it on the translated
-- machine and read the full payload through the preserved frame.
example : ∃ t, Steps (UserSegment.machine base space 0 (Solver.Binary.layout 0xff3 stub))
    entry [.tau] t ∧
    buffer space (TranslatedBlock.tlb t 0) t.memory (t.cpus 0).arch = some data := by
  have pure : ∀ m ∈ moves, ∀ ea, m.action ≠ .store ea := by
    intro m hm ea h
    cases List.mem_singleton.mp hm
    cases h
  obtain ⟨t, path, arch, ram⟩ := UserSegment.shuffle (p := base) (space := space) (i := 0)
    (sealed := fun _ => false) (s := entry) (a := before) lifted moves
    (List.Subset.refl _) rfl rfl (boundFor space (.inr rfl)) pure
  refine ⟨t, path, ?_⟩
  rw [arch, ram, (UserSegment.replay path).1]
  decide +kernel

-- A successful call cannot hide the missing translation on page two.
example : ¬ FullWrite.Call hole (fun _ => none) entry.memory
    (Solver.Binary.Stub.shuffle moves before) 0 0 data := by
  intro call
  have hit := call.readable.2 6 (by decide +kernel)
  revert hit
  decide +kernel

private theorem alias : CopyOut.Alias dst.table dst.permit dst.cache dst.base dst short.done := by
  refine ⟨by decide +kernel, fun j _ b hit => ⟨?_, rfl⟩⟩
  simpa [UserCopy.Window.resolve, UserCopy.Window.va, dst, guard] using hit

private theorem saved : Saved (Solver.Binary.Stub.shuffle moves before) (reported.cpus 0).arch := by
  intro r h
  cases r <;> first | rfl | contradiction

private theorem isolated : Separate hole (TranslatedBlock.tlb reported 0) priv := by
  intro v pa ok hit
  rcases hit with walk | cached
  · exact holeSeparate v pa ok (.inl walk)
  change (if v.addr = 0x1001 then some 0x502 else none) = some pa at cached
  split at cached
  · cases cached; decide +kernel
  · cases cached

example (cfg : Arch.X86.Config) (z : DMA.State base (ports.registerBank true).spec)
    (same : z.memory = short.ram) (empty : z.bus 0 = []) :
    (∃ t h, Steps (SyscallEntry.stubMachine base hole (TranslatedBlock.tlb entry 0)
        (Solver.Binary.layout 0xff3 stub)) entry [.tau, .vis (.syscallEnter 0 0)] t ∧
      count (t.cpus 0).arch = 12 ∧
      Steps (TranslatedBlock.machine base hole.kernel 0) t [.tau] h ∧ h.memory = initial.memory) ∧
    UserCopy.Recovery site.pc site.target 0x1000 ∧
    (∃ t, Steps (DMA.machine base (ports.registerBank true).spec) z chunks.flatten t ∧
      t.bus 0 = [] ∧ t.memory = short.ram ∧
      t.devices 0 = (data.take 2).foldl (PolledOutput.applyByte ports) (z.devices 0)) ∧
    ∃ u, (SyscallEntry.returnMachine base hole cfg 0).step reported (.vis (.syscallReturn 0)) u ∧
      u.memory = short.ram ∧ (u.cpus 0).arch.isa.rip = 0xffa ∧
      ((u.cpus 0).arch.isa.regs.get .rax).toNat = 2 ∧
      prefixBytes hole (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch
        ((u.cpus 0).arch.isa.regs.get .rax).toNat = some (data.take 2) := by
  obtain ⟨t, h, steps, _, _, _, amount, run, _, shared, _, recover, _, _, _,
      f, u, dma, drained, ram, bank, step, resumed, _, pc, result, read⟩ :=
    PostedRoundtrip.execute (s := entry) (i := 0) (a := before) (entry := 0x7fe)
      rfl rfl rfl rfl decoded bound rfl (by decide +kernel)
      (by unfold TranslatedBlock.Maps; decide +kernel) (by decide +kernel)
      initial rfl shortVerified holeSeparate dst dst ports 0 (by decide +kernel)
      chunks [108, 108, 111, 32] z empty cfg reported 0x800 0x8fa
      ⟨shortBounds.srcFit, shortBounds.dstFit, shortBounds.owned, shortBounds.distinct⟩
      (by unfold UserCopy.Protected; decide +kernel)
      (by unfold UserCopy.Protected; decide +kernel) alias (by decide +kernel)
      same rfl saved (by decide +kernel) rfl rfl rfl (by decide +kernel)
      (by unfold TranslatedBlock.Maps; decide +kernel) (by decide +kernel)
      (by unfold TranslatedBlock.Maps; decide +kernel) isolated
      (by unfold SamePrefixMapping; decide +kernel)
  exact ⟨⟨t, h, steps, amount, run, shared⟩, recover _ (by decide +kernel),
    ⟨f, dma, drained, ram, bank⟩, u, step, resumed.trans ram, pc, result, read⟩

-- Three synchronous polls yield two writes. The last poll is busy,
-- leaving four copied bytes visible beyond the count returned in RAX.
private def synchronous : Trace :=
  [ready, .vis (.portOut 0 5 1 104), ready, .vis (.portOut 0 5 1 101), .vis (.portIn 0 6 1 0)]

example : PolledCopy.replay ports 0 0 dst short (synchronous ++ [ready]) = none := by
  decide +kernel

example (cfg : Arch.X86.Config) (z : DMA.State base ports.bank.spec)
    (same : z.memory = short.ram) (empty : z.bus 0 = []) :
    Entered hole entry 0 before stub moves initial dst ∧
    UserCopy.Recovery site.pc site.target 0x1000 ∧
    (∃ f, Steps (DMA.machine base ports.bank.spec) z synchronous f ∧
      f.bus 0 = [] ∧ f.memory = short.ram ∧
      f.devices 0 = (data.take 2).foldl (PolledOutput.applyByte ports) (z.devices 0)) ∧
    ∃ u, (SyscallEntry.returnMachine base hole cfg 0).step reported (.vis (.syscallReturn 0)) u ∧
      u.memory = short.ram ∧ (u.cpus 0).arch.isa.rip = 0xffa ∧
      ((u.cpus 0).arch.isa.regs.get .rax).toNat = 2 ∧
      prefixBytes hole (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch 6 = some (data.take 6) ∧
      prefixBytes hole (TranslatedBlock.tlb u 0) u.memory (u.cpus 0).arch
        ((u.cpus 0).arch.isa.regs.get .rax).toNat = some (data.take 2) := by
  have start : Entry hole entry 0 before stub moves 0x7fe :=
    ⟨rfl, rfl, rfl, rfl, decoded, bound, rfl, by decide +kernel,
      by unfold TranslatedBlock.Maps; decide +kernel, by decide +kernel⟩
  obtain ⟨entered, _, recover, _, _, rest, read, _, f, u, dma, drained, ram, bank,
      step, resumed, _, pc, result, full, visible⟩ :=
    PolledRoundtrip.execute start initial rfl shortVerified holeSeparate dst dst ports 0
      (by decide +kernel) synchronous [2, 2, 0] z empty cfg reported 0x800 0x8fa
      ⟨shortBounds.srcFit, shortBounds.dstFit, shortBounds.owned, shortBounds.distinct⟩
      (by unfold UserCopy.Protected; decide +kernel)
      (by unfold UserCopy.Protected; decide +kernel) alias (by decide +kernel)
      same rfl saved (by decide +kernel) rfl rfl rfl (by decide +kernel)
      (by unfold TranslatedBlock.Maps; decide +kernel) (by decide +kernel)
      (by unfold TranslatedBlock.Maps; decide +kernel) isolated
      (by unfold SamePrefixMapping; decide +kernel)
  exact ⟨entered, recover _ (by decide +kernel), ⟨f, dma, drained, ram, bank⟩,
    u, step, resumed.trans ram, pc, result, full.trans (read.symm.trans (by decide +kernel)), visible⟩

-- Identity-mapped user data crosses a page boundary. Fetch the stub
-- from a biased file mapping and the two supervisor sites from RAM.
private def layout : FullWrite.Layout := ⟨0x2000, 0x700, 0x900, 0x820, 0x2000, 0x2100⟩
private def output : LinkedWrite.Fragment := ⟨0xff3 - 0x800, stub⟩
private def lib : Solver.Binary.Artifact.File := ⟨7, .leaf 0x050f0000000cba⟩
private def text : Solver.Binary.Artifact.Mapping := ⟨0, 7, output.pc, 7, false⟩
private def image : Image.Image := ⟨0, []⟩
-- The copy instruction and its recovery record sit in supervisor frames.
private def dispatchSite : UserCopy.Site := ⟨0x880, 0x880, 0x890, 0x890, 5, 0x89c, 1, 0, 0⟩
private def ram : PhysicalMemory := fun a =>
  if a = 0xfee then 0xb8
  else if a = 0x880 then 0xf3
  else if a = 0x881 then 0xa4
  else if 0x890 ≤ a ∧ a < 0x89c then
    [240, 255, 255, 255, 8, 0, 0, 0, 5, 0, 0, 0][a.toNat - 0x890]?.getD 0
  else if 0x700 ≤ a ∧ a < 0x704 then [0xf3, 0x0f, 0x1e, 0xfa][a.toNat - 0x700]?.getD 0
  else if 0xffa ≤ a ∧ a < 0x1006 then data[a.toNat - 0xffa]?.getD 0
  else handler.memory a

private theorem installed : LinkedWrite.installedText layout image lib text 0x800 output := by
  unfold LinkedWrite.installedText LinkedWrite.installedCuts TranslatedBlock.Maps
  decide +kernel

-- A kernel load covering even the last syscall byte invalidates the binding.
example : ¬ LinkedWrite.installedText layout ⟨0, [⟨0xff9, ByteArray.empty, 1, false, true⟩]⟩
    lib text 0x800 output := by
  intro h
  have bad := ((h ⟨0xff8, [0x0f, 5]⟩ (.tail _ (.head _))).2 1 (by decide)).1
  revert bad
  decide +kernel

-- Scratch must not overwrite the return instruction.
example : ¬ FullWrite.Layout.Valid { layout with scratch := 0x800 } site 12 0xffa := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, safe, _, _, _, _⟩
  exact safe 0 (by decide) 0 (by decide) (by decide +kernel)

private def schedule : List UInt8 := [0, 2, 0] ++ List.replicate 12 2

example : PolledOutput.observe ports 0 0
    (PolledOutput.trace ports 0 0 (List.replicate 11 2) data) ≠ data := by decide +kernel

-- MOV EAX, 0 leads into the checked count setup. The bus may be nonempty.
private def prefixCuts : List Solver.Binary.Slice := [⟨0xfee, [0xb8, 0, 0, 0, 0]⟩]
private def seed : LinkedBlock.State base :=
  { entry with cpus := fun i => { entry.cpus i with arch :=
      { before with isa := { caller.isa with rip := 0xfee } } } }
private def loaded := Image.load image (LinkedWrite.provider lib text 0x800 ram)
private def wrapper := FullWrite.launch seed 0 layout loaded before.isa.mem
private def protect : Region := fun a =>
  layout.priv a || decide (0xfee ≤ a.toNat ∧ a.toNat < 0xffa)
private def start :=
  (UserSegment.follow layout.space protect 0 prefixCuts wrapper).get (by decide +kernel)

example : UserSegment.follow layout.space protect 0
    [⟨0xfef, [0xb8, 0, 0, 0, 0]⟩] wrapper = none := by rfl

example (cfg : Arch.X86.Config) (z : DMA.State base ports.bank.spec) :
    let b := Solver.Binary.Stub.shuffle moves (start.cpus 0).arch
    let x : FullWrite.Context base ports :=
      ⟨0, 0, layout, start, initial, z, (Arch.X86.syscall b).isa.regs.set .rax 12, cfg⟩
    ∃ u, FullWrite.Completed x stub moves 0 0 data schedule u := by
  intro b x
  have resume := LinkedWrite.Fragment.resume_eq (f := output) (bias := 0x800) (a := x.arch) rfl
  have parsed : output.moves 0x800 = moves := by
    change (match Solver.Binary.summarize 0xff3 stub with
      | some (.entry ms) => ms | _ => []) = moves
    rw [decoded]
  rw [parsed] at resume
  suffices Steps (UserSegment.machine base layout.space 0 ([] ++ prefixCuts) protect)
      wrapper [.tau] start ∧ ∃ u, FullWrite.Completed x stub moves 0 0 data schedule u from this.2
  refine FullWrite.execute x (site := dispatchSite) (cuts := []) (route := prefixCuts)
    (seed := seed) (store := before.isa.mem) (image := loaded) (sealed := protect)
    (by decide +kernel) (by decide +kernel) decoded (.refl wrapper) ?_
    (UserCopy.verified (m := start.memory) (by decide +kernel) (by decide +kernel) (by decide))
    (fun pa h => by
      change (layout.priv pa || _) = true
      rw [show layout.priv pa = true from h, Bool.true_or])
    ?_ (LinkedWrite.bindText installed ram (keep := protect) (fun a lo hi => by
      have lo' : 0xff3 ≤ a.toNat := lo
      have hi' : a.toNat < 0xffa := hi
      simp only [protect, Bool.or_eq_true, decide_eq_true_eq]
      exact .inr ⟨by omega, hi'⟩)) rfl
    (by dsimp only [x, FullWrite.Context.space]; decide +kernel) ?_
    (by rw [resume]; decide +kernel) ?_ ?_ (fun _ => ?_)
  · exact (Option.some_get (by decide +kernel :
      (UserSegment.follow layout.space protect 0 prefixCuts wrapper).isSome = true)).symm
  · intro cut h
    obtain rfl : cut = ⟨0xfee, [0xb8, 0, 0, 0, 0]⟩ := List.mem_singleton.mp h
    refine ⟨0xfee, by
      dsimp only [x, FullWrite.Context.space]; unfold TranslatedBlock.Maps; decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · intro a z fd size effect
    change z.isa.stopped = false ∧
      (z.isa.regs.get .rax, z.isa.regs.get .rdi, z.isa.regs.get .rsi, (12 : X86.Val)) =
        (0, 0, a.regs.get .rsi, a.regs.get .rdx)
    have regs := congrArg X86.Cpu.regs effect
    have live := congrArg X86.Cpu.stopped effect
    refine ⟨live.symm, ?_⟩
    change _ = z.isa.regs at regs
    rw [← regs]
    change (X86.Value.trunc .d (X86.Value.trunc .d 0), a.regs.get .rdi, a.regs.get .rsi, (12 : X86.Val)) = _
    simp only [Prod.mk.injEq]
    exact ⟨by decide +kernel, fd, trivial, BitVec.eq_of_toNat_eq size.symm⟩
  · change layout.Text start.memory
    unfold FullWrite.Layout.Text
    decide +kernel
  · rw [resume]
    dsimp only [x]
    unfold FullWrite.Layout.Valid TranslatedBlock.Maps
    repeat' apply And.intro
    all_goals decide +kernel
  · dsimp only [FullWrite.Ready, FullWrite.Context.arch, FullWrite.Context.copied,
      FullWrite.Context.space, x]
    refine ⟨?_, ?_⟩
    · intro r h
      cases r <;> first | rfl | contradiction
    · decide +kernel

-- CMP RAX,12; JNE failure; XOR EDI,EDI; JMP finish.
-- Short writes take a different edge and retain the nonzero status.
private def cmpCount : Solver.Binary.Slice := ⟨0x1000, [0x48, 0x83, 0xf8, 12]⟩
private def branch : Solver.Binary.Slice := ⟨0x1004, [0x75, 7]⟩
private def clearStatus : Solver.Binary.Slice := ⟨0x1006, [0x31, 0xff]⟩
private def transfer : Solver.Binary.Slice := ⟨0x1008, [0xeb, 8]⟩
private def success := [cmpCount, branch, clearStatus, transfer]
private def resultCpu (n : X86.Val) : X86.Cpu :=
  { rip := 0x1000, regs := (({} : X86.Regs).set .rax n).set .rdi 1 }

example : UserSegment.run success (resultCpu 11) = none := by rfl
example : (UserSegment.run [cmpCount, branch] (resultCpu 11)).map
    (fun a => (a.rip.toNat, a.regs.get .rdi)) = some (0x100d, 1) := by decide +kernel
example : UserSegment.run [⟨0x1000, [0x0f, 5]⟩] (resultCpu 12) = none := by rfl

example : UserSegment.Lands transfer [] 0x1012 := by
  intro a
  refine ⟨_, rfl, ?_⟩
  simp only [X86.step, X86.Cpu.stopped, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl⟩

example : ¬ UserSegment.Lands transfer [] 0x1013 := by
  intro h
  obtain ⟨b, result, pc, _⟩ := h (resultCpu 12)
  have actual : (UserSegment.run [transfer] { resultCpu 12 with rip := 0x1008 }).map
      (fun a => a.rip.toNat) = some 0x1012 := by decide +kernel
  change UserSegment.run [transfer] { resultCpu 12 with rip := 0x1008 } = some b at result
  rw [result, Option.map_some, pc] at actual
  contradiction

-- The same computation must be fetched through the installed mapping.
private def codeFile : Solver.Binary.Artifact.File := ⟨10, .leaf 0x08ebff3107750cf88348⟩
private def codeText : Solver.Binary.Artifact.Mapping := ⟨0, 10, 0x800, 10, false⟩
private def returnedState : LinkedBlock.State base :=
  FullWrite.launch { entry with cpus := fun i => { entry.cpus i with arch :=
      { before with isa := resultCpu 12 } } } 0 layout
    (Image.load image (LinkedWrite.provider codeFile codeText 0x800 ram)) before.isa.mem

example : ∃ keep y, Steps (UserSegment.machine base layout.space 0 success keep)
    returnedState (List.replicate success.length .tau) y ∧
    (LinkedBlock.cpu y 0).rip.toNat = 0x1012 ∧ (LinkedBlock.cpu y 0).regs.get .rdi = 0 ∧
    (LinkedBlock.cpu y 0).stopped = false := by
  have checked : LinkedWrite.installedCuts layout image codeFile codeText 0x800 success := by
    unfold LinkedWrite.installedCuts TranslatedBlock.Maps
    decide +kernel
  let keep : Region := fun a => decide (0x1000 ≤ a.toNat ∧ a.toNat < 0x100a)
  have bound : UserSegment.Frozen keep layout.space (TranslatedBlock.tlb returnedState 0)
      returnedState.memory success := by
    rw [show TranslatedBlock.tlb returnedState 0 = (fun _ => none) by
          funext v; simp [returnedState, FullWrite.launch, TranslatedBlock.tlb, replaceCpu]]
    exact LinkedWrite.bindCuts checked ram (fun a lo hi => decide_eq_true ⟨lo, hi⟩)
  have result : (UserSegment.follow layout.space keep 0 success returnedState).map
      (fun y => ((LinkedBlock.cpu y 0).rip.toNat, (LinkedBlock.cpu y 0).regs.get .rdi,
        (LinkedBlock.cpu y 0).stopped)) = some (0x1012, 0, false) := by
    decide +kernel
  obtain ⟨y, path, good⟩ := Option.map_eq_some_iff.mp result
  have run := (UserSegment.follow_sound (p := base) (cuts := success) path bound
    (List.Subset.refl _)).1
  refine ⟨keep, y, run, ?_⟩
  simpa only [Prod.mk.injEq] using good

example : ¬ LinkedWrite.installedCuts layout image codeFile codeText 0x800
    [⟨0x1008, [0xeb, 9]⟩] := by
  unfold LinkedWrite.installedCuts TranslatedBlock.Maps
  decide +kernel

-- MOV BYTE [RBX], 'x' fetched from the user page. The byte reaches the
-- frame which the supervisor copy and the trap buffer read.
private def poke : Solver.Binary.Slice := ⟨0xff3, [0xc6, 0x03, 0x78]⟩
private def writer (at' : X86.Val) : LinkedBlock.State base :=
  { handler with
    cpus := fun i => { handler.cpus i with
      tlb := fun _ => none
      arch := { caller with isa := { caller.isa with
        rip := 0xff3, regs := caller.isa.regs.set .rbx at', mem := ⟨[(0xffa, 104)]⟩ } } }
    memory := fun a =>
      if 0x8f3 ≤ a ∧ a < 0x8f6 then poke.bytes[a.toNat - 0x8f3]?.getD 0 else memory a }
private def userCode : Region := fun a => decide (0x8f3 ≤ a.toNat ∧ a.toNat < 0x8f6)

example : (UserSegment.follow space userCode 0 [poke] (writer 0xffa)).map
    (fun t => (t.memory 0x8fa, buffer space (fun _ => none) t.memory (t.cpus 0).arch)) =
    some (0x78, some (0x78 :: data.tail)) := by decide +kernel

-- The generic theorem: the copy reads what the replayed store produced.
example : ∃ t, Steps (UserSegment.machine base space 0 [poke] userCode) (writer 0xffa) [.tau] t ∧
    (List.range 1).mapM (fun j =>
      userRead space (TranslatedBlock.tlb t 0) t.memory ⟨(0xffa + j).toUInt64⟩) = some [0x78] := by
  obtain ⟨t, path⟩ := Option.isSome_iff_exists.mp
    (show (UserSegment.follow space userCode 0 [poke] (writer 0xffa)).isSome = true by
      decide +kernel)
  have none_ : TranslatedBlock.tlb (writer 0xffa) 0 = (fun _ => none) := by
    funext v; rfl
  have frozen : UserSegment.Frozen userCode space (TranslatedBlock.tlb (writer 0xffa) 0)
      (writer 0xffa).memory [poke] := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [none_]
    exact ⟨0x8f3, by unfold TranslatedBlock.Maps; decide +kernel, by decide +kernel,
      by decide +kernel⟩
  have run := (UserSegment.follow_sound (p := base) (cuts := [poke]) path frozen
    (List.Subset.refl _)).1
  have written : (UserSegment.follow space userCode 0 [poke] (writer 0xffa)).map
      (fun t => (LinkedBlock.cpu t 0).mem.read 0xffa) = some 0x78 := by decide +kernel
  rw [path, Option.map_some, Option.some.injEq] at written
  refine ⟨t, run, UserSegment.buffer_of_coherent run (base := 0xffa) (payload := [0x78])
    ?_ ?_ ?_ ?_⟩
  · intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [none_]
    decide +kernel
  · intro j hj v pa first second
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [none_] at first second
    have hit : UserSegment.phys space (fun _ => none) (BitVec.ofNat 64 (0xffa + 0)) =
        some 0x8fa := by decide +kernel
    obtain rfl : pa = 0x8fa := Option.some.inj (first.symm.trans hit)
    have walked : UserSegment.phys space (fun _ => none) v =
        if space.permitted ⟨⟨v⟩⟩ then pages ⟨⟨v⟩⟩ else none := by
      simp only [UserSegment.phys, MMU.translate, Space.restrict, ite_self]
      rfl
    rw [walked] at second
    split at second <;> try contradiction
    rename_i ok
    simp only [space, decide_eq_true_eq] at ok
    have lo : 0xff3 ≤ v.toNat := UInt64.le_iff_toNat_le.mp ok.1
    have hi : v.toNat < 0x1006 := UInt64.lt_iff_toNat_lt.mp ok.2
    have only : ∀ k < 19, pages ⟨(0xff3 + k).toUInt64⟩ = some 0x8fa → k = 7 := by
      decide +kernel
    have seven := only (v.toNat - 0xff3) (by omega) (by
      rw [show 0xff3 + (v.toNat - 0xff3) = v.toNat by omega]
      simpa using second)
    exact BitVec.eq_of_toNat_eq (show v.toNat = 0xffa by omega)
  · intro j hj pa hit
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [none_] at hit
    have got : UserSegment.phys space (fun _ => none) (BitVec.ofNat 64 (0xffa + 0)) =
        some 0x8fa := by decide +kernel
    obtain rfl : pa = 0x8fa := Option.some.inj (hit.symm.trans got)
    decide +kernel
  · intro j hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact congrArg UInt8.ofBitVec written

-- A supervisor address, an address outside the permitted range and a
-- write-protected frame all leave the store without a successor.
example : (UserSegment.follow space userCode 0 [poke] (writer 0x100)).isNone := by decide +kernel
example : (UserSegment.follow space userCode 0 [poke] (writer 0x1006)).isNone := by decide +kernel
example : (UserSegment.follow space userCode 0 [poke] (writer 0xff3)).isNone := by decide +kernel
example : (UserSegment.follow layout.space protect 0 [poke] (writer 0x800)).isNone := by
  decide +kernel

-- A store log which drops an earlier write does not extend the old one.
example : UserSegment.appended ⟨[(0xffa, 1)]⟩ ⟨[(0xffa, 2)]⟩ = none := by rfl

-- A client sequence: constant descriptor, then payload address and length.
private def clientSetup (fd : UInt8) : List Solver.Binary.Slice :=
  [⟨0x1000, [0xbf, fd, 0, 0, 0]⟩, ⟨0x1005, [0x48, 0x89, 0xde]⟩, ⟨0x1008, [0x4c, 0x89, 0xfa]⟩]
private def payload : LinkedWrite.Payload := ⟨.rbx, .r15⟩
private def request : LinkedWrite.Invocation := ⟨1, 1, 231, data, [], output, output⟩

private theorem full (v : X86.Val) : X86.Value.trunc .q v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

example : LinkedWrite.Supplies (clientSetup 1) payload request := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · change X86.Value.trunc .d (X86.Value.trunc .d 1) = 1
    decide +kernel
  · change X86.Value.trunc .q (a.regs.get .rbx) = a.regs.get .rbx
    simp only [full]
  · change X86.Value.trunc .q (a.regs.get .r15) = a.regs.get .r15
    simp only [full]

-- A changed descriptor immediate no longer supplies the requested call.
example : ¬ LinkedWrite.Supplies (clientSetup 2) payload request := by
  intro h
  have bad := (h {}).1
  revert bad
  decide +kernel

-- Passing the address where the length belongs is rejected as well.
example : ¬ LinkedWrite.Supplies (clientSetup 1) ⟨.rbx, .rbx⟩ request := by
  intro h
  have bad := (h { regs := ({} : X86.Regs).set .r15 1 }).2.2
  revert bad
  decide +kernel

private def clientFile : Solver.Binary.Artifact.File := ⟨5, .leaf 0x00000001bf⟩
private def clientCode : Solver.Binary.Artifact.Mapping := ⟨0, 5, 0x1000, 5, false⟩

example : LinkedWrite.clientCuts layout image clientFile clientCode text 0x2000 []
    [⟨0x1000, [0xbf, 1, 0, 0, 0]⟩] := by
  unfold LinkedWrite.clientCuts TranslatedBlock.Maps
  decide +kernel

-- The proposed client bytes must be the file's bytes.
example : ¬ LinkedWrite.clientCuts layout image clientFile clientCode text 0x2000 []
    [⟨0x1000, [0xbf, 2, 0, 0, 0]⟩] := by
  unfold LinkedWrite.clientCuts TranslatedBlock.Maps
  decide +kernel

-- A relocation slot over the instruction removes the binding.
example : ¬ LinkedWrite.clientCuts layout image clientFile clientCode text 0x2000
    [⟨0, 0, 0x1000, 7, 0, 0, 0, 0, [], 0, 0⟩] [⟨0x1000, [0xbf, 1, 0, 0, 0]⟩] := by
  unfold LinkedWrite.clientCuts TranslatedBlock.Maps
  decide +kernel

-- So does a provider range overlaid on the client text.
example : ¬ LinkedWrite.clientCuts layout image clientFile clientCode
    ⟨0, 7, 0x1000, 7, false⟩ 0 [] [⟨0x1000, [0xbf, 1, 0, 0, 0]⟩] := by
  unfold LinkedWrite.clientCuts TranslatedBlock.Maps
  decide +kernel

/- A register save and restore around a handler body, as a 64-bit syscall
entry encodes it. The sites are relocated to 0x1000. -/
private def entryFrame : FullWrite.Handler :=
  ⟨⟨0x1007, [101, 72, 137, 37, 197, 223, 134, 0]⟩, ⟨0x100f, [101, 72, 139, 37, 193, 207, 135,
  0]⟩, [⟨0x1017, [106, 43]⟩, ⟨0x1019, [101, 255, 53, 180, 223, 134, 0]⟩, ⟨0x1020, [65, 83]⟩,
  ⟨0x1022, [106, 51]⟩, ⟨0x1024, [81]⟩, ⟨0x1025, [80]⟩, ⟨0x1026, [87]⟩, ⟨0x1027, [86]⟩, ⟨0x1028,
  [82]⟩, ⟨0x1029, [81]⟩, ⟨0x102a, [106, 218]⟩, ⟨0x102c, [65, 80]⟩, ⟨0x102e, [65, 81]⟩, ⟨0x1030,
  [65, 82]⟩, ⟨0x1032, [65, 83]⟩, ⟨0x1034, [83]⟩, ⟨0x1035, [85]⟩, ⟨0x1036, [65, 84]⟩, ⟨0x1038,
  [65, 85]⟩, ⟨0x103a, [65, 86]⟩, ⟨0x103c, [65, 87]⟩], ⟨0x1070, [132, 192]⟩, ⟨0x1072, [15, 132,
  88, 19, 0, 0]⟩, [⟨0x1078, [65, 95]⟩, ⟨0x107a, [65, 94]⟩, ⟨0x107c, [65, 93]⟩, ⟨0x107e, [65,
  92]⟩, ⟨0x1080, [93]⟩, ⟨0x1081, [91]⟩, ⟨0x1082, [65, 91]⟩, ⟨0x1084, [65, 90]⟩, ⟨0x1086, [65,
  89]⟩, ⟨0x1088, [65, 88]⟩, ⟨0x108a, [88]⟩, ⟨0x108b, [89]⟩, ⟨0x108c, [90]⟩, ⟨0x108d, [94]⟩],
  ⟨0x108e, [72, 137, 231]⟩, ⟨0x1091, [101, 72, 139, 37, 43, 223, 134, 0]⟩, ⟨0x1099, [255, 119,
  40]⟩, ⟨0x109c, [255, 55]⟩, ⟨0x109e, [95]⟩, ⟨0x109f, [92]⟩⟩

example : entryFrame.Checked := by decide +kernel

-- Exchanging two restoring pops reloads both registers from the wrong slot.
example : ¬ FullWrite.Handler.Checked { entryFrame with pops :=
    match entryFrame.pops with
    | a :: b :: rest => { a with bytes := b.bytes } :: { b with bytes := a.bytes } :: rest
    | pops => pops } := by
  decide +kernel

-- The user stack pointer must be pushed from the word the entry stored it in.
example : ¬ FullWrite.Handler.Checked
    { entryFrame with store := { entryFrame.store with bytes := [101, 72, 137, 37, 0, 0, 0, 0] } } := by
  decide +kernel

-- A missing push moves every later slot.
example : ¬ FullWrite.Handler.Checked { entryFrame with pushes := entryFrame.pushes.dropLast } := by
  decide +kernel

/- The handler frame and dispatcher slices which the replay decodes from a
built x86-64 kernel, from the register save to the return into the entry code. -/
private def kernelFrame : FullWrite.Handler :=
  ⟨⟨18446744071578845255, [101, 72, 137, 37, 197, 223, 134, 0]⟩, ⟨18446744071578845263, [101, 72,
  139, 37, 193, 207, 135, 0]⟩, [⟨18446744071578845271, [106, 43]⟩, ⟨18446744071578845273, [101, 255,
  53, 180, 223, 134, 0]⟩, ⟨18446744071578845280, [65, 83]⟩, ⟨18446744071578845282, [106, 51]⟩,
  ⟨18446744071578845284, [81]⟩, ⟨18446744071578845285, [80]⟩, ⟨18446744071578845286, [87]⟩,
  ⟨18446744071578845287, [86]⟩, ⟨18446744071578845288, [82]⟩, ⟨18446744071578845289, [81]⟩,
  ⟨18446744071578845290, [106, 218]⟩, ⟨18446744071578845292, [65, 80]⟩, ⟨18446744071578845294, [65,
  81]⟩, ⟨18446744071578845296, [65, 82]⟩, ⟨18446744071578845298, [65, 83]⟩, ⟨18446744071578845300,
  [83]⟩, ⟨18446744071578845301, [85]⟩, ⟨18446744071578845302, [65, 84]⟩, ⟨18446744071578845304, [65,
  85]⟩, ⟨18446744071578845306, [65, 86]⟩, ⟨18446744071578845308, [65, 87]⟩], ⟨18446744071578845360,
  [132, 192]⟩, ⟨18446744071578845362, [15, 132, 88, 19, 0, 0]⟩, [⟨18446744071578845368, [65, 95]⟩,
  ⟨18446744071578845370, [65, 94]⟩, ⟨18446744071578845372, [65, 93]⟩, ⟨18446744071578845374, [65,
  92]⟩, ⟨18446744071578845376, [93]⟩, ⟨18446744071578845377, [91]⟩, ⟨18446744071578845378, [65,
  91]⟩, ⟨18446744071578845380, [65, 90]⟩, ⟨18446744071578845382, [65, 89]⟩, ⟨18446744071578845384,
  [65, 88]⟩, ⟨18446744071578845386, [88]⟩, ⟨18446744071578845387, [89]⟩, ⟨18446744071578845388,
  [90]⟩, ⟨18446744071578845389, [94]⟩], ⟨18446744071578845390, [72, 137, 231]⟩,
  ⟨18446744071578845393, [101, 72, 139, 37, 43, 223, 134, 0]⟩, ⟨18446744071578845401, [255, 119,
  40]⟩, ⟨18446744071578845404, [255, 55]⟩, ⟨18446744071578845406, [95]⟩, ⟨18446744071578845407,
  [92]⟩⟩

private def kernelBody : FullWrite.Dispatch.Code :=
  ⟨⟨[(.gs 18446744071587745800, none), (.via 18446744071587745800 8, some 0), (.gs
  18446744071587745840, none), (.via 18446744071587745800 0, some 0), (.abs 18446744071585803189,
  none), (.via 18446744071587745800 2144, some 0), (.gs 18446744071587684356, none)], [(.part
  (.cell (.abs 18446744071585803189)) 0 .b, 64), (.part (.reg .r11) 1 .w, 257)], [(.reg .rcx,
  140737488351232)], 29⟩, [⟨18446744071578845310, [49, 246]⟩, ⟨18446744071578845312, [49, 210]⟩,
  ⟨18446744071578845314, [49, 201]⟩, ⟨18446744071578845316, [69, 49, 192]⟩, ⟨18446744071578845319,
  [69, 49, 201]⟩, ⟨18446744071578845322, [69, 49, 210]⟩, ⟨18446744071578845325, [69, 49, 219]⟩,
  ⟨18446744071578845328, [49, 219]⟩, ⟨18446744071578845330, [49, 237]⟩, ⟨18446744071578845332,
  [69, 49, 228]⟩, ⟨18446744071578845335, [69, 49, 237]⟩, ⟨18446744071578845338, [69, 49, 246]⟩,
  ⟨18446744071578845341, [69, 49, 255]⟩, ⟨18446744071578845344, [72, 137, 231]⟩,
  ⟨18446744071578845347, [72, 99, 240]⟩, ⟨18446744071578845350, [144]⟩, ⟨18446744071578845351,
  [144]⟩, ⟨18446744071578845352, [144]⟩, ⟨18446744071578845353, [144]⟩, ⟨18446744071578845354,
  [144]⟩, ⟨18446744071578845355, [232, 240, 231, 47, 0]⟩], [⟨18446744071581984928, [243, 15, 30,
  250]⟩, ⟨18446744071581984932, [65, 87]⟩, ⟨18446744071581984934, [65, 86]⟩,
  ⟨18446744071581984936, [83]⟩, ⟨18446744071581984937, [72, 137, 251]⟩, ⟨18446744071581984940,
  [251]⟩, ⟨18446744071581984941, [101, 76, 139, 52, 37, 8, 208, 135, 129]⟩, ⟨18446744071581984950,
  [77, 139, 126, 8]⟩, ⟨18446744071581984954, [65, 246, 199, 191]⟩, ⟨18446744071581984958, [116,
  61]⟩, ⟨18446744071581985021, [72, 129, 254, 216, 1, 0, 0]⟩, ⟨18446744071581985028, [15, 135, 50,
  1, 0, 0]⟩, ⟨18446744071581985034, [72, 129, 254, 217, 1, 0, 0]⟩, ⟨18446744071581985041, [72, 25,
  192]⟩, ⟨18446744071581985044, [33, 240]⟩, ⟨18446744071581985046, [72, 137, 223]⟩,
  ⟨18446744071581985049, [137, 198]⟩, ⟨18446744071581985051, [232, 208, 79, 208, 255]⟩,
  ⟨18446744071578859760, [129, 254, 236, 0, 0, 0]⟩, ⟨18446744071578859766, [126, 101]⟩,
  ⟨18446744071578859869, [131, 254, 117]⟩, ⟨18446744071578859872, [15, 142, 178, 0, 0, 0]⟩,
  ⟨18446744071578860056, [131, 254, 58]⟩, ⟨18446744071578860059, [15, 143, 34, 1, 0, 0]⟩,
  ⟨18446744071578860065, [131, 254, 28]⟩, ⟨18446744071578860068, [15, 142, 8, 3, 0, 0]⟩,
  ⟨18446744071578860850, [131, 254, 13]⟩, ⟨18446744071578860853, [15, 142, 20, 3, 0, 0]⟩,
  ⟨18446744071578861647, [131, 254, 6]⟩, ⟨18446744071578861650, [15, 143, 172, 4, 0, 0]⟩,
  ⟨18446744071578861656, [131, 254, 2]⟩, ⟨18446744071578861659, [15, 142, 88, 11, 0, 0]⟩,
  ⟨18446744071578864569, [133, 246]⟩, ⟨18446744071578864571, [15, 132, 95, 59, 30, 0]⟩,
  ⟨18446744071578864577, [131, 254, 1]⟩, ⟨18446744071578864580, [15, 132, 54, 60, 30, 0]⟩,
  ⟨18446744071580846080, [243, 15, 30, 250]⟩, ⟨18446744071580846084, [139, 71, 112]⟩,
  ⟨18446744071580846087, [72, 139, 87, 96]⟩, ⟨18446744071580846091, [72, 139, 119, 104]⟩,
  ⟨18446744071580846095, [137, 199]⟩, ⟨18446744071580846097, [233, 42, 255, 255, 255]⟩],
  [⟨18446744071581985056, [72, 137, 67, 80]⟩, ⟨18446744071581985060, [77, 139, 126, 8]⟩,
  ⟨18446744071581985064, [65, 246, 199, 118]⟩, ⟨18446744071581985068, [15, 133, 145, 0, 0, 0]⟩,
  ⟨18446744071581985074, [250]⟩, ⟨18446744071581985075, [232, 232, 104, 208, 255]⟩,
  ⟨18446744071578866208, [101, 139, 5, 9, 126, 135, 0]⟩, ⟨18446744071578866215, [195]⟩,
  ⟨18446744071581985080, [73, 139, 6]⟩, ⟨18446744071581985083, [169, 55, 11, 0, 0]⟩,
  ⟨18446744071581985088, [15, 133, 200, 0, 0, 0]⟩, ⟨18446744071581985094, [72, 137, 199]⟩,
  ⟨18446744071581985097, [232, 226, 104, 208, 255]⟩, ⟨18446744071578866224, [72, 133, 255]⟩,
  ⟨18446744071578866227, [117, 38]⟩, ⟨18446744071578866229, [233, 115, 75, 127, 0]⟩,
  ⟨18446744071587208621, [246, 4, 37, 181, 43, 106, 129, 64]⟩, ⟨18446744071587208629, [15, 133,
  127, 180, 128, 255]⟩, ⟨18446744071587208635, [233, 150, 180, 128, 255]⟩, ⟨18446744071578866262,
  [243, 15, 30, 250]⟩, ⟨18446744071578866266, [195]⟩, ⟨18446744071581985102, [73, 139, 134, 96, 8,
  0, 0]⟩, ⟨18446744071581985109, [72, 133, 192]⟩, ⟨18446744071581985112, [15, 133, 192, 0, 0, 0]⟩,
  ⟨18446744071581985118, [49, 201]⟩, ⟨18446744071581985120, [190, 1, 0, 0, 0]⟩,
  ⟨18446744071581985125, [49, 192]⟩, ⟨18446744071581985127, [49, 210]⟩, ⟨18446744071581985129,
  [144]⟩, ⟨18446744071581985130, [144]⟩, ⟨18446744071581985131, [72, 139, 67, 88]⟩,
  ⟨18446744071581985135, [72, 59, 131, 128, 0, 0, 0]⟩, ⟨18446744071581985142, [117, 63]⟩,
  ⟨18446744071581985144, [72, 139, 75, 48]⟩, ⟨18446744071581985148, [72, 59, 139, 144, 0, 0, 0]⟩,
  ⟨18446744071581985155, [117, 58]⟩, ⟨18446744071581985157, [102, 131, 187, 136, 0, 0, 0, 51]⟩,
  ⟨18446744071581985165, [117, 48]⟩, ⟨18446744071581985167, [102, 131, 187, 160, 0, 0, 0, 43]⟩,
  ⟨18446744071581985175, [117, 38]⟩, ⟨18446744071581985177, [72, 185, 0, 240, 255, 255, 255, 127,
  0, 0]⟩, ⟨18446744071581985187, [72, 57, 200]⟩, ⟨18446744071581985190, [115, 23]⟩,
  ⟨18446744071581985192, [15, 183, 131, 145, 0, 0, 0]⟩, ⟨18446744071581985199, [169, 1, 1, 0, 0]⟩,
  ⟨18446744071581985204, [15, 148, 193]⟩, ⟨18446744071581985207, [137, 200]⟩,
  ⟨18446744071581985209, [91]⟩, ⟨18446744071581985210, [65, 94]⟩, ⟨18446744071581985212, [65,
  95]⟩, ⟨18446744071581985214, [195]⟩], 18446744071580845888⟩

example : kernelFrame.Checked := by decide +kernel
example : kernelBody.Checked kernelFrame 1 := by decide +kernel

-- Replace one decoded instruction, keeping its address.
private def patched (old new : List UInt8) (xs : List Solver.Binary.Slice) :=
  xs.map fun q => if q.bytes = old then { q with bytes := new } else q

private def elsewhere : FullWrite.Dispatch.Code :=
  { kernelBody with leave := patched [72, 137, 67, 80] [72, 137, 67, 72] kernelBody.leave }
private def failing : FullWrite.Dispatch.Code :=
  { kernelBody with leave := patched [137, 200] [49, 192] kernelBody.leave }

-- The count is stored beside the result slot: MOV [RBX+0x48], RAX.
example : elsewhere.leave.map (·.bytes) ≠ kernelBody.leave.map (·.bytes) := by decide +kernel
example : ¬ elsewhere.Checked kernelFrame 1 := by decide +kernel

-- The body reports failure: XOR EAX, EAX instead of MOV EAX, ECX.
example : failing.leave.map (·.bytes) ≠ kernelBody.leave.map (·.bytes) := by decide +kernel
example : ¬ failing.Checked kernelFrame 1 := by decide +kernel

/- The exit work runs from its own bytes. Replacing the landing instruction
before its return with XOR EBX, EBX loses the saved-frame pointer. -/
private def clobbering : FullWrite.Dispatch.Code :=
  { kernelBody with leave := kernelBody.leave.map fun q =>
      if q.pc = 18446744071578866262 then ⟨q.pc, [49, 219]⟩ else q }

-- Without the feature-bit fact the branch in the exit work is undetermined.
private def unknownFeature : FullWrite.Dispatch.Code :=
  { kernelBody with facts := { kernelBody.facts with zero := kernelBody.facts.zero.take 1 } }

example : clobbering.leave.map (·.bytes) ≠ kernelBody.leave.map (·.bytes) := by decide +kernel
example : ¬ clobbering.Checked kernelFrame 1 := by decide +kernel
example : unknownFeature.facts.zero ≠ kernelBody.facts.zero := by decide +kernel
example : ¬ unknownFeature.Checked kernelFrame 1 := by decide +kernel

-- The compare tree sends another number elsewhere.
example : ¬ kernelBody.Checked kernelFrame 2 := by decide +kernel

end WritePathCheck
