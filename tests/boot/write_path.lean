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
example : ∃ t, Steps (SyscallEntry.stubMachine base space (TranslatedBlock.tlb entry 0)
    (Solver.Binary.layout 0xff3 stub)) entry [.tau] t ∧
    buffer space (TranslatedBlock.tlb t 0) t.memory (t.cpus 0).arch = some data := by
  obtain ⟨t, path, arch⟩ := UserSegment.shuffle (a := before) lifted moves
    (List.Subset.refl _) rfl rfl (boundFor space (.inr rfl))
  obtain ⟨run, ram, cache, _⟩ := UserSegment.replay path
  refine ⟨t, run, ?_⟩
  rw [arch, ram, cache]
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
private def ram : PhysicalMemory := fun a =>
  if a = 0xfee then 0xb8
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
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, safe⟩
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
private def start := (UserSegment.follow 0 prefixCuts wrapper).get (by decide +kernel)

example : UserSegment.follow 0 [⟨0xfef, [0xb8, 0, 0, 0, 0]⟩] wrapper = none := by rfl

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
  suffices Steps (UserSegment.machine base layout.space 0 ([] ++ prefixCuts))
      wrapper [.tau] start ∧ ∃ u, FullWrite.Completed x stub moves 0 0 data schedule u from this.2
  refine FullWrite.execute x (site := site) (cuts := []) (route := prefixCuts)
    (seed := seed) (store := before.isa.mem) (image := loaded)
    (by decide +kernel) (by decide +kernel) decoded (.refl wrapper) rfl
    (UserCopy.verified (m := loaded) (by decide +kernel) (by decide +kernel) (by decide))
    ?_ (LinkedWrite.bindText installed ram) rfl (by dsimp only [x, FullWrite.Context.space]; decide +kernel) ?_
    (by rw [resume]; decide +kernel) ?_ ?_ ?_
  · intro cut h
    obtain rfl : cut = ⟨0xfee, [0xb8, 0, 0, 0, 0]⟩ := List.mem_singleton.mp h
    exact ⟨0xfee, by dsimp only [x, FullWrite.Context.space]; unfold TranslatedBlock.Maps; decide +kernel, by decide +kernel⟩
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
    decide +kernel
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

example : ∃ y, Steps (UserSegment.machine base layout.space 0 success)
    returnedState (List.replicate success.length .tau) y ∧
    (LinkedBlock.cpu y 0).rip.toNat = 0x1012 ∧ (LinkedBlock.cpu y 0).regs.get .rdi = 0 ∧
    (LinkedBlock.cpu y 0).stopped = false := by
  have checked : LinkedWrite.installedCuts layout image codeFile codeText 0x800 success := by
    unfold LinkedWrite.installedCuts TranslatedBlock.Maps
    decide +kernel
  have bound : SyscallEntry.BoundText layout.space (TranslatedBlock.tlb returnedState 0)
      returnedState.memory success := by
    rw [show TranslatedBlock.tlb returnedState 0 = (fun _ => none) by
          funext v; simp [returnedState, FullWrite.launch, TranslatedBlock.tlb, replaceCpu]]
    exact LinkedWrite.bindCuts checked ram
  have result : (UserSegment.run success (LinkedBlock.cpu returnedState 0)).map
      (fun a => (a.rip.toNat, a.regs.get .rdi, a.stopped)) = some (0x1012, 0, false) := by
    decide +kernel
  obtain ⟨a, run, good⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨y, path, eq⟩ := UserSegment.run_sound run bound (List.Subset.refl _)
  refine ⟨y, path, ?_⟩
  rw [eq]
  simpa only [Prod.mk.injEq] using good

example : ¬ LinkedWrite.installedCuts layout image codeFile codeText 0x800
    [⟨0x1008, [0xeb, 9]⟩] := by
  unfold LinkedWrite.installedCuts TranslatedBlock.Maps
  decide +kernel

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

end WritePathCheck
