import Solver.EndToEnd.Boot
import Solver.Machine.Relocation
import Solver.EndToEnd
import Klean.Isa
import Klean.BpfLean
import Klean.BpfLeanReal
import SafeCompCert.Testing.ResOK
import Klean.AxiomGate

/-! Downstream use of ProofCert and the instruction semantics through one Lake dependency. -/
namespace Consumer

open SafeCompCert.Testing.FinalNonVacuity

theorem recover (r : CompCert.Res CompCert.CsyntaxProgram) (h : isOK r = true) :
    r = .OK (getOK r h) :=
  eq_OK_getOK r h

theorem jitProgress (p : List Klean.Isa.JitInstr) (n k : Nat) :
    n ≤ Klean.Isa.stepProg p n k ∧ n ≤ Klean.Isa.runProg p n :=
  ⟨Klean.Isa.stepProg_mono k p n, Klean.Isa.runProg_mono p n⟩

theorem x86Append (p q : List X86.Instr) (s : X86.Cpu) :
    X86.run (p ++ q) s = X86.run q (X86.run p s) :=
  Klean.Isa.X86.run_append p q s

theorem armAdd (n m : Nat) (s : ArmState) :
    run (n + m) s = run m (run n s) :=
  Klean.Isa.Arm.run_add n m s

theorem bpfAdd (o : Bpf.Oracle) (bytes : ByteArray) (n m : Nat) (s : Bpf.State) :
    Bpf.Semantics.run o bytes (n + m) s =
      Bpf.Semantics.run o bytes m (Bpf.Semantics.run o bytes n s) :=
  Klean.BpfLeanReal.run_add o bytes n m s

open Klean.BpfLean in
theorem reserveResult (cons prod : Nat) (h : cons ≤ prod) (s : State) :
    ({ s with regs := fun i => if i = 0 then ringHelperAvail cons prod else s.regs i } : State).regs 0
      = prod - cons :=
  (callHelper_reg0 (o := availOracle cons prod) (s := s) (k := .ringbufReserve)
    (id := 0) (v := ringHelperAvail cons prod) (t := s)).trans (ringHelperAvail_le h)

open Solver.EndToEnd Klean.Isa.System in
theorem frameRequired {P : Solver.Core.Platform} (M : Solver.Core.MachineSemantics P)
    (project : Solver.Core.MachineState P → Bool × Bool) (init : Solver.Core.MachineState P) :
    checkClosure ⟨#[interruptFrame M project], #[0]⟩ [shadowCertificate M project init] = false := by
  simp [checkClosure, shadowCertificate, TcbLedger.lookup]

open Solver.EndToEnd in
theorem rejectNewSlot : checkMonotonic [(3, 1), (0, 2)] = false := by decide +kernel

open Solver.Core Solver.Isa Solver.Machine.Arch.X86 in
theorem maskSafe {p : Platform} (cfg : Config) (i : CpuId) (init : MachineState (platform p))
    (start : (!(irqProjection i init).2 || (irqProjection i init).1) = true) :
    ∀ s, Reachable (CpuRule.machine (maskRule cfg)) init s →
      (irqProjection i s).2 = true → (irqProjection i s).1 = true :=
  Klean.Isa.System.shadow_reachable (irqProjection i) start ⟨mask_frame cfg i, trivial⟩

open Solver.Core Solver.Isa in
theorem armNopTrace (p : Platform) (site : EnvSpec.Asm.Site)
    {s t : MachineState (Solver.Machine.Arch.Arm.platform p)} {tr : Trace}
    (h : Steps (CpuRule.machine (armRule site 0xd503201f stepi)) s tr t) :
    Steps (CpuRule.machine (armRule site 0xd503201f (fun a => write_pc (read_pc a + 4) a))) s tr t :=
  CpuRule.refine_steps (fun i c l d step =>
    (arm_effect site Klean.Isa.IsaDischarge.armNop i c l d step).1) h

open Solver.Core Solver.Isa Solver.Machine.Arch.X86 in
theorem portTrace {p : Platform} (actual spec : MachineSemantics (platform p))
    (op : PortIO.Instruction) (site : EnvSpec.Asm.Site) (i : CpuId)
    (responses : AllAssumptionsHold [PortIO.deviceSpec actual spec])
    {s t : MachineState (platform p)} {tr : Trace}
    (h : Steps (marked (PortIO.machine actual op) site i) s tr t) :
    Steps (marked (PortIO.machine spec op) site i) s tr t := by
  obtain ⟨_, path, rfl⟩ :=
    (markedSim (PortIO.refine actual spec op responses) site i).sound_steps h (s₂ := s) rfl
  have keep : mapTrace some tr = tr := by
    clear h path
    induction tr <;> simp_all [mapTrace]
  rwa [keep] at path

open Solver.Core Solver.Isa.Retirement Solver.Isa.Serialization Solver.Machine.Arch.X86.Cpuid in
theorem cpuidTrace {p : Platform} (site : EnvSpec.Asm.Site) (i : CpuId)
    (actual spec : Source) (ok : AllAssumptionsHold [responses actual spec])
    {s t : State (tso p)} {tr : Trace}
    (h : Steps (machine site i (cpuid p actual i)) s tr t)
    (start : pending s i = false) (done : pending t i = false)
    (mem : "memory" ∈ site.clobbers) :
    Steps (machine site i (cpuid p spec i)) s (mapTrace some tr) t ∧
    ∃ n, tr = (List.replicate n [Label.vis (.fence i .hwFence),
      .vis (.fence i .compilerBarrier)]).flatten := by
  obtain ⟨_, path, rfl⟩ := (cpuidSim p site i actual spec ok).sound_steps h (s₂ := s) rfl
  obtain ⟨n, eq⟩ := trace_shape site i _ h done
  exact ⟨path, n, by simpa [start, Solver.Isa.siteTrace, Solver.Isa.marker, mem, cpuid, fence] using eq⟩

open Solver.Core Solver.Isa Solver.Machine.Arch.X86 in
theorem writeBaseTrace {p : Platform} (cfg : Config) (site : EnvSpec.Asm.Site) (i : CpuId)
    {s t : MachineState (platform p)} {tr : Trace}
    (h : Steps (marked (CpuRule.machine (SystemTransfer.wrmsr.actual cfg .gsBase)) site i) s tr t) :
    Steps (marked (CpuRule.machine (SystemTransfer.wrmsr.spec cfg .gsBase [0x0f, 0x30])) site i)
      s (mapTrace some tr) t := by
  have checked : SystemTransfer.wrmsr.Effect [0x0f, 0x30] :=
    SystemTransfer.effect _ (by decide +kernel) rfl
  obtain ⟨_, path, rfl⟩ :=
    (SystemTransfer.wrmsr.simulation checked cfg .gsBase site i).sound_steps h (s₂ := s) rfl
  exact path

open Solver.Core Solver.Isa.Descriptor Solver.Machine.Arch.X86.Descriptor in
theorem shortIdt {p : Platform} (g : Gates p) (s : Solver.Isa.Descriptor.System p)
    (i : CpuId) (v : Nat)
    (short : (((s.cpus i).arch : File).tables .idt).limit.toNat < 16 * v + 15) :
    ∀ t, ¬ (controller g).step s (.vis (.irqDeliver i v)) t := by
  intro t step
  exact Nat.not_le_of_lt short ((deliver_iff g s i v).mp ⟨t, step⟩).2.1.2

open Solver.Core Solver.Isa.RepeatStore Solver.Machine.Arch.X86
  Solver.Machine.Arch.X86.RepeatStore in
theorem noEarlyFence {p : Platform} (site : EnvSpec.Asm.Site) (pol : Policy) (i : CpuId)
    (sz : X86.Size) (s : MachineState (platform p)) (more : 0 < count (s.cpus i).arch) :
    ∀ t, ¬ (machine p site pol sz).step s (.vis (.fence i .compilerBarrier)) t := by
  intro t step
  exact Nat.ne_of_gt more (fence_requires_empty site pol sz i step).2.1

open Solver.Core Solver.Isa Solver.Machine in
theorem armInterruptTrace (p : Platform) (site : EnvSpec.Asm.Site)
    (n : Nat) (vector : Nat → Arch.Arm.State → BitVec 64)
    {s t : MachineState (Interrupt.platform (Arch.Arm.platform p))} {tr : Trace} :
    let env := Interrupt.semantics (Arch.Arm.irqPorts (p := p) n vector)
    let exec := fun f => CpuRule.interleave
      (armRule (p := Interrupt.platform p) site 0xd503201f f) env
    Steps (exec stepi) s tr t →
      Steps (exec (fun a => write_pc (read_pc a + 4) a)) s tr t := by
  intro env exec h
  obtain ⟨_, path, rfl⟩ :=
    (armIrqSim p site n vector Klean.Isa.IsaDischarge.armNop).sound_steps h (s₂ := s) rfl
  have keep : mapTrace some tr = tr := by
    clear h path
    induction tr <;> simp_all [mapTrace]
  rwa [keep] at path

open Solver.Core Solver.Isa Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.Halt in
theorem maskedHalt {p : Platform} (cfg : Config) (n : Nat) (gate : Nat → State → Gate)
    (bad : Nat → State → State) (site : EnvSpec.Asm.Site) (f : X86.Cpu → X86.Cpu)
    (s : MachineState (system p)) (i : CpuId) (off : irqEnabled (s.cpus i).arch = false) :
    let q := ports (p := p) n gate bad
    let M := CpuRule.interleave (running site f) (machine cfg q)
    let u := replaceCpu s i (halt (s.cpus i))
    ∀ t, Reachable (marked M site i) u t → asleep (t.cpus i) = true := by
  intro q M u t reach
  have wait : asleep (u.cpus i) = true := by simp [u, replaceCpu, asleep, halt]
  have disabled : irqEnabled (u.cpus i).arch = false := by
    simpa [u, replaceCpu, halt, retire, irqEnabled] using off
  rw [masked_wait cfg n gate bad site f u i wait disabled t reach]
  exact wait

open Solver.Core Solver.Isa Solver.Isa.Dispatch Klean.Isa.IsaDischarge in
theorem armPair {p : Platform} (site : EnvSpec.Asm.Site) (i : CpuId) (pc : BitVec 64)
    (s t : MachineState (Solver.Machine.Arch.Arm.platform p)) (tr : Trace) :
    let lookup : Lookup (Solver.Machine.Arch.Arm.platform p) :=
      pair (fun c => read_pc (c.arch : Solver.Machine.Arch.Arm.State).isa) i pc (pc + 4)
        (armEntry (interior site) Klean.Isa.IsaDischarge.armAdd) (armEntry site armEor)
    Steps (CpuRule.machine (issue lookup Entry.actual)) s tr t →
    Steps (CpuRule.machine (issue lookup Entry.effect)) s tr t := by
  intro lookup
  exact CpuRule.refine_steps (Dispatch.refine lookup)

open Solver.Core Solver.Isa Solver.Machine.Arch.X86.ProtectionKey in
theorem writeKey {p : Platform} (tag : Nat) (site : EnvSpec.Asm.Site) (i : CpuId)
    (s : MachineState (keyed p)) (ok : ready .wrpkru (s.cpus i).arch = true)
    (mem : "memory" ∈ site.clobbers) :
    ∃ t, Steps (marked (CpuRule.machine (contract tag .wrpkru)) site i) s
      [.vis (.writeSysReg i tag (low (s.cpus i).arch .rax).toNat.toUInt64),
       .vis (.fence i .compilerBarrier)] t ∧
      ((t.cpus i).arch : Context).pkru = low (s.cpus i).arch .rax ∧
      (t.cpus i).control = (s.cpus i).control := by
  obtain ⟨t, _, path, result, ctrl, _⟩ :=
    (Solver.Isa.ProtectionKey.effect .wrpkru (bytes := [0x0f, 0x01, 0xef]) rfl).2 tag site i s ok
  exact ⟨t, by simpa [siteTrace, marker, mem, event] using path, result.2.1, ctrl⟩

open Solver.Core Solver.Isa.Counter Solver.Machine.Arch.X86.Counter in
theorem counterTrace {p : Platform} (site : EnvSpec.Asm.Site) (i : CpuId)
    (tag : Tag) (actual spec : Source) (ok : AllAssumptionsHold [responses actual spec])
    {s t : World p} {tr : Trace}
    (h : Steps (run ⟨.rdtsc, true⟩ site i tag actual) s tr t)
    (start : phase s i = .fence) (done : phase t i = .done)
    (mem : "memory" ∈ site.clobbers) :
    ∃ r, let a := Code.input ⟨.rdtsc, true⟩ (s.cpus i).arch
         accepts spec i .rdtsc a r ∧
         tr = [.tau, event tag i .rdtsc a r, .vis (.fence i .compilerBarrier)] ∧
         (t.cpus i).arch = finish .rdtsc a r := by
  obtain ⟨r, valid, eq, result⟩ := trace_shape _ site i tag actual h start done
  exact ⟨r, ok.1 _ _ _ _ valid, by simpa [Solver.Isa.siteTrace, Solver.Isa.marker, mem] using eq, result⟩

open Solver.Core Solver.Isa.MsrStatus Solver.Machine.Arch.X86 in
theorem refusedWrite {p : Platform} (x : Site) (i : CpuId) {s t : MachineState (platform p)}
    (g : Gate) (pc : ((s.cpus i).arch : State).isa.rip = x.pc)
    (denied : x.fault (s.cpus i).arch = some g)
    (h : (x.machine i).step s (.vis (.writeSysReg i tag value)) t) : False := by
  have impossible := (x.fault_frame i g pc denied h).1
  cases impossible

open Solver.Core Solver.Isa.Retirement Solver.Machine.Arch.X86.Debug in
theorem setGeneralDetect {p : Platform} (site : EnvSpec.Asm.Site) (i : CpuId)
    (tag : Reg → Nat) (policy : Policy) (next : Move) (s : State (Solver.Machine.Arch.X86.Debug.platform p))
    (start : pending s i = false) (stored : X86.Val) (gd : stored[13] = true)
    (ok : accepted policy (s.cpus i).arch (.write .dr7) stored) :
    ∃ t, Steps (family (fun _ => site) i (Solver.Isa.Debug.action p tag policy i (.write .dr7)))
        s (Solver.Isa.siteTrace site i (.vis (.writeSysReg i (tag .dr7)
          (((s.cpus i).arch : Context).cpu.isa.regs.get .rcx).toNat.toUInt64))) t ∧
      ∀ l u, ¬(family (fun _ => site) i (Solver.Isa.Debug.action p tag policy i next)).step t l u := by
  obtain ⟨t, path, result, done, _⟩ :=
    (Solver.Isa.Debug.effect (.write .dr7) rfl).2 site i tag policy s stored start ok
  refine ⟨t, path, Solver.Isa.Debug.blocked site i tag policy next t done ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, bank, _⟩ := result
  rw [bank, gd]

open Solver.Core Solver.Isa.Retirement in
theorem armSequence {p : Platform} {ι : Type} (sites : ι → EnvSpec.Asm.Site) (i : CpuId)
    (word : ι → BitVec 32) (f : ι → ArmState → ArmState)
    (checked : ∀ k, Klean.Isa.IsaDischarge.arm64 (word k) (f k))
    {s t : State (Solver.Machine.Arch.Arm.platform p)} {tr : Trace}
    (path : Steps (family sites i (fun k => armAction p (word k) stepi)) s tr t)
    (start : pending s i = false) (done : pending t i = false) :
    Steps (family sites i (fun k => armAction p (word k) (f k))) s (mapTrace some tr) t ∧
    ∃ keys : List ι, tr = keys.flatMap (fun k => Solver.Isa.siteTrace (sites k) i .tau) := by
  obtain ⟨_, run, rfl⟩ := (armFamilySim p sites i word f checked).sound_steps path (s₂ := s) rfl
  obtain ⟨keys, shape⟩ := family_trace sites i _ path done
  exact ⟨run, keys, by simpa [start, armAction] using shape⟩

open Solver.Core Solver.Isa Solver.Isa.FaultMove Solver.Machine.Arch.X86 in
theorem noPartialStore {p : Platform} (size : X86.Size) (probe : Probe)
    (site : EnvSpec.Asm.Site) (i : CpuId) {s t : MachineState (platform p)}
    (k : Fin size.bytes) (f : Fault)
    (bad : probe i (s.cpus i).arch (s.cpus i).tlb .store (address (s.cpus i).arch k) = some f)
    {l : Label} (h : (machine ⟨.store, size⟩ probe site i).step s l t) :
    l ≠ marker site i ∧ ((t.cpus i).arch : State).isa.mem = ((s.cpus i).arch : State).isa.mem := by
  have blocked : ¬Allowed ⟨.store, size⟩ probe i (s.cpus i) := fun ok =>
    by cases (bad.symm.trans (ok k))
  obtain ⟨_, mem, _, _, _, _, _, rfl, _⟩ := precise _ probe site i s blocked h
  exact ⟨by unfold marker; split <;> simp, mem⟩

open Solver.Core Solver.Isa.Jit Solver.Isa.Jit.Elf Solver.Machine.Image in
theorem assemblyFetch {p : Platform} {Op R : Type} [DecidableEq R]
    (target : Target p Op R) (file : ByteArray) (keep : Nat → Bool)
    (spans : List (Word × Bytes)) (img : Image) (idx : Index Op)
    (checked : assembly target keep file spans = some (img, idx))
    (pc : Word) (bs : Bytes) (selected : (pc, bs) ∈ spans)
    (M : MachineSemantics p) (init s : MachineState p)
    (before : PhysicalMemory) (loaded : init.memory = load img before)
    (protect : Protects M init img keep) (reach : Reachable M init s) :
    (fetch s.memory pc.toNat bs.length).map UInt8.toBitVec = bs := by
  obtain ⟨valid, allRows⟩ := assembly_sound checked
  obtain ⟨op, hit⟩ := allRows pc bs selected
  have initial : Loaded img init.memory := loaded.symm ▸ load_loaded (parse_check valid.parsed) before
  exact (valid.fetch_eq initial protect reach hit).2

open Solver.Core Solver.Machine.Image Solver.Machine.Relocation Solver.EndToEnd.Boot
  Solver.Isa.Jit.Elf.Leaf in
theorem bootReturn {p : Platform} {i : CpuId} {s : World p}
    {file : Solver.Isa.Jit.Elf.File} {a : Solver.Isa.Jit.Elf.Leaf.Range}
    {img out : Image} {rs : List Record} {fs : List Fix} {keep : Nat → Bool}
    {I : Isa (target p)} {D : Domain I} {c : Cert D}
    (closed : Closed file a) (parsed : parse file.bytes false = some img)
    (fixed : relocate img rs = some (fs, out)) (clear : avoids keep fs = true)
    (exit : AtExit D out keep c s)
    (kept : ∀ j, a.pc ≤ j → j < a.pc + a.size → keep j = true)
    (entry : entered i a s) :
    ContractSatisfied (machine p i) s (contract i a s) := by
  obtain ⟨_, actual, _, _, same, _, _, _, run⟩ := closed
  cases Option.some.inj (parsed.symm.trans same)
  obtain ⟨_, ok, rfl⟩ := relocate_sound fixed
  have loaded : Sealed img keep s.memory := by
    intro j b h
    exact exit.1 j b ((sealedByte_untouched ok (avoids_sound clear) j).trans h)
  exact (run p i s keep loaded kept entry).2.1

open Solver.Core Solver.Isa.Jit in
theorem jitTrace {p q : Platform} {Op R V : Type} [DecidableEq R]
    (b : Backend p Op R) (regs : RegMap V R) (mem : MemRel)
    (rows : List (Word × Row Op)) (table : Std.HashMap Word (Row Op))
    (checked : b.index rows ∅ = some table)
    (vm : CpuRule q) (rel : Snapshot V → CpuState q → Prop)
    (families : ∀ f, b.Implements (fun pc => table[pc]?) regs mem vm rel f)
    {s t : MachineState p} {u : MachineState q} {tr : Trace}
    (init : ∀ i, rel (b.project regs mem (s.cpus i).arch) (u.cpus i))
    (path : Steps (CpuRule.machine (b.actual (fun pc => table[pc]?))) s tr t) :
    ∃ v, Steps (CpuRule.machine vm) u (mapTrace some tr) v ∧
      ∀ i, rel (b.project regs mem (t.cpus i).arch) (v.cpus i) :=
  (b.vmSim _ regs mem (b.checked_rows rows table checked) vm rel families).sound_steps
    path (s₂ := u) init

open Solver.Core Solver.Isa.Jit in
theorem groupedTrace {p q : Platform} {Op R V F : Type} [DecidableEq R]
    (b : Backend p Op R) (regs : RegMap V R) (mem : MemRel)
    (table : FamilyTable Op) (checked : b.Checked table)
    (kind : Word → F) (vm : CpuRule q) (rel : Snapshot V → CpuState q → Prop)
    (families : ∀ f, b.GroupImplements table regs mem kind vm rel f)
    {s t : MachineState p} {u : MachineState q} {tr : Trace}
    (init : ∀ i, rel (b.project regs mem (s.cpus i).arch) (u.cpus i))
    (path : Steps (CpuRule.machine (b.grouped table)) s tr t) :
    (∃ fine, Steps (CpuRule.machine (b.actual table)) s fine t ∧
      mapTrace Backend.visible fine = mapTrace Backend.visible tr) ∧
    ∃ v, Steps (CpuRule.machine vm) u (mapTrace some tr) v ∧
      ∀ i, rel (b.project regs mem (t.cpus i).arch) (v.cpus i) :=
  ⟨b.expand_trace table path,
   (b.groupSim table regs mem kind checked vm rel families).sound_steps path (s₂ := u) init⟩

open Solver.Core Solver.Isa.Jit.Expansion in
theorem literalTrace (p : Platform) (site : EnvSpec.Asm.Site) (i : CpuId)
    (s : MachineState (Solver.Machine.Arch.X86.platform p)) (table : X64.Table)
    (w : Bool) (r : X86.GPR) (v : X86.Val) (u : X86.UnKind)
    (mem : "memory" ∈ site.clobbers) :
    let cpu := ((s.cpus i).arch : Solver.Machine.Arch.X86.State).isa
    let bytes := X64.encoding w r v u
    let a := X64.Code.mk w r (.literal v)
    let b := X64.Code.mk w r (.unary u)
    cpu.stopped = false → X64.fetch cpu.mem cpu.rip bytes.length = bytes →
    table cpu.rip = some ⟨.inr a, a.bytes, none⟩ →
    table (cpu.rip + BitVec.ofNat 64 a.bytes.length) = some ⟨.inr b, b.bytes, some site⟩ →
    ∃ t, Steps (CpuRule.machine ((X64.mixed p).actual table)) s
      [.tau, .vis (.fence i .compilerBarrier)] t ∧ (t.cpus i).control = (s.cpus i).control := by
  intro cpu bytes a b live image first last
  obtain ⟨z, _, steps, _⟩ := (X64.effect w r v u rfl).2.2 site s i table live image first last
  refine ⟨replaceCpu s i { s.cpus i with arch := z }, ?_, ?_⟩
  · simpa [Solver.Isa.marker, mem] using steps
  · simp [replaceCpu]

open Solver.Core Solver.Isa Solver.Machine.Arch.X86 in
theorem divideTrap {p : Platform} (k : Wide.Code) (site : EnvSpec.Asm.Site)
    (gate : CpuId → State → Gate) (i : CpuId) (c d : CpuState (platform p)) (l : Label)
    (bad : k.result (c.arch : State).isa = none)
    (step : (k.entry site gate).actual i c l d) :
    mapTrace Jit.Block.visible [l] = [.vis (.exceptionEnter i 0 0)] ∧
    l ≠ marker site i ∧ d.control = c.control := by
  obtain ⟨rfl, noMarker, _, _, _, _, _, _, ctrl⟩ := k.precise site gate i c d l bad step
  exact ⟨rfl, noMarker, ctrl⟩

open Solver.Core Solver.Isa Solver.Isa.Jit.Continuation Solver.Machine.Arch.X86 in
theorem syscallTrace {p : Platform} (cfg : Config) (site : EnvSpec.Asm.Site)
    (i : CpuId) (table : FamilyTable (platform p)) (env : MachineSemantics (platform p))
    {s t : MachineState (platform p)} {tr : Trace}
    (first : table ((s.cpus i).arch : State).isa.rip = some (Syscall.link p cfg).call)
    (start : (Syscall.link p cfg).call.ready (s.cpus i).arch)
    (body : Steps ((Syscall.link p cfg).machine table env)
      (Link.put (Syscall.link p cfg).call i s) tr t)
    (last : table ((t.cpus i).arch : State).isa.rip = some (Syscall.link p cfg).exit)
    (done : (Syscall.link p cfg).exit.ready (t.cpus i).arch)
    (rcx : ((t.cpus i).arch : State).isa.regs.get .rcx =
      (syscall (s.cpus i).arch).isa.regs.get .rcx)
    (r11 : ((t.cpus i).arch : State).isa.regs.get .r11 =
      (syscall (s.cpus i).arch).isa.regs.get .r11) :
    let a : State := (s.cpus i).arch
    let u := Link.put (Syscall.link p cfg).exit i t
    let b : State := (u.cpus i).arch
    Steps (marked ((Syscall.link p cfg).machine table env) site i) s
      (.vis (.syscallEnter i (a.isa.regs.get .rax).toNat) ::
        (tr ++ siteTrace site i (.vis (.syscallReturn i)))) u ∧
    b.isa.rip = a.isa.rip + 2 ∧ deliverable b = irqEnabled a ∧
    b.isa.regs.get .rax = ((t.cpus i).arch : State).isa.regs.get .rax := by
  obtain ⟨path, pc, _⟩ := (Syscall.link p cfg).replay table env site i first start body last done
    (by simp only [Link.put, replaceCpu, ite_true]; exact rcx)
  refine ⟨path, pc, ?_⟩
  simp only [Link.put, replaceCpu, ite_true]
  refine ⟨(Syscall.exit_frame (t.cpus i).arch).2.2.2.1.trans ?_, rfl⟩
  rw [r11, ← (Syscall.exit_frame (syscall (s.cpus i).arch)).2.2.2.1]
  simpa only [deliverable, (Syscall.exit_frame _).2.1, Bool.not_false, Bool.and_true] using
    (syscall_return (s.cpus i).arch).2.2.2.2

open Solver.Isa.Syscall Solver.Machine.Arch.X86 in
theorem rejectReturn (p : Solver.Core.Platform) (cfg : Config) (a : State)
    (bad : X86.canonical (a.isa.regs.get .rcx) = false) :
    ¬(link p cfg).exit.ready a := by
  intro h
  cases bad.symm.trans h.2.2.2.2

open Solver.Core Solver.Isa Solver.Machine.Arch.X86.Broadcast in
theorem broadcastTrace {p : Platform} (cfg : Policy p) (sites : Broadcast.Sites)
    (table : Jit.Expansion.X64.Table) (checked : (Jit.Expansion.X64.mixed (base p)).Checked table)
    (s u t : World p) (start finish : EnvSpec.Asm.Site) (i j : CpuId) (x : VirtAddr)
    (tr : Trace) (target : j < cfg.count)
    (hit : cfg.selects (request (s.cpus i).arch) j x = true) :
    let cpu := ((s.cpus i).arch : Solver.Machine.Arch.X86.State).isa
    let M := CpuRule.interleave ((Jit.Expansion.X64.mixed (base p)).actual table)
      (Broadcast.hardware cfg sites table)
    Broadcast.bound sites table cpu.rip .invlpgb start →
    Jit.X64.fetch cpu 3 = Code.invlpgb.bytes → ready cfg s i .invlpgb →
    Steps M (issue cfg s i .invlpgb) tr u →
    Broadcast.bound sites table ((u.cpus i).arch : Solver.Machine.Arch.X86.State).isa.rip
      .tlbsync finish →
    M.step u (.vis (.fence i .compilerBarrier)) t →
    Steps M s (marker start i :: (tr ++ [.vis (.fence i .compilerBarrier)])) t ∧
      ((t.cpus j).tlb : Solver.Machine.Arch.X86.Tlb) x = none ∧ cfg.drained u i := by
  intro cpu M first fetch ok path last sync
  have launch := (Broadcast.effect .invlpgb rfl).2 cfg sites table start s i
    (id : X86.GPR → X86.GPR) id first fetch ok
  exact ⟨.step (Or.inr launch.1) (path.trans (.single sync)),
    Broadcast.completed cfg sites table (Jit.Expansion.X64.mixed (base p))
      checked (fun _ => rfl) target hit path last sync⟩

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``syscallTrace, ``rejectReturn, ``divideTrap, ``groupedTrace, ``literalTrace,
      ``recover, ``jitProgress, ``jitTrace, ``x86Append, ``armAdd, ``bpfAdd, ``reserveResult, ``cpuidTrace,
      ``frameRequired, ``rejectNewSlot, ``maskSafe, ``armNopTrace, ``portTrace, ``writeBaseTrace,
      ``shortIdt, ``noEarlyFence, ``armInterruptTrace, ``maskedHalt, ``armPair, ``writeKey,
      ``counterTrace, ``refusedWrite, ``setGeneralDetect, ``armSequence, ``noPartialStore, ``assemblyFetch,
      ``broadcastTrace, ``bootReturn] do
    unless Klean.constantOk env n do
      throwError "AxiomGate rejected {n}"

end Consumer
