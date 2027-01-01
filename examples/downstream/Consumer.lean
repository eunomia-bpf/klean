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

open Solver.Core Solver.Isa Solver.Isa.Jit Solver.Machine.Arch.X86 in
/-- A denied element in a mixed table has only a fault transition.
The scalar table has priority, so its absence at this PC is required. -/
theorem repeatFault {p : Platform} (scalar : FamilyTable X64.Code)
    (ok : (X64.backend p).Checked scalar) (strings : FamilyTable Repeat.Code)
    (pol : Repeat.Policy) (other : Dispatch.Lookup (platform p))
    (i : CpuId) (c d : CpuState (platform p)) (l : Label)
    (k : Repeat.Code) (site : EnvSpec.Asm.Site) (va : VirtAddr) (code : X86.Val)
    (miss : scalar (c.arch : State).isa.rip = none)
    (hit : strings (c.arch : State).isa.rip = some ⟨k, Repeat.bytes k, some site⟩)
    (live : (c.arch : State).isa.stopped = false)
    (fetch : X64.fetch (c.arch : State).isa (Repeat.bytes k).length = Repeat.bytes k)
    (more : Repeat.count c.arch ≠ 0)
    (deny : Repeat.denied pol k c.arch c.tlb = some (va, code)) :
    let table := (X64.backend p).dispatch scalar ok (Repeat.lookup strings pol other)
    Dispatch.issue table Dispatch.Entry.actual i c l d ↔
      l = .vis (.exceptionEnter i 14 code.toNat.toUInt64) ∧
      d = { c with arch := pageFault c.arch (pol.gate c.arch) va code } := by
  have absent : ¬ (X64.backend p).actual scalar i c l d := by
    rintro ⟨row, ⟨found, _⟩, _⟩
    cases miss.symm.trans found
  have skip : scalar ((X64.backend p).observe c.arch).pc = none := miss
  dsimp only
  rw [Backend.dispatch_iff, Repeat.issue_iff strings pol other site k _ i c d l hit]
  simp [absent, skip, fetch, Repeat.rule, live, more, deny]

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``repeatFault, ``divideTrap, ``groupedTrace, ``literalTrace,
      ``recover, ``jitProgress, ``jitTrace, ``x86Append, ``armAdd, ``bpfAdd, ``reserveResult, ``cpuidTrace,
      ``frameRequired, ``rejectNewSlot, ``maskSafe, ``armNopTrace, ``portTrace, ``writeBaseTrace,
      ``shortIdt, ``noEarlyFence, ``armInterruptTrace, ``maskedHalt, ``armPair, ``writeKey,
      ``counterTrace, ``refusedWrite, ``setGeneralDetect, ``armSequence, ``noPartialStore] do
    unless Klean.constantOk env n do
      throwError "AxiomGate rejected {n}"

end Consumer
