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

open Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.ProtectionKey in
theorem keyAccess :
    let a : Context := ⟨⟨{}, .kernel, fun _ => 0x400000, fun _ => 0, 0, false, []⟩, 0x80000000⟩
    let user := { a with mode := Mode.user }
    let wp := { a with cr := fun _ => 0x410000 }
    let disabled := { a with cr := fun _ => 0 }
    let ecx := { a with isa := a.isa.setReg .d .rcx 1 }
    let edx := { a with isa := a.isa.setReg .d .rdx 1 }
    ready .wrpkru disabled = false ∧ ready .rdpkru disabled = false ∧
    ready .rdpkru ecx = false ∧ ready .wrpkru ecx = false ∧
    ready .rdpkru edx = true ∧ ready .wrpkru edx = false ∧
    denied disabled 15 true = false ∧ denied a 15 true = false ∧
    denied user 15 true = true ∧ denied wp 15 true = true ∧
    denied user 15 false = false ∧ denied user 14 true = false ∧
    errorCode .user true = 0x27 ∧ errorCode .kernel false = 0x21 := by decide +kernel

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

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``recover, ``jitProgress, ``x86Append, ``armAdd, ``bpfAdd, ``reserveResult, ``cpuidTrace,
      ``frameRequired, ``rejectNewSlot, ``maskSafe, ``armNopTrace, ``portTrace, ``keyAccess, ``writeKey] do
    unless Klean.constantOk env n do
      throwError "AxiomGate rejected {n}"

end Consumer
