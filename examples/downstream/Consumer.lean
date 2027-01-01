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

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``recover, ``jitProgress, ``x86Append, ``armAdd, ``bpfAdd, ``reserveResult, ``cpuidTrace,
      ``frameRequired, ``rejectNewSlot, ``maskSafe, ``armNopTrace, ``portTrace,
      ``setGeneralDetect, ``armSequence] do
    unless Klean.constantOk env n do
      throwError "AxiomGate rejected {n}"

end Consumer
