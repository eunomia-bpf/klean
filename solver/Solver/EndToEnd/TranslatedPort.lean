import Solver.Certificate.LinkedPort
import Solver.EndToEnd.TranslatedBlock

/-! Scalar port exchanges fetched through the instruction TLB. An instruction
boundary is a proposal. Only bytes from the physical load map are decoded.
The bus observes accepted requests, independently of external delivery. -/
namespace Solver.EndToEnd.TranslatedPort
open Solver.Core Solver.Machine Solver.Machine.Image Solver.Machine.Relocation
open Solver.Machine.Arch.X86.PortIO Solver.Binary.Artifact
open Solver.Certificate.LinkedPort (System arch Ready Exchange)
open TranslatedBlock (Maps readText read_mapped mapping cold region relocated)

variable {p : Platform} {s t : System p} {i d pc pa n : Nat} {pt : PageTable}
  {op : Instruction} {cfg : DeviceConfig} {bs : List UInt8} {m : PhysicalMemory}

def cache (s : System p) (i : CpuId) : Tlb := fun v => (s.cpus i).tlb v.addr

def fill (s : System p) (i : CpuId) (c : Tlb) : System p :=
  replaceCpu s i { s.cpus i with tlb := fun a => c ⟨a⟩ }

@[simp] theorem arch_fill (s : System p) (i : CpuId) (c : Tlb) :
    arch (fill s i c) i = arch s i := by simp [fill, replaceCpu, arch]; rfl

/-- Fetch failure and unknown instructions are unconstrained. The contract
therefore needs a successful effective mapping even on a warm start. -/
def machine (p : Platform) (pt : PageTable) (cfg : DeviceConfig) (i d pc n : Nat) :
    MachineSemantics (Arch.X86.platform (Certificate.LinkedPort.base p)) where
  step s l t := Ready s i pc ∧
    match readText pt s.memory (cache s i) (arch s i).isa.rip.toNat n with
    | none => True
    | some (raw, c) =>
      match Certificate.LinkedPort.decode (raw.map UInt8.ofBitVec) with
      | none => True
      | some a => Exchange cfg i d a (fill s i c) l t

def Retires (pt : PageTable) (cfg : DeviceConfig) (i d pc n : Nat) (op : Instruction)
    (s : System p) : Prop :=
  ContractSatisfied (machine p pt cfg i d pc n) s (Certificate.LinkedPort.contract cfg i d pc op s) ∧
  ∃ c, readText pt s.memory (cache s i) pc n = some (op.bytes, c) ∧
    ∀ l t, (machine p pt cfg i d pc n).step s l t ↔ Exchange cfg i d op (fill s i c) l t

theorem verified (ready : Ready s i pc) (dec : Certificate.LinkedPort.decode bs = some op)
    (enc : op.bytes = bs.map UInt8.toBitVec)
    (size : 0 < op.bytes.length ∧ op.bytes.length < 2^64)
    (maps : Maps pt (cache s i) pc pa bs.length) (bytes : fetch s.memory pa bs.length = bs) :
    Retires pt cfg i d pc bs.length op s := by
  obtain ⟨c, read⟩ := read_mapped s.memory maps
  rw [bytes] at read
  have exactStep : ∀ l t, (machine p pt cfg i d pc bs.length).step s l t ↔
      Exchange cfg i d op (fill s i c) l t := by
    intro l t
    have back (bs : List UInt8) : (bs.map UInt8.toBitVec).map UInt8.ofBitVec = bs := by
      induction bs with
      | nil => rfl
      | cons b xs ih => exact congrArg (b :: ·) ih
    simp only [machine, ready, ready.1, read, back, dec, true_and]
  exact ⟨Certificate.LinkedPort.contract_of_exchange ready size (fun _ _ _ h => h.1.1)
    ⟨arch_fill .., rfl, rfl, rfl⟩ exactStep, c, by rw [enc, read], exactStep⟩

/-- A synchronous byte sink selected from the declared register bank.
The trace records requests. No physical delivery or progress is assumed. -/
def Sink (cfg : DeviceConfig) (port : UInt16) : Prop :=
  ∃ r, cfg.registers.find? (fun x =>
    x.address == port.toUInt64 && x.space == .pio && x.width == 1) = some r ∧
    r.width = 1 ∧ r.posted = false

def sample (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool) (m : PhysicalMemory)
    (c : Tlb) (a : Nat) : Option UInt8 := do
  guard (a < 2^64)
  let some b := (MMU.translate pt c ⟨a.toUInt64⟩).1 | none
  guard (allow a.toUInt64 b)
  return m b

/-- Snapshot of a virtual buffer. Adjacent bytes need not be physically
adjacent. The access policy checks the effective physical address. -/
def buffer (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool) (m : PhysicalMemory)
    (c : Tlb) (a n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun j => sample pt allow m c (a+j)

def output (i : CpuId) (port : UInt16) (b : UInt8) : Label :=
  .vis (.portOut i port 1 b.toUInt64)

/-- The caller presents one byte in AL and the destination in DX at each
invocation. Control transfer to the site is outside the instruction proof. -/
def enter (s : System p) (i pc : Nat) (port : UInt16) (b : UInt8) (c : Tlb) : System p :=
  let a := arch s i
  let cpu := { a.isa with rip := BitVec.ofNat 64 pc }
  let args := (cpu.setReg .w .rdx port.toUInt64.toBitVec).setReg .b .rax b.toUInt64.toBitVec
  replaceCpu s i { s.cpus i with arch := { a with isa := args }, tlb := fun v => c ⟨v⟩ }

abbrev byteOut : Instruction := ⟨.output, .byte, none⟩

variable {port : UInt16} {allow : VirtAddr → PhysAddr → Bool} {a : Nat}

private theorem args (s : System p) (i pc : Nat) (port : UInt16) (b : UInt8) (c : Tlb) :
    byteOut.port (arch (enter s i pc port b c) i) = port ∧
    ((arch (enter s i pc port b c) i).isa.getReg .b .rax).toNat.toUInt64 = b.toUInt64 := by
  simp only [enter, arch, replaceCpu, ite_true, Instruction.port]
  simp only [X86.Cpu.getReg_setReg_ne _ _ _ .rax .rdx _ (by decide), X86.Cpu.getReg_setReg_same,
    X86.Value.trunc_writeView]
  simp [X86.Value.trunc, X86.Size.mask, BitVec.toNat_and]
  constructor
  · apply UInt16.toNat_inj.mp
    change port.toNat &&& (2^16 - 1) = port.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt port.toNat_lt]
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
    change b.toNat &&& (2^8 - 1) = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt b.toNat_lt]

private theorem accept (sink : Sink cfg port) (bank : Bank) (b : UInt8) :
    ∃ next, Bus.issue cfg.spec bank [] ⟨.pio, port.toUInt64, 1, b.toUInt64, true⟩ =
      some (next, []) := by
  obtain ⟨r, reg, width, post⟩ := sink
  have fits : r.fits b.toUInt64 = true := by simp [Register.fits, width]; exact b.toNat_lt
  simp [Bus.issue, DeviceConfig.spec, reg, fits, post, guard]

/-- A sequence of invocations with one shared memory, TLB and device bank.
Each invocation is a concrete Core step. The source read and argument setup
are the interface to the caller, not a claim about its implementation. -/
def Calls (pt : PageTable) (allow : VirtAddr → PhysAddr → Bool) (cfg : DeviceConfig)
    (i d pc : Nat) (port : UInt16) : Nat → System p → Trace → Prop
  | _, _, [] => True
  | a, s, l :: ls => ∃ b t,
    sample pt allow s.memory (cache s i) a = some b ∧
    let c := (MMU.translate pt (cache s i) ⟨a.toUInt64⟩).2
    (machine p pt cfg i d pc 1).step (enter s i pc port b c) l t ∧
    Calls pt allow cfg i d pc port (a+1) t ls

def Live (pt : PageTable) (s : System p) (i pc pa : Nat) : Prop :=
  (arch s i).mode = .kernel ∧ (arch s i).isa.stopped = false ∧ s.bus = [] ∧
    Maps pt (cache s i) pc pa 1

private theorem cached (s : System p) (i pc : Nat) (port : UInt16) (b : UInt8) (c : Tlb) :
    cache (enter s i pc port b c) i = c := by
  funext v
  simp [cache, enter, replaceCpu]

private theorem one (live : Live pt s i pc pa) (small : pc < 2^64)
    (dec : Certificate.LinkedPort.decode (fetch s.memory pa 1) = some byteOut)
    (sink : Sink cfg port) (b : UInt8) (v : CpuVA) (d : DeviceId) :
    let c := (MMU.translate pt (cache s i) v).2
    ∃ t, (∀ l u, (machine p pt cfg i d pc 1).step (enter s i pc port b c) l u ↔
      l = output i port b ∧ u = t) ∧ Live pt t i pc pa ∧ t.memory = s.memory ∧
      ∀ w, (MMU.translate pt (cache t i) w).1 = (MMU.translate pt (cache s i) w).1 := by
  intro c
  let u := enter s i pc port b c
  have ready : Ready u i pc := by
    simp only [Ready, u, enter, arch, replaceCpu, ite_true, X86.Cpu.setReg_rip,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact ⟨trivial, live.1, live.2.1⟩
  have maps : Maps pt (cache u i) pc pa 1 := by
    intro j hj
    rw [cached, TranslatedBlock.fill_stable]
    exact live.2.2.2 j hj
  obtain ⟨z, read⟩ := read_mapped u.memory maps
  have exchange : ∀ l t, (machine p pt cfg i d pc 1).step u l t ↔
      Exchange cfg i d byteOut (fill u i z) l t := by
    intro l t
    have back : ((fetch u.memory pa 1).map UInt8.toBitVec).map UInt8.ofBitVec =
        fetch s.memory pa 1 := rfl
    simp only [machine, ready, ready.1, read, back, dec, true_and]
  have stable (w) : (MMU.translate pt z w).1 = (MMU.translate pt (cache s i) w).1 := by
    have first := maps 0 (by decide)
    have hit : MMU.translate pt (cache u i) ⟨pc.toUInt64⟩ =
        (some pa.toUInt64, (MMU.translate pt (cache u i) ⟨pc.toUInt64⟩).2) := Prod.ext first rfl
    rw [readText, hit] at read
    simp only [readText, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at read
    rw [← read.2, TranslatedBlock.fill_stable, cached, TranslatedBlock.fill_stable]
  obtain ⟨bank, accepted⟩ := accept sink (s.devices d) b
  have issued (x : X86.Val) :
      Bus.issue cfg.spec ((fill u i z).devices d) (fill u i z).bus
        (Certificate.LinkedPort.request byteOut (arch (fill u i z) i) x) = some (bank, []) := by
    rw [arch_fill]
    change Bus.issue cfg.spec (s.devices d) s.bus
      ⟨.pio, (byteOut.port (arch u i)).toUInt64, 1,
        ((arch u i).isa.getReg .b .rax).toNat.toUInt64, true⟩ = _
    rw [live.2.2.1, (args s i pc port b c).1, (args s i pc port b c).2, accepted]
  have event (x : X86.Val) : Label.vis (byteOut.event i (arch (fill u i z) i) x) =
      output i port b := by
    rw [arch_fill]
    change Label.vis (.portOut i (byteOut.port (arch u i)) 1
      ((arch u i).isa.getReg .b .rax).toNat.toUInt64) = _
    rw [(args s i pc port b c).1, (args s i pc port b c).2]; rfl
  let t := Certificate.LinkedPort.finish (fill u i z) i d byteOut 0 bank []
  have same : cache t i = z := by
    funext w
    simp [cache, t, Certificate.LinkedPort.finish, replaceCpu, fill]
  refine ⟨t, ?_, ⟨?_, ?_, rfl, ?_⟩, rfl, fun w => by rw [same, stable]⟩
  · intro l y
    rw [exchange]
    constructor
    · rintro ⟨x, bank', q, issue, rfl, rfl⟩
      rw [issued] at issue
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj issue)
      exact ⟨event x, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, bank, [], issued 0, (event 0).symm, rfl⟩
  · simp only [t, Certificate.LinkedPort.finish, arch, replaceCpu, ite_true]
    change (arch (fill u i z) i).mode = .kernel
    rw [arch_fill]; exact ready.2.1
  · simp only [t, Certificate.LinkedPort.finish, arch, replaceCpu, ite_true]
    change (arch (fill u i z) i).isa.stopped = false
    rw [arch_fill]; exact ready.2.2
  · intro j hj
    rw [same, stable]
    exact live.2.2.2 j hj

/-- For every invocation count, successful traces are exactly the bytes
of the original effective mapping, in order. A missing or denied byte,
including address wrap, rules out every trace that reaches that byte. -/
theorem stream (live : Live pt s i pc pa) (small : pc < 2^64)
    (dec : Certificate.LinkedPort.decode (fetch s.memory pa 1) = some byteOut)
    (sink : Sink cfg port) (tr : Trace) :
    Calls pt allow cfg i d pc port a s tr ↔
      (buffer pt allow s.memory (cache s i) a tr.length).map (List.map (output i port)) =
        some tr := by
  induction tr generalizing a s with
  | nil => simp [Calls, buffer]
  | cons l ls ih =>
    have split : buffer pt allow s.memory (cache s i) a (l :: ls).length =
        (sample pt allow s.memory (cache s i) a).bind fun b =>
          (buffer pt allow s.memory (cache s i) (a+1) ls.length).map (b :: ·) := by
      simp [buffer, List.range_succ_eq_map, List.mapM_map, Function.comp_def,
        Nat.add_assoc, Nat.add_comm 1]
      simp [Option.map_eq_bind]
      rfl
    rw [Calls, split]
    cases h : sample pt allow s.memory (cache s i) a with
    | none => simp
    | some b =>
      obtain ⟨t, step, next, mem, stable⟩ := one live small dec sink b ⟨a.toUInt64⟩ d
      have eq : buffer pt allow t.memory (cache t i) (a+1) ls.length =
          buffer pt allow s.memory (cache s i) (a+1) ls.length := by
        simp only [buffer, sample, mem, stable]
      have tail := ih (a := a+1) next (by rw [mem, dec])
      rw [eq] at tail
      simp [step, and_assoc, tail]
      cases buffer pt allow s.memory (cache s i) (a+1) ls.length <;> simp [eq_comm]

def Closed (pc pa : Nat) (bs : List UInt8) (op : Instruction) (m : PhysicalMemory) : Prop :=
  fetch m pa bs.length = bs ∧
  ∀ (p : Platform) (s : System p) (pt : PageTable) (cfg : DeviceConfig) (i d : Nat),
    s.memory = m →
    (Ready s i pc → Maps pt (cache s i) pc pa bs.length → Retires pt cfg i d pc bs.length op s) ∧
    (op = byteOut → Live pt s i pc pa → ∀ port, Sink cfg port → ∀ allow a tr,
      Calls pt allow cfg i d pc port a s tr ↔
        (buffer pt allow m (cache s i) a tr.length).map (List.map (output i port)) = some tr)

theorem closed (small : pc < 2^64) (dec : Certificate.LinkedPort.decode bs = some op)
    (enc : op.bytes = bs.map UInt8.toBitVec) (bytes : fetch m pa bs.length = bs) :
    Closed pc pa bs op m := by
  have size : 0 < op.bytes.length ∧ op.bytes.length < 2^64 := by
    obtain ⟨dir, width, imm⟩ := op
    cases dir <;> cases width <;> cases imm <;> simp [Instruction.bytes]
  refine ⟨bytes, ?_⟩
  intro p s pt cfg i d mem
  subst m
  refine ⟨fun ready maps => verified ready dec enc size maps bytes, ?_⟩
  rintro rfl live port sink allow a tr
  have len : bs.length = 1 := by simpa [byteOut, Instruction.bytes] using
    (congrArg List.length enc).symm
  rw [len] at bytes
  exact stream live small (by rw [bytes, dec]) sink tr

def Receipt (f : File) (pc pa : Nat) (bs : List UInt8) (op : Instruction) : Prop :=
  Maps (mapping pc pa bs.length) (fun _ => none) pc pa bs.length ∧
  ∃ vi pi, parse f.bytes false = some vi ∧ parse f.bytes true = some pi ∧
    ∀ before, fetch (load vi before) pc bs.length = bs ∧
      Closed pc pa bs op (load pi before) ∧
      ∀ fs, admissible pi fs = true → avoids (region pa bs.length) fs = true →
        Closed pc pa bs op (load (patch pi fs) before)

theorem replay {f : File} {vi pi : Image} {v r : Mapping}
    (virt : parse f.bytes false = some vi) (phys : parse f.bytes true = some pi)
    (vv : v.ok f) (vm : v.segment f ∈ vi.segments)
    (pv : r.ok f) (pm : r.segment f ∈ pi.segments)
    (ext : v.base ≤ pc ∧ pc+bs.length ≤ v.base+v.len ∧ r.base ≤ pa ∧
      pa+bs.length ≤ r.base+r.len ∧ v.off + (pc-v.base) = r.off + (pa-r.base) ∧
      pc < 2^64 ∧ pc+bs.length ≤ 2^64 ∧ pa+bs.length ≤ 2^64)
    (slice : f.slice (v.off + (pc-v.base)) bs.length = bs)
    (dec : Certificate.LinkedPort.decode bs = some op)
    (enc : op.bytes = bs.map UInt8.toBitVec) : Receipt f pc pa bs op := by
  obtain ⟨vl, vh, pl, ph, offset, small, fit, bound⟩ := ext
  refine ⟨cold fit, vi, pi, virt, phys, ?_⟩
  intro before
  have physical := fetch_slice pv pm (load_loaded (parse_check phys) before) pl ph
  rw [← offset, slice] at physical
  refine ⟨(fetch_slice vv vm (load_loaded (parse_check virt) before) vl vh).trans slice,
    closed small dec enc physical, ?_⟩
  intro fs valid clear
  exact closed small dec enc (by rw [relocated valid clear bound, physical])

end Solver.EndToEnd.TranslatedPort
