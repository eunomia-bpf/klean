import Solver.Machine.Interrupt.Shadow
import Solver.Certificate.LinkedPort

/-! Project linked scalar I/O at link addresses under controller and memory interference
to accepted requests on one register bank. Output means issue, including
posted writes. It makes no assertion about physical delivery or progress. -/
namespace Solver.Machine.Interrupt.PortTrace
open Solver.Core Solver.Machine.Image Solver.Binary.Artifact
open Solver.Certificate.LinkedPort
open Arch.X86.PortIO (Instruction)

structure Site where
  pc : Nat
  raw : List UInt8
  op : Instruction

def Bound (sites : List Site) (m : PhysicalMemory) : Prop :=
  ∀ x ∈ sites, fetch m x.pc x.raw.length = x.raw ∧ decode x.raw = some x.op

abbrev root (p : Platform) (k : Shadow.Context) := platform (Memory.platform p k.order)
abbrev World (p : Platform) (k : Shadow.Context) := Shadow.world (base p) k
abbrev State (p : Platform) (k : Shadow.Context) := MachineState (World p k)

variable {p : Platform} {k : Shadow.Context} {i d : Nat} {cfg : DeviceConfig}
  {s t : State p k} {l : Label} {sites : List Site} {x : Site}

theorem retirement (bound : Bound sites s.memory) (mem : x ∈ sites)
    (ready : Ready (p := root p k) s i x.pc) :
    ∀ l t, (Solver.Certificate.LinkedPort.machine (root p k) cfg i d x.pc x.raw.length).step s l t ↔
      Exchange (p := root p k) cfg i d x.op s l t := by
  obtain ⟨bytes, dec⟩ := bound x mem
  intro l t
  simp only [Solver.Certificate.LinkedPort.machine, ready.1, ready.2.1, ready.2.2, bytes, dec,
    true_and]

def access : Label → Option Bus.Access
  | .vis (.portIn _ a z v) => some ⟨.pio, a.toUInt64, z, v, false⟩
  | .vis (.portOut _ a z v) => some ⟨.pio, a.toUInt64, z, v, true⟩
  | _ => none

def output (port : UInt16) (a : Bus.Access) : Option UInt8 :=
  if a.write && a.addr == port.toUInt64 && a.width == 1 then some a.value.toUInt8 else none

def bytes (port : UInt16) (tr : Trace) : List UInt8 :=
  tr.filterMap fun l => (access l).bind (output port)

/-- Replay sampled reads as well as writes. A blocked poll or write fails
the entire replay, including any subsequent output. -/
def play (cfg : DeviceConfig) (port : UInt16) (b : Bank) (q : Bus.Queue) :
    Trace → Option (Bank × Bus.Queue × List UInt8)
  | [] => some (b, q, [])
  | l :: tr => do
    match access l with
    | none => play cfg port b q tr
    | some a =>
      let (next, fifo) ← Bus.issue cfg.spec b q a
      let (last, rest, data) ← play cfg port next fifo tr
      return (last, rest, (output port a).toList ++ data)

/-- Other instructions use the shared byte decoder and local ISA data.
At a certified port PC only the register-bank rule can retire. -/
def ordinary (sites : List Site) : Solver.Binary.Select := fun m pc op =>
  (∀ x ∈ sites, x.pc ≠ pc) ∧ ∃ code, Solver.Binary.fromBytes code m pc op

def machine (p : Platform) (k : Shadow.Context) (cfg : DeviceConfig) (d : Nat)
    (sites : List Site) : MachineSemantics (World p k) where
  step s l t :=
    Step (Shadow.ports (base p) k) s l t ∨
    (Memory.Step (platform (Arch.X86.platform (base p))) k.order s l t ∧ Bound sites t.memory) ∨
    (Solver.Binary.machine (platform (Memory.platform (base p) k.order)) (ordinary sites)).step s l t ∨
    ∃ i x, x ∈ sites ∧ i < k.count ∧ k.order.online i ∧
      (Solver.Certificate.LinkedPort.machine (root p k) cfg i d x.pc x.raw.length).step s l t

def Accepted (cfg : DeviceConfig) (d : Nat) (s : State p k) (l : Label) (t : State p k) : Prop :=
  match access l with
  | none => t.devices d = s.devices d ∧ t.bus = s.bus
  | some a => Bus.issue cfg.spec (s.devices d) s.bus a = some (t.devices d, t.bus)

private theorem memory_frame {q : Platform} {m : Memory.MemoryModel} {a b : Memory.State q m}
    (h : Memory.Step q m a l b) :
    access l = none ∧ b.devices = a.devices ∧ b.bus = a.bus := by
  cases h <;> try exact ⟨rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl⟩
  · unfold Memory.issue
    split <;> exact ⟨rfl, rfl, rfl⟩

theorem transfer (bound : Bound sites s.memory) (h : (machine p k cfg d sites).step s l t) :
    Bound sites t.memory ∧ Accepted cfg d s l t := by
  rcases h with irq | ⟨mem, keep⟩ | cpu | ⟨i, x, member, _, _, h⟩
  · cases irq <;> exact ⟨bound, rfl, rfl⟩
  · refine ⟨keep, ?_⟩
    obtain ⟨skip, dev, queue⟩ := memory_frame mem
    simp only [Accepted, skip, dev, queue, and_self]
  · obtain ⟨i, op, _, _, rfl, rfl⟩ := cpu
    cases op <;> exact ⟨bound, rfl, rfl⟩
  · have ready : Ready (p := root p k) s i x.pc := ⟨h.1, h.2.1, h.2.2.1⟩
    have iff := retirement (cfg := cfg) (d := d) bound member ready
    obtain ⟨v, b, q, issued, rfl, rfl⟩ := (iff _ _).mp h
    have visible (op : Instruction) (a : Arch.X86.State) :
        access (.vis (op.event i a v)) = some (request op a v) := by
      cases op with
      | mk dir w imm => cases dir <;> rfl
    refine ⟨bound, ?_⟩
    simp only [Accepted, visible, finish, replaceCpu, update]
    exact issued

theorem ordered {tr : Trace} (bound : Bound sites s.memory)
    (run : Steps (machine p k cfg d sites) s tr t) (port : UInt16) :
    play cfg port (s.devices d) s.bus tr = some (t.devices d, t.bus, bytes port tr) := by
  induction run with
  | refl => rfl
  | @step a b z e tr step _ ih =>
    obtain ⟨keep, ok⟩ := transfer bound step
    specialize ih keep
    unfold Accepted at ok
    cases h : access e with
    | none =>
      rw [h] at ok
      simp only [play, h, ← ok.1, ← ok.2]
      simpa [bytes, h] using ih
    | some req =>
      rw [h] at ok
      simp [play, h, ok, Option.bind, ih]
      cases out : output port req <;> simp [bytes, h, out] <;> rfl

def contract (cfg : DeviceConfig) (d : Nat) (sites : List Site) (s : State p k) :
    Contract (World p k) where
  pre u := Bound sites u.memory
  post u := Bound sites u.memory ∧
    (cfg.validBank = true → Bus.Valid cfg (s.devices d) s.bus → Bus.Valid cfg (u.devices d) u.bus)
  rely _ _ := True
  guarantee u v := ∃ l, Accepted cfg d u l v
  traceSafe tr := ∀ port, ∃ b q, play cfg port (s.devices d) s.bus tr = some (b, q, bytes port tr)

theorem satisfied (bound : Bound sites s.memory) :
    ContractSatisfied (machine p k cfg d sites) s (contract cfg d sites s) := by
  have inv : ∀ u, Reachable (machine p k cfg d sites) s u → (contract cfg d sites s).post u := by
    refine Reachable.invariant_induction (Inv := (contract cfg d sites s).post)
      ⟨bound, fun _ h => h⟩ ?_
    intro a e b prev step
    obtain ⟨fixed, ok⟩ := transfer prev.1 step
    refine ⟨fixed, fun valid init => ?_⟩
    have good := prev.2 valid init
    unfold Accepted at ok
    split at ok
    · rw [ok.1, ok.2]
      exact good
    · exact Bus.issue_valid valid good ok
  exact ⟨bound, fun a e _ reach h => ⟨e, (transfer (inv a reach).1 h).2⟩, inv,
    fun _ _ run port => ⟨_, _, ordered bound run port⟩⟩

def Installed (f : File) (x : Site) : Prop :=
  Shadow.executable f = true ∧
  ∃ img, parse f.bytes false = some img ∧
    (∃ v : Solver.Binary.Artifact.Mapping, v.ok f ∧ v.segment f ∈ img.segments ∧
      v.base ≤ x.pc ∧ x.pc+x.raw.length ≤ v.base+v.len) ∧
    ∀ before, Bound [x] (load img before)

theorem install {f : File} {img : Image} {v : Solver.Binary.Artifact.Mapping}
    (parsed : parse f.bytes false = some img)
    (valid : v.ok f) (member : v.segment f ∈ img.segments)
    (arch : Shadow.executable f = true)
    (ext : v.base ≤ x.pc ∧ x.pc+x.raw.length ≤ v.base+v.len)
    (slice : f.slice (v.off + (x.pc-v.base)) x.raw.length = x.raw)
    (dec : decode x.raw = some x.op) :
    Installed f x := by
  refine ⟨arch, img, parsed, ⟨v, valid, member, ext⟩, ?_⟩
  intro before y hy
  obtain rfl := List.mem_singleton.mp hy
  exact ⟨(fetch_slice valid member (load_loaded (parse_check parsed) before)
    ext.1 ext.2).trans slice, dec⟩

/-- One image and one bank for the entire trace, even when successive
exchanges use different instruction addresses, widths, or CPUs. -/
def Closed (f : File) (sites : List Site) : Prop :=
  (∀ x ∈ sites, Installed f x) ∧
  ∀ pi, parse f.bytes false = some pi →
  ∀ (p : Platform) (k : Shadow.Context) (cfg : DeviceConfig) (d : DeviceId) (a : State p k),
    let start := { a with memory := load pi a.memory }
    ContractSatisfied (machine p k cfg d sites) start (contract cfg d sites start) ∧
    ∀ tr t, Steps (machine p k cfg d sites) start tr t → ∀ port,
      play cfg port (a.devices d) a.bus tr = some (t.devices d, t.bus, bytes port tr)

theorem verified {f : File} (ok : ∀ x ∈ sites, Installed f x) : Closed f sites := by
  refine ⟨ok, ?_⟩
  intro pi parsed p k cfg d a start
  have bound : Bound sites start.memory := by
    intro y hy
    obtain ⟨_, img, parseImg, _, loaded⟩ := ok y hy
    obtain rfl := Option.some.inj (parseImg.symm.trans parsed)
    exact loaded a.memory y (.head _)
  exact ⟨satisfied bound, fun _ _ run => ordered (s := start) bound run⟩

end Solver.Machine.Interrupt.PortTrace
