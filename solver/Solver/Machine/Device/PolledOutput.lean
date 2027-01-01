import Solver.Machine.DMA

/-! Synchronous polling on a port or memory-mapped register pair.
The observable is a sequence of accepted bus requests. -/
namespace Solver.Machine.PolledOutput
open Solver.Core

/-- A port number is exactly 16 bits. MMIO addresses retain all 64 bits. -/
inductive Registers where
  | pio (data status : UInt16)
  | mmio (data status : UInt64)

structure Config where
  registers : Registers
  mask : UInt8

def Config.space (c : Config) : Space :=
  match c.registers with
  | .pio .. => .pio
  | .mmio .. => .mmio

def Config.data (c : Config) : UInt64 :=
  match c.registers with
  | .pio addr _ => addr.toUInt64
  | .mmio addr _ => addr

def Config.status (c : Config) : UInt64 :=
  match c.registers with
  | .pio _ addr => addr.toUInt64
  | .mmio _ addr => addr

def Config.valid (c : Config) : Bool := c.data != c.status && c.mask != 0

def Config.bank (c : Config) : DeviceConfig where
  name := "polled byte stream"
  registers := [⟨c.space, c.status, 1, 0, false, false, false, true⟩,
                ⟨c.space, c.data, 1, 0, false, false, false, false⟩]
  dmaFirst := 0
  dmaLast := 0
  dmaRead := false
  dmaWrite := false
  vector := 0
  completionBeforeIrq := false
  resettable := false
  cancellable := false

def Config.ready (c : Config) (v : UInt8) : Bool := v &&& c.mask != 0

def poll (c : Config) (v : UInt8) : Bus.Access := ⟨c.space, c.status, 1, v.toUInt64, false⟩
def send (c : Config) (b : UInt8) : Bus.Access := ⟨c.space, c.data, 1, b.toUInt64, true⟩

/-- A busy sample consumes no payload. Stop when either input runs out. -/
def trace (c : Config) (i : CpuId) (d : DeviceId) : List UInt8 → List UInt8 → Trace
  | v :: vs, b :: bs => .vis ((poll c v).event i d) ::
      (if c.ready v then .vis ((send c b).event i d) :: trace c i d vs bs
       else trace c i d vs (b :: bs))
  | _, _ => []

/-- Port events identify the destination by port alone. MMIO events
additionally carry a device id. Both must come from the selected CPU. -/
def output (c : Config) (i : CpuId) (d : DeviceId) (l : Label) : Option UInt8 :=
  match c.registers, l with
  | .pio addr _, .vis (.portOut j a 1 v) =>
      if j == i && a == addr then some v.toUInt8 else none
  | .mmio addr _, .vis (.mmioWrite j k a 1 v) =>
      if j == i && k == d && a == addr then some v.toUInt8 else none
  | _, _ => none

def observe (c : Config) (i : CpuId) (d : DeviceId) (tr : Trace) : List UInt8 :=
  tr.filterMap (output c i d)

variable (c : Config) (i : CpuId) (d : DeviceId)

private theorem skip (v : UInt8) :
    output c i d (.vis ((poll c v).event i d)) = none := by
  rcases c with ⟨_ | _, _⟩ <;> rfl

private theorem emit (b : UInt8) :
    output c i d (.vis ((send c b).event i d)) = some b := by
  rcases c with ⟨_ | _, _⟩ <;> simp [output, send, Config.space, Config.data, Bus.Access.event]

theorem observed (vs bs : List UInt8) :
    observe c i d (trace c i d vs bs) = bs.take (vs.countP c.ready) := by
  unfold observe
  induction vs generalizing bs with
  | nil => simp [trace]
  | cons v vs ih =>
    cases bs with
    | nil => simp [trace]
    | cons b bs => cases h : c.ready v <;> simp [trace, h, skip, emit, ih]

theorem complete (vs bs : List UInt8) (enough : bs.length ≤ vs.countP c.ready) :
    observe c i d (trace c i d vs bs) = bs := by
  rw [observed, List.take_of_length_le enough]

private theorem same : (c.space == c.space) = true := by cases c.space <;> rfl

theorem valid_bank (ok : c.valid = true) : c.bank.validBank = true := by
  have ne : c.status ≠ c.data := by simp [Config.valid] at ok; exact Ne.symm ok.1
  simp [Config.bank, DeviceConfig.validBank, Register.fits, List.find?, same, beq_eq_false_iff_ne.mpr ne]

theorem read (s : Bank) (v : UInt8) :
    Bus.issue c.bank.spec s [] (poll c v) = some (s, []) := by
  have fit : v.toNat < 256 := v.toBitVec.isLt
  simp [Bus.issue, Config.bank, DeviceConfig.spec, Register.fits, DeviceConfig.read,
    poll, same, guard, fit]

theorem write (ok : c.valid = true) (s : Bank) (b : UInt8) :
    ∃ t, Bus.issue c.bank.spec s [] (send c b) = some (t, []) := by
  have fit : b.toNat < 256 := b.toBitVec.isLt
  have ne : c.status ≠ c.data := by simp [Config.valid] at ok; exact Ne.symm ok.1
  simp [Bus.issue, Config.bank, DeviceConfig.spec, Register.fits, List.find?,
    send, same, guard, fit, ne]

variable {p : Platform}

private theorem issue (s : DMA.State p c.bank.spec) (empty : s.bus d = [])
    (a : Bus.Access) (accepted : ∃ t, Bus.issue c.bank.spec (s.devices d) [] a = some (t, [])) :
    ∃ t, (DMA.machine p c.bank.spec).step s (.vis (a.event i d)) t ∧
      t.bus d = [] ∧ t.memory = s.memory := by
  obtain ⟨bank, hit⟩ := accepted
  refine ⟨_, DMA.Step.io s i d a bank [] ?_, by simp [DMA.update], rfl⟩
  rw [empty, hit]

/-- Realize the entire schedule on the same device and machine state.
Only the selected queue must start empty. Samples describe what the
environment returns, with no fairness or eventual readiness assumption. -/
theorem execute (ok : c.valid = true) (vs bs : List UInt8)
    (s : DMA.State p c.bank.spec) (empty : s.bus d = []) :
    ∃ t, Steps (DMA.machine p c.bank.spec) s (trace c i d vs bs) t ∧
      t.bus d = [] ∧ t.memory = s.memory := by
  induction vs generalizing bs s with
  | nil => exact ⟨s, .refl _, empty, rfl⟩
  | cons v vs ih =>
    cases bs with
    | nil => exact ⟨s, .refl _, empty, rfl⟩
    | cons b bs =>
      obtain ⟨u, rd, drained, mem⟩ := issue c i d s empty (poll c v) ⟨_, read c _ v⟩
      rw [trace]
      split
      · obtain ⟨w, wr, clear, sameMem⟩ := issue c i d u drained (send c b) (write c ok _ b)
        obtain ⟨t, rest, done, keep⟩ := ih bs w clear
        exact ⟨t, .step rd (.step wr rest), done, keep.trans (sameMem.trans mem)⟩
      · obtain ⟨t, rest, done, keep⟩ := ih (b :: bs) u drained
        exact ⟨t, .step rd rest, done, keep.trans mem⟩

end Solver.Machine.PolledOutput
