import Solver.Machine.Bus

/-! A sampled read against a pending posted write. The sample is an
arbitrary byte proposed by a nondeterministic status register; the access
must still wait for the fifo to empty and leaves it empty. -/
namespace Tests.BusReadQueue
open Solver.Machine

def status : Register := ⟨.pio, 0x3fd, 1, 0, false, false, false, true⟩
def data : Register := ⟨.pio, 0x3f8, 1, 0, false, false, true, false⟩

def cfg : DeviceConfig where
  name := "sampled status"
  registers := [status, data]
  dmaFirst := 0
  dmaLast := 0
  dmaRead := false
  dmaWrite := false
  vector := 0
  completionBeforeIrq := false
  resettable := false
  cancellable := false

def writeAccess : Bus.Access := ⟨.pio, data.address, 1, 42, true⟩
def sample : Bus.Access := ⟨.pio, status.address, 1, 17, false⟩
def ready : Bus.Access := ⟨.pio, status.address, 1, 1, false⟩

theorem valid : cfg.validBank = true := by decide

theorem posted : Bus.issue cfg.spec cfg.initial [] writeAccess =
    some (cfg.initial, [(data, 42)]) :=
  Bus.posted_invisible cfg.spec cfg.initial [] writeAccess data (by decide) (by decide)
    rfl rfl

theorem found : cfg.spec.addressMap.find? (fun x =>
    x.address == sample.addr && x.space == sample.space && x.width == sample.width) =
    some status := by decide

theorem found_ready : cfg.spec.addressMap.find? (fun x =>
    x.address == ready.addr && x.space == ready.space && x.width == ready.width) =
    some status := by decide

/-- An arbitrary read sample cannot pass a single pending posted write. -/
theorem blocked : Bus.issue cfg.spec cfg.initial [(data, 42)] sample = none := by
  cases h : Bus.issue cfg.spec cfg.initial [(data, 42)] sample with
  | none => rfl
  | some p =>
    obtain ⟨t, q'⟩ := p
    obtain ⟨empty, _⟩ := Bus.read_empty (d := cfg.spec) (a := sample) rfl h
    exact absurd empty (by decide)

/-- The same for a sample the register might accept once drained. -/
theorem blocked_ready : Bus.issue cfg.spec cfg.initial [(data, 42)] ready = none := by
  cases h : Bus.issue cfg.spec cfg.initial [(data, 42)] ready with
  | none => rfl
  | some p =>
    obtain ⟨t, q'⟩ := p
    obtain ⟨empty, _⟩ := Bus.read_empty (d := cfg.spec) (a := ready) rfl h
    exact absurd empty (by decide)

/-- With one drained write the nondeterministic sample is accepted and the
queue stays empty. -/
theorem after_drain :
    Bus.issue cfg.spec (DeviceConfig.write cfg.initial data 42) [] sample =
      some (DeviceConfig.write cfg.initial data 42, []) :=
  (Bus.read_iff_spec (d := cfg.spec) (a := sample) (r := status) found
    (fit := by decide) (rd := rfl)).mpr ⟨rfl, rfl, by rfl⟩

end Tests.BusReadQueue
