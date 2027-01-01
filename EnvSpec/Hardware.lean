import Lake.Toml
import Solver.Machine.Device

namespace EnvSpec.Hardware
open Solver.Machine Lake.Toml Lean

private def fields (t : Table) (keys : List Name) : Except String Unit := do
  for (k, _) in t.items do
    unless keys.contains k do throw s!"unexpected key {k}"

private def table (t : Table) (k : Name) : Except String Table := do
  let some (.table _ v) := t.find? k | throw s!"missing table {k}"
  return v

private def flag (t : Table) (k : Name) : Except String Bool := do
  let some (.boolean _ v) := t.find? k | throw s!"expected boolean {k}"
  return v

private def number (t : Table) (k : Name) : Except String UInt64 := do
  let some (.integer _ v) := t.find? k | throw s!"expected integer {k}"
  unless v ≥ 0 && v.toNat < 2^64 do throw s!"out of range {k}"
  return v.toNat.toUInt64

private def register (t : Table) : Except String Register := do
  fields t [`space, `address, `width, `reset, `r2c, `w1c, `posted, `nondeterministic]
  let space ← match t.find? `space with
    | some (.string _ "mmio") => pure Space.mmio
    | some (.string _ "pio") => pure Space.pio
    | _ => throw "expected mmio or pio"
  let r : Register := {
    space
    address := ← number t `address
    width := (← number t `width).toNat
    reset := ← number t `reset
    r2c := ← flag t `r2c
    w1c := ← flag t `w1c
    posted := ← flag t `posted
    nondeterministic := ← flag t `nondeterministic }
  unless r.fits r.reset && r.address.toNat + r.width ≤ (if space == .pio then 2^16 else 2^64)
    do throw "invalid register extent or reset value"
  return r

/-- Standalone device pack. Widths are in bytes and DMA endpoints are inclusive. -/
private def parseConfig (root : Table) : Except String DeviceConfig := do
  fields root [`device, `registers, `protocol]
  let dev ← table root `device
  fields dev [`name, `dma_first, `dma_last, `dma_read, `dma_write]
  let some (.string _ name) := dev.find? `name | throw "missing name"
  let first ← number dev `dma_first
  let last ← number dev `dma_last
  if name.trimAscii.isEmpty || first > last then throw "invalid name or DMA interval"
  let protocol ← table root `protocol
  fields protocol [`irq, `reset, `cancel]
  let irq ← table protocol `irq
  fields irq [`vector, `completion_before_irq]
  let regs ← table root `registers
  let mut registers : List Register := []
  for (k, _) in regs.items do
    let r ← register (← table regs k)
    if registers.any (fun s => r.space == s.space &&
        r.address.toNat < s.address.toNat + s.width &&
        s.address.toNat < r.address.toNat + r.width) then
      throw s!"overlapping register {k}"
    registers := r :: registers
  return {
    name, registers, dmaFirst := first, dmaLast := last
    dmaRead := ← flag dev `dma_read
    dmaWrite := ← flag dev `dma_write
    vector := (← number irq `vector).toNat
    completionBeforeIrq := ← flag irq `completion_before_irq
    resettable := ← flag protocol `reset
    cancellable := ← flag protocol `cancel }

def decode (root : Table) : Except String DeviceConfig :=
  match parseConfig root with
  | .error msg => .error msg
  | .ok cfg => if cfg.validBank then .ok cfg else .error "invalid register bank"

theorem decode_valid {root : Table} {cfg : DeviceConfig} (h : decode root = .ok cfg) :
    cfg.validBank = true := by
  unfold decode at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

def load (path : System.FilePath) : IO DeviceConfig := do
  let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  match ← (loadToml input).toBaseIO with
  | .error _ => throw (IO.userError s!"invalid TOML in {path}")
  | .ok root =>
    match decode root with
    | .ok cfg => return cfg
    | .error msg => throw (IO.userError s!"{path} {msg}")

end EnvSpec.Hardware
