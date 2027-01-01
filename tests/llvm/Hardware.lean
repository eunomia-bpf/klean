import EnvSpec.Hardware
import Solver.Machine.DMA
import Solver.Llvm.Effect

open Solver.Machine Solver.Core

private def exercise (cfg : DeviceConfig) : Option Bool := do
  let d := cfg.spec
  let write : Bus.Access := ⟨.mmio, 64, 2, 15, true⟩
  let read : Bus.Access := ⟨.mmio, 64, 2, 240, false⟩
  let (posted, q) ← Bus.issue d cfg.initial [] write
  guard ((Bus.issue d posted q read).isNone && (Bus.issue d posted [] { read with width := 1 }).isNone)
  guard ((posted : Bank).value .mmio 64 == 255)
  let (s, q') ← Bus.flush d posted q
  let (cleared, _) ← Bus.issue d s q' read
  guard ((cleared : Bank).value .mmio 64 == 0)
  let _ ← Bus.issue d cleared [] ⟨.pio, 64, 1, 37, false⟩
  guard (d.dmaAllowed s 16 true && !d.dmaAllowed s 32 true)
  let io : IommuState := {
    domains := fun _ => some 1
    translations := fun _ _ => some ⟨91, true, true⟩
    iotlb := fun _ _ => none
    outstanding := [] }
  let v : DeviceVA := ⟨17⟩
  let (tx, busy) ← io.submit 0 1 v (some 42)
  let revoked := busy.unmap 1 v
  guard ((revoked.submit 0 2 v none).isSome)
  let flushed := revoked.invalidate 0 (some v)
  guard ((flushed.submit 0 2 v none).isNone && flushed.outstanding == [tx])
  guard (DMA.commit (fun _ => 0) tx 91 == 42)
  let va : CpuVA := ⟨7⟩
  let (_, cache) := MMU.translate (fun _ => some 91) (fun _ => none) va
  let tlb := MMU.shootdown (fun _ => cache) (fun c => c == 0) va
  return (MMU.translate (fun _ => none) (tlb 0) va).1 == none &&
         (MMU.translate (fun _ => none) (tlb 1) va).1 == some 91

open Klean.Llvm

private def replay : Option Scalar := do
  let r : Rt := { mem := Mem.empty, choices := fun n => 257 + n }
  let s ← applyInstr r (some "p") (.alloca (.i 16) none)
  let s ← applyInstr s none (.store (.i 16) (.reg "p") .poison 1)
  let s ← applyInstr s none (.store (.i 8) (.reg "p") (.int 8 0) 1)
  let s ← applyInstr s (some "x") (.load (.i 16) (.reg "p") 1)
  guard (s.get "x" == some .poison)
  let s ← applyInstr s (some "a") (.trunc 16 8 (.reg "x"))
  let s ← applyInstr s (some "b") (.freeze (.i 8) (.reg "a"))
  let s ← applyInstr s (some "c") (.freeze (.i 8) (.reg "a"))
  guard (s.get "b" == some (.word 1))
  s.get "c"

#guard replay == some (.word 2)
#guard evalBinary .shl { nsw := true } 8 (.word 64) (.word 1) == some .poison
#guard evalBinary .udiv { exact := true } 8 (.word 7) (.word 2) == some .poison
#guard evalBinary .udiv {} 8 (.word 7) .poison == none
#guard (finish { mem := Mem.empty } .void (.cbr .poison "a" "b")).isNone
#guard (applyInstr { mem := Mem.empty } none (.load (.i 8) .poison 1)).isNone

private def loadResponse : Bool := Id.run do
  let block : Block := ⟨"entry", [⟨some "v", .load (.i 8) (.arg 0) 1⟩], .ret (some (.reg "v"))⟩
  let f : Fn := { name := "read", params := [("p", .ptr)], ret := .i 8, blocks := [block] }
  let resolve : Effect.Resolve := fun _ p _ => if p == ptrOf 2 0 then some 91 else none
  let some (.running start) := Effect.enter f [ptrOf 2 0] { mem := Mem.empty } | return false
  let .vis (.load .normal 91 1 .none) k := Effect.next resolve start | return false
  let .running done := k (.word 42) | return false
  let .ret (.word 42) := Effect.next resolve done | return false
  return true

#guard loadResponse

namespace Linked
open Klean.Llvm.Effect.Hardware

private def base : Platform where
  archId := .custom "test"
  memoryModel := .sequential
  ArchState := Unit
  ControlState := Unit
  TlbState := Unit
  PendingState := Unit
  MemoryState := Unit
  DeviceState := Unit
  IrqState := Unit
  IommuState := Unit
  BusState := Unit

private def binding : Binding where
  locate _ ptr _ := if ptr == ptrOf 2 0 then some ⟨7⟩ else none
  decode pa := if pa == 64 || pa == 65 then some 3 else none

private def start (body : List Stmt) : Effect.Frame :=
  let block : Block := ⟨"entry", body, .ret none⟩
  ⟨{ name := "access", params := [("p", .ptr)], ret := .void, blocks := [block] },
    block, { mem := Mem.empty, args := [ptrOf 2 0], choices := fun _ => 15 }⟩

private def initial (d : DeviceSpec) (pa : PhysAddr) (f : Effect.Frame) : System base d where
  cpus := fun _ => ⟨(), .running f, fun v =>
    if 7 ≤ v.addr && v.addr < 15 then some (pa + (v.addr - 7)) else none, ()⟩
  memory := fun _ => 42
  memorySys := ⟨fun _ _ => none, fun _ => [], fun _ => false⟩
  devices := fun _ => d.init
  irq := []
  iommu := ⟨fun _ => none, fun _ _ => none, fun _ _ => none, []⟩
  bus := fun _ => []

private def reading := start [⟨some "x", .load (.i 8) (.arg 0) 1⟩]

-- Releasing without invalidating admits a real LLVM read via the stale hit.
example (d : DeviceSpec) :
    ∃ u t, Steps (machine base d binding) (initial d 91 reading) [.tau] u ∧
      DMA.Free (base := Effect.platform base) (d := d) u (fun p => p == 91) ∧
      Interleave base d binding u (.vis (.memRead 0 .normal 91 1 42 .none)) t ∧
      (t.cpus 0).control = .running { reading with
        block := { reading.block with body := [] }, rt := reading.rt.set "x" (.word 42) } := by
  refine ⟨_, _, .single (.hardware (.free (base := Effect.platform base) (d := d)
    (initial d 91 reading) (fun p => p == 91))), ?_, .cpu 0 ?_
    (.vis _ _ reading _ _ _ _ rfl rfl (.read _ 0 91 1 rfl)), ?_⟩
  · intro p hp
    simp [hp]
  · intro v _ _ _ _ _
    rfl
  · rfl

private def storeWord := start [⟨none, .store (.i 32) (.arg 0) (.int 32 0x12345678) 1⟩]

-- A release affecting only the last byte is observable through the stale hit.
example (d : DeviceSpec) :
    ∃ u t, Steps (machine base d binding) (initial d 91 storeWord) [.tau] u ∧
      DMA.Free (base := Effect.platform base) (d := d) u (fun p => p == 94) ∧
      Interleave base d binding u (.vis (.memWrite 0 .normal 91 4 0x12345678 .none)) t ∧
      u.memory 94 = 42 ∧ t.memory 94 = 0x12 ∧ t.memory 91 = 0x78 ∧ t.memory 95 = 42 := by
  refine ⟨_, _, .single (.hardware (.free (base := Effect.platform base) (d := d)
    (initial d 91 storeWord) (fun p => p == 94))), ?_, .cpu 0 (fun _ _ _ _ _ _ => rfl)
    (.vis _ _ storeWord _ _ _ _ rfl rfl (.write _ 0 91 4 0x12345678 rfl (by decide))),
    rfl, rfl, rfl, rfl⟩
  intro p hp
  simp [hp]

example : ¬ DMA.Avoids (fun p => p == 94) (.vis (.memWrite 0 .normal 91 4 0x12345678 .none)) :=
  fun h => Bool.noConfusion (h 3 (by decide))

-- The first two bytes are RAM but the last two decode as a register.
example (d : DeviceSpec) :
    routed (p := base) (d := d) binding (initial d 62 storeWord) 0 62 4 none = false := by rfl

-- A mapped miss on the final byte must wait for its own walk.
example (d : DeviceSpec) :
    let s := initial d 91 storeWord
    let u : System base d := { s with
      cpus := fun c => { s.cpus c with tlb := MMU.invlpg (s.cpus c).tlb ⟨10⟩ }
      memorySys := { s.memorySys with tables := fun _ _ => some 94 } }
    ¬ Ready (p := base) (d := d) binding u 0 := by
  intro s u ready
  have impossible : some (94 : PhysAddr) = none := ready ⟨7⟩ 4 rfl 3 (by decide) rfl
  contradiction

#guard !MMU.hitRange (fun v => some (v.addr + 1)) ⟨0xfffffffffffffffe⟩ 0xffffffffffffffff 2
#guard !MMU.hitRange (fun v => some (v.addr + 1)) ⟨0xffffffffffffffff⟩ 0 2
#guard !MMU.hitRange (fun v => some (if v.addr == 10 then 0 else v.addr + 84)) ⟨7⟩ 91 4
#guard DMA.readLE (DMA.commit (DMA.writeLE (fun _ => 0) 91 4 0x12345678)
  ⟨3, 1, ⟨17⟩, 93, some 0xab⟩) 91 4 == 0x12ab5678

private def pending (cfg : DeviceConfig) : System base cfg.spec :=
  let s := initial cfg.spec 91 reading
  { s with iommu := { (s.iommu : IommuState) with
      outstanding := [⟨3, 1, ⟨17⟩, 91, some 99⟩] } }

-- Even a full shootdown cannot substitute for draining a pending write.
example (cfg : DeviceConfig) :
    ∃ u t, Steps (machine base cfg.spec binding) (pending cfg) [.tau, .tau] u ∧
      DMA.Free (base := Effect.platform base) (d := cfg.spec) u (fun p => p == 91) ∧
      Interleave base cfg.spec binding u (.vis (.dmaCompletion 3 1)) t ∧
      u.memory 91 = 42 ∧ t.memory 91 = 99 := by
  refine ⟨_, _, .step (.hardware (.flushCaches (base := Effect.platform base) (d := cfg.spec)
    (pending cfg))) (.single (.hardware (.free _ (fun p => p == 91)))), ?_,
    .hardware (.complete _ ⟨3, 1, ⟨17⟩, 91, some 99⟩
      { cfg.initial with completions := 1, lastData := 42 } List.mem_cons_self (by rfl)), rfl, rfl⟩
  intro p hp
  simp [hp]

private def writing := start [
  ⟨some "x", .binop .add { nuw := true } 16 (.int 16 65535) (.int 16 1)⟩,
  ⟨some "y", .freeze (.i 16) (.reg "x")⟩,
  ⟨none, .store (.i 16) (.arg 0) (.reg "y") 2⟩]

-- The frozen value reaches the bus, with its exact width and device ID.
example (d : DeviceSpec) (bank : d.State) (q : Bus.Queue)
    (issued : Bus.issue d d.init [] ⟨.mmio, 64, 2, 15, true⟩ = some (bank, q)) :
    ∃ t, Steps (machine base d binding) (initial d 64 writing)
      [.tau, .tau, .vis (.mmioWrite 0 3 64 2 15)] t ∧ t.devices 3 = bank ∧ t.bus 3 = q := by
  refine ⟨_, .step (.cpu 0 ?_ (.tau _ writing _ rfl rfl))
    (.step (.cpu 0 ?_ (.tau _ _ _ rfl rfl)) (.single (.cpu 0 ?_
      (.vis _ _ _ _ _ _ _ rfl rfl
        (.io _ 0 3 ⟨.mmio, 64, 2, 15, true⟩ bank q rfl rfl issued))))), ?_⟩
  all_goals try exact fun _ _ _ _ _ _ => rfl
  · exact ⟨rfl, rfl⟩

private def done : Label := .vis (.dmaCompletion 3 1)
private def irq (cfg : DeviceConfig) : Label := .vis (.irqRaise 3 cfg.vector)

-- The same IRQ is reachable with one prior completion, without delivering it.
example (cfg : DeviceConfig) :
    ∃ t, Steps (machine base cfg.spec binding) (pending cfg) [done, irq cfg] t ∧
      t.memory 91 = 99 ∧ t.irq = [(3, cfg.vector)] ∧ (t.devices 3 : Bank).completions = 0 := by
  refine ⟨_, .step (.hardware (.complete (base := Effect.platform base) (d := cfg.spec)
    (pending cfg) ⟨3, 1, ⟨17⟩, 91, some 99⟩ { cfg.initial with completions := 1, lastData := 42 }
    List.mem_cons_self rfl)) (.single (.hardware (.raise _ 3 cfg.vector
      { cfg.initial with lastData := 42 } ⟨rfl, fun _ => Nat.zero_lt_one, rfl⟩))), rfl, rfl, rfl⟩

-- A posted MMIO write is not itself a DMA submission.
example (cfg : DeviceConfig) (ordered : cfg.completionBeforeIrq = true) (t) :
    ¬ Steps (machine base cfg.spec binding) (initial cfg.spec 64 writing)
      [.tau, .tau, .vis (.mmioWrite 0 3 64 2 15), done] t := by
  intro path
  have h := (irq_order 3 ordered path _ (List.prefix_refl _)).2
  exact Nat.not_succ_le_zero 0 h

-- A later completion cannot justify the first prefix.
example (cfg : DeviceConfig) (ordered : cfg.completionBeforeIrq = true) (t) :
    ¬ Steps (machine base cfg.spec binding) (pending cfg) [irq cfg, done] t := by
  intro path
  have h := (irq_order 3 ordered path [irq cfg] ⟨[done], rfl⟩).1
  exact Nat.not_succ_le_zero 0 h

-- Reusing a completion, or borrowing one from a different device, fails.
example (cfg : DeviceConfig) (ordered : cfg.completionBeforeIrq = true) (t) :
    ¬ Steps (machine base cfg.spec binding) (pending cfg) [done, irq cfg, irq cfg] t := by
  intro path
  have h := (irq_order 3 ordered path _ (List.prefix_refl _)).1
  exact Nat.not_succ_le_self 1 h

example (cfg : DeviceConfig) (ordered : cfg.completionBeforeIrq = true) (t) :
    ¬ Steps (machine base cfg.spec binding) (pending cfg)
      [done, .vis (.irqRaise 4 cfg.vector)] t := by
  intro path
  have h := (irq_order 4 ordered path _ (List.prefix_refl _)).1
  exact Nat.not_succ_le_zero 0 h

-- Disabling the ordering field really does permit a premature raise.
example (cfg : DeviceConfig) (off : cfg.completionBeforeIrq = false) :
    ∃ t, Steps (machine base cfg.spec binding) (pending cfg) [irq cfg] t := by
  exact ⟨_, .single (.hardware (.raise (base := Effect.platform base) (d := cfg.spec)
    (pending cfg) 3 cfg.vector cfg.initial ⟨rfl, by simp [off], rfl⟩))⟩

end Linked

def main : IO Unit := do
  let cfg ← EnvSpec.Hardware.load "tests/llvm/device.toml"
  unless exercise cfg == some true do throw (IO.userError "hardware replay failed")
  let [a] := cfg.residual cfg.spec.behavior | throw (IO.userError "missing assumption")
  unless a.kind == .deviceSpec do throw (IO.userError "wrong assumption kind")
  IO.println "device, translation, DMA, poison and effect replay passed"
