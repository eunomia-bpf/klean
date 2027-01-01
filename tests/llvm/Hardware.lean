import EnvSpec.Hardware
import Solver.Machine.DMA
import Solver.Llvm.Effect

open Solver.Machine Solver.Core

private def exercise (cfg : DeviceConfig) : Option Bool := do
  guard cfg.validBank
  let some reg := cfg.registers.head? | none
  let alias := { reg with width := reg.width + 1 }
  guard (!({ cfg with registers := alias :: cfg.registers }).validBank)
  guard (!({ cfg with registers := [{ reg with width := 1, reset := 256 }] }).validBank)
  let d := cfg.spec
  let write : Bus.Access := ⟨.mmio, 64, 2, 15, true⟩
  let read : Bus.Access := ⟨.mmio, 64, 2, 240, false⟩
  guard (Bus.issue d cfg.initial [] { write with value := 65536 }).isNone
  let (posted, q) ← Bus.issue d cfg.initial [] write
  guard ((Bus.issue d posted q read).isNone && (Bus.issue d posted [] { read with width := 1 }).isNone)
  guard ((posted : Bank).value .mmio 64 == 255)
  let (_, pair) ← Bus.issue d posted q { write with value := 48 }
  let drained : Bank := Bus.drain d posted pair
  guard (drained.value .mmio 64 == 192)
  guard (Bus.issue d drained [] read).isNone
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
#guard BitCount.trailing.eval 16 [.poison, .word 0] == some .poison
#guard BitCount.leading.eval 16 [.word 65536, .word 1] == some .poison
#guard BitCount.trailing.eval 16 [.word 0, .word 0] == some (.word 16)
#guard BitCount.population.eval 64 [.word (2^64 - 1)] == some (.word 64)
#guard BitCount.population.eval 13 [.word (2^14 - 1)] == some (.word 13)
#guard BitCount.trailing.eval 16 [.word 0, .word 2] == none
#guard (BitCount.parse "llvm.ctlz.v4i32").isNone
#guard evalBinary .shl { nsw := true } 8 (.word 64) (.word 1) == some .poison
#guard evalBinary .udiv { exact := true } 8 (.word 7) (.word 2) == some .poison
#guard evalBinary .udiv {} 8 (.word 7) .poison == none
#guard (finish { mem := Mem.empty } .void (.cbr .poison "a" "b")).isNone
#guard (applyInstr { mem := Mem.empty } none (.load (.i 8) .poison 1)).isNone

#guard (Reversal.parse "llvm.bswap.i24").isNone
#guard (Reversal.parse "llvm.bitreverse.v2i32").isNone
#guard (Reversal.parse "llvm.bitreverse.i0").isNone
#guard intrinsic "llvm.bswap.i16" [0x123456] == some 0x5634
#guard intrinsic "llvm.bitreverse.i32" [1] == some 2147483648

#guard (ScalarOp.parse "llvm.fshl.v4i32").isNone
#guard (ScalarOp.parse "llvm.umin.i08").isNone
#guard (ScalarOp.parse "llvm.smax.i0").isNone
#guard (ScalarOp.parse "llvm.abs.i16.extra").isNone
#guard (ScalarOp.parse "llvm.fshr.i128").isSome
#guard intrinsic "llvm.fshr.i128" [1, 0, 1] == some (2^127)
#guard intrinsic "llvm.umin.i8" [256, 1] == some 0
#guard intrinsic "llvm.abs.i8" [128, 2] == none
#guard intrinsic "llvm.fshl.i32" [1, 2] == none
#guard intrinsic "llvm.uadd.sat.i8" [200, 100] == some 255
#guard intrinsic "llvm.usub.sat.i8" [3, 4] == some 0
#guard intrinsic "llvm.sadd.sat.i8" [127, 1] == some 127
#guard intrinsic "llvm.sadd.sat.i8" [128, 255] == some 128
#guard intrinsic "llvm.ssub.sat.i8" [0, 128] == some 127
#guard intrinsic "llvm.uadd.sat.i8" [257, 256] == some 1
#guard (ScalarOp.parse "llvm.uadd.sat.v4i32").isNone
#guard (ScalarOp.parse "llvm.ushl.sat.i32").isNone
#guard (ScalarOp.parse "llvm.umin.sat.i32").isNone
#guard !Effect.internal { mem := Mem.empty }
  (.call ⟨.fn "external", [], some (.i 32), false⟩)

-- Distinguish deferred poison from a defined zero before freeze.
private def reversePoison : Option Scalar := do
  let r : Rt := { mem := Mem.empty, choices := fun _ => 0x12345 }
  let body : List Stmt := [
    ⟨some "a", .binop .add { nuw := true } 16 (.int 16 65535) (.int 16 1)⟩,
    ⟨some "b", .call ⟨.fn "llvm.bswap.i16", [.reg "a"], some (.i 16), false⟩⟩,
    ⟨some "c", .call ⟨.fn "llvm.bitreverse.i16", [.reg "b"], some (.i 16), false⟩⟩,
    ⟨some "d", .freeze (.i 16) (.reg "c")⟩]
  let t ← Effect.runInternal r body
  guard (t.get "b" == some .poison && t.get "c" == some .poison && t.cursor == 1)
  t.get "d"

#guard reversePoison == some (.word 0x2345)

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
  memorySys := ⟨fun _ _ => none, fun _ => [], fun _ => false, fun _ => false⟩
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

private def decodeStatus : List Stmt := [
  ⟨some "y", .call ⟨.fn "llvm.bswap.i16", [.reg "x"], some (.i 16), false⟩⟩,
  ⟨some "z", .call ⟨.fn "llvm.bitreverse.i16", [.reg "y"], some (.i 16), false⟩⟩]

-- A two-byte readback through stale TLB hits drains two posted writes,
-- then clears the register. The same device still pins a DMA write.
example (cfg : DeviceConfig) (ok : cfg.validBank = true)
    (r : Register) (mmio : r.space = .mmio) (addr : r.address = 64) (width : r.width = 2)
    (det : r.nondeterministic = false) (clear : r.r2c = true)
    (found : cfg.registers.find? (fun x =>
      x.address == r.address && x.space == r.space && x.width == r.width) = some r)
    (valid : Bus.Valid cfg cfg.initial [(r, 15), (r, 48)])
    (w1c : r.w1c = true) (reset : cfg.initial.value .mmio 64 = 255) :
    let f := start (⟨some "x", .load (.i 16) (.arg 0) 2⟩ :: decodeStatus)
    let s : System base cfg.spec := { initial cfg.spec 64 f with
      iommu := (pending cfg).iommu, bus := fun _ => [(r, 15), (r, 48)] }
    ∃ t, Steps (machine base cfg.spec binding) s
      [.tau, .tau, .vis (.mmioRead 0 3 64 2 192), .tau, .tau] t ∧
      (t.devices 3 : Bank).value .mmio 64 = 0 ∧ t.bus 3 = [] ∧
      t.iommu.outstanding = [⟨3, 1, ⟨17⟩, 91, some 99⟩] ∧
      ∃ g : Effect.Frame, (t.cpus 0).control = .running g ∧ g.rt.get "z" = some (.word 3) := by
  intro f s
  have route : routed (p := base) (d := cfg.spec) binding s 0 r.address r.width (some 3) = true := by
    rw [addr, width]; rfl
  obtain ⟨t, path, pc, empty, bank, io, _⟩ := mmio_readback (p := base) (cfg := cfg)
    (s := s) (f := f) (rest := decodeStatus) (name := some "x") (bits := 16)
    (ptr := .arg 0) (align := 2) rfl rfl route mmio det found ok valid
  have val : (Bus.drain cfg.spec (s.devices 3) (s.bus 3) : Bank).value r.space r.address = 192 := by
    change (Bus.drain cfg.spec cfg.initial [(r, 15), (r, 48)] : Bank).value r.space r.address = 192
    simp [Bus.drain, DeviceConfig.spec, DeviceConfig.write, DeviceConfig.put, w1c, mmio, addr, reset]
    rfl
  rw [val, addr, width] at path
  rw [val] at pc
  let loaded := f.rt.set "x" (.word 192)
  let after := (loaded.set "y" (.word 0xc000)).set "z" (.word 3)
  have localRun := internal_steps (p := base) (d := cfg.spec) binding t 0
    { f with rt := loaded } decodeStatus [] (t := after) pc rfl
  refine ⟨_, path.trans localRun, ?_, empty, ?_,
    { f with rt := after, block := { f.block with body := [] } }, ?_, rfl⟩
  · change (t.devices 3 : Bank).value .mmio 64 = 0
    rw [bank]
    simp [clear, DeviceConfig.put, mmio, addr]
  · change t.iommu.outstanding = _
    rw [io]; rfl
  · simp [Effect.setControl, Effect.resume]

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

private def countWriting := start [
  ⟨some "x", .binop .add { nuw := true } 16 (.int 16 65535) (.int 16 1)⟩,
  ⟨some "count", .call {
    callee := .fn "llvm.cttz.i16"
    args := [.reg "x", .int 1 0], ret := some (.i 16) }⟩,
  ⟨some "y", .freeze (.i 16) (.reg "count")⟩,
  ⟨none, .store (.i 16) (.arg 0) (.reg "y") 2⟩]

-- Invalid queue entries cannot be introduced by any hardware or LLVM step.
example (cfg : DeviceConfig) (ok : cfg.validBank = true) (t dev) (r : Register) (v : UInt64)
    (reach : Reachable (machine base cfg.spec binding) (initial cfg.spec 64 countWriting) t)
    (bad : r.fits v = false) : (r, v) ∉ t.bus dev := by
  have inv := valid_devices ok (fun _ => Bus.initial_valid ok) t reach dev
  intro mem
  exact Bool.noConfusion (bad.symm.trans (inv.2 _ mem).2.2)

-- A posted value is still pending across a reset. The subsequent bus
-- completion applies the frozen operand to the reset register bank.
example (cfg : DeviceConfig) (r : Register)
    (found : cfg.registers.find? (fun x =>
      x.address == 64 && x.space == .mmio && x.width == 2) = some r)
    (fits : r.fits 15 = true) (posted : r.posted = true) (reset : cfg.resettable = true) :
    ∃ t, Steps (machine base cfg.spec binding) (initial cfg.spec 64 countWriting)
      [.tau, .tau, .tau, .vis (.mmioWrite 0 3 64 2 15), .tau, .tau] t ∧
      t.devices 3 = DeviceConfig.write cfg.initial r 15 ∧ t.bus 3 = [] := by
  have issue := Bus.posted_invisible cfg.spec cfg.initial [] ⟨.mmio, 64, 2, 15, true⟩
    r found fits rfl posted
  refine ⟨_, .step (.cpu 0 ?_ (.tau _ countWriting _ rfl rfl)) <|
    .step (.cpu 0 ?_ (.tau _ _ _ rfl rfl)) <|
    .step (.cpu 0 ?_ (.tau _ _ _ rfl rfl)) <|
    .step (.cpu 0 ?_ (.vis _ _ _ _ _ _ _ rfl rfl
      (.io _ 0 3 ⟨.mmio, 64, 2, 15, true⟩ _ _ rfl rfl issue))) <|
    .step (.hardware (.autonomous _ 3 .reset cfg.initial (.inr (.inl rfl)) ⟨reset, rfl⟩)) <|
    .single (.hardware (.flush _ 3 (DeviceConfig.write cfg.initial r 15) [] rfl)), rfl, rfl⟩
  all_goals unfold Ready; intros; rfl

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

private def spill : List Stmt := [
  ⟨some "p", .alloca (.i 16) none⟩,
  ⟨some "x", .binop .add { nsw := true } 16 (.int 16 32767) (.int 16 1)⟩,
  ⟨none, .store (.i 16) (.reg "p") (.reg "x") 2⟩,
  ⟨none, .store (.i 8) (.reg "p") (.int 8 42) 1⟩,
  ⟨some "r", .load (.i 16) (.reg "p") 2⟩,
  ⟨some "y", .freeze (.i 16) (.reg "r")⟩]

private def publish : List Stmt := [⟨none, .store (.i 16) (.arg 0) (.reg "y") 2⟩]

private def narrow : List Stmt := [
  ⟨some "x", .trunc 32 16 (.int 32 32768) { nsw := true, nuw := true }⟩,
  ⟨some "y", .freeze (.i 16) (.reg "x")⟩]

private def narrowing := start (narrow ++ publish)
private def frozen := (Effect.runInternal narrowing.rt narrow).getD narrowing.rt

#guard frozen.get "x" == some .poison
#guard frozen.get "y" == some (.word 15)

-- Both CPUs freeze the same overflowing cast. Only CPU 0 acknowledges
-- the invalidation of the second byte. CPU 1 can still post the write.
example (d : DeviceSpec) (reg : Register)
    (found : d.addressMap.find? (fun r =>
      r.address == 64 && r.space == .mmio && r.width == 2) = some reg)
    (fit : reg.fits 15 = true) (posted : reg.posted = true) :
    ∃ u t, Steps (machine base d binding) (initial d 64 narrowing)
      [.tau, .tau, .tau, .tau, .tau] u ∧
      (∀ x z, ¬ Effect.Step (DMA.platform base d) (resolve binding u 0)
        (Handle base d binding) 0 u (.vis (.mmioWrite 0 3 64 2 x)) z) ∧
      Interleave base d binding u (.vis (.mmioWrite 1 3 64 2 15)) t ∧
      t.bus 3 = [(reg, 15)] ∧ t.devices 3 = d.init := by
  let s := initial d 64 narrowing
  let pc := Effect.resume narrowing publish frozen
  let a := Effect.setControl (p := DMA.platform base d) s 0 pc
  let z := Effect.setControl (p := DMA.platform base d) a 1 pc
  have first := internal_steps (p := base) (d := d) binding s 0 narrowing narrow publish
    (t := frozen) rfl rfl
  have second := internal_steps (p := base) (d := d) binding a 1 narrowing narrow publish
    (t := frozen) rfl rfl
  let ack := fun c : CpuId => c == 0
  let u : System base d := { z with cpus := fun c => { z.cpus c with
    tlb := MMU.shootdown (fun j => (z.cpus j).tlb) ack ⟨8⟩ c } }
  obtain ⟨shoot, blocked⟩ := routed_shootdown (p := base) (d := d) (b := binding)
    (s := z) (c := 0) (v := ⟨7⟩) (w := 2) rfl 1 (by decide) ack 64 (some 3)
  obtain ⟨t, step, queue, banks, _⟩ := posted_store (p := base) (d := d) (b := binding)
    (s := u) (c := 1) (dev := 3) (pa := 64) (bits := 16) (align := 2) (ptr := .arg 0)
    (value := .reg "y") (rest := []) (x := 15) rfl rfl rfl rfl found fit posted
  refine ⟨u, t, first.trans (second.trans (.single shoot)), ?_, step, queue, ?_⟩
  · intro x y bad
    exact Bool.noConfusion ((mmio_write_routed bad).symm.trans blocked)
  · rw [banks]
    rfl

private def spilling : Effect.Frame :=
  let f := start (spill ++ publish)
  { f with rt := { f.rt with privateBlocks := [1] } }

private def spilled := (Effect.runInternal spilling.rt spill).getD spilling.rt

-- Overwriting just the low byte leaves the loaded word poisoned. The
-- resulting freeze supplies the MMIO value, without publishing the spill.
#guard spilled.get "r" == some .poison
#guard spilled.get "y" == some (.word 15)
#guard (Effect.runInternal spilling.rt (spill ++ publish)).isNone
#guard (Effect.runInternal { spilling.rt with privateBlocks := [] } spill).isNone
#guard (Effect.runInternal spilled [⟨none, .store (.i 32) (.reg "p") .poison 1⟩]).isNone
#guard (Effect.runInternal spilled [⟨none, .load (.i 8) .poison 1⟩]).isNone

example (d : DeviceSpec) (bank : d.State) (q : Bus.Queue)
    (issued : Bus.issue d d.init [] ⟨.mmio, 64, 2, 15, true⟩ = some (bank, q)) :
    ∃ t, Steps (machine base d binding) (initial d 64 spilling)
      (List.replicate spill.length .tau ++ [.vis (.mmioWrite 0 3 64 2 15)]) t ∧
      t.devices 3 = bank ∧ t.bus 3 = q ∧ t.memory = (initial d 64 spilling).memory := by
  have pre := internal_steps binding (initial d 64 spilling) 0 spilling spill publish
    (t := spilled) rfl rfl
  refine ⟨_, pre.trans (.single (.cpu 0 ?_ (.vis _ _ _ _ _ _ _ rfl rfl
    (.io _ 0 3 ⟨.mmio, 64, 2, 15, true⟩ bank q rfl rfl issued)))), rfl, rfl, rfl⟩
  unfold Ready
  intros
  rfl

-- A reservation cannot turn a missing block into an external transaction.
private def rejectsMissing : Bool := Id.run do
  let f := start [⟨none, .store (.i 16) (.arg 0) (.int 16 1) 2⟩]
  let .vis (.fault _) _ := Effect.next (fun _ _ _ => some 64)
    { f with rt := { f.rt with privateBlocks := [2] } } | return false
  return true

#guard rejectsMissing

-- A poison store still needs a valid address and cannot become a bus word.
private def poisoned := start [⟨none, .store (.i 16) (.arg 0) .poison 2⟩]

example (d : DeviceSpec) :
    ∃ t, Interleave base d binding (initial d 64 poisoned)
      (.vis (.fault 0 "unsupported poison MMIO")) t ∧
      (t.cpus 0).control = .faulted "unsupported poison MMIO" ∧ t.bus 3 = [] := by
  exact ⟨_, .cpu 0 (fun _ _ _ _ _ _ => rfl)
    (.vis _ _ poisoned _ _ _ _ rfl rfl (.ioPoison _ 0 3 64 2 rfl)), rfl, rfl⟩

#guard (match Effect.next (fun _ _ _ => none) poisoned with
  | .vis (.fault "invalid store") _ => true
  | _ => false)

private def aliasBinding : Binding where
  locate r ptr w := if ptr == ptrOf 3 0 then some ⟨17⟩ else binding.locate r ptr w
  decode := binding.decode

private def producer := start [
  ⟨some "x", .binop .add { nsw := true } 16 (.int 16 32767) (.int 16 1)⟩,
  ⟨none, .store (.i 16) (.arg 0) (.reg "x") 2⟩]

private def consumer : Effect.Frame :=
  let f := start [
    ⟨some "before", .load (.i 16) (.arg 0) 2⟩,
    ⟨some "frozen", .freeze (.i 16) (.reg "before")⟩,
    ⟨some "after", .load (.i 16) (.arg 0) 2⟩]
  { f with rt := { f.rt with args := [ptrOf 3 0] } }

private def shared (cfg : DeviceConfig) : System base cfg.spec :=
  let s := initial cfg.spec 91 producer
  { s with
    cpus := DMA.update s.cpus 1 { s.cpus 1 with
      control := .running consumer
      tlb := fun v => if v.addr == 17 then some 91 else if v.addr == 18 then some 92 else none }
    iommu := { (s.iommu : IommuState) with outstanding :=
      [⟨3, 0, ⟨16⟩, 92, none⟩, ⟨3, 1, ⟨17⟩, 91, some 99⟩, ⟨3, 2, ⟨18⟩, 92, some 3⟩] } }

private def observe (name : String) : Effect.Control → Option Scalar
  | .running f => f.rt.get name
  | _ => none

-- Two stale virtual aliases share the same physical bytes. DMA reads the
-- representation. Only the second completed write clears the last mark.
example (cfg : DeviceConfig) :
    ∃ tr t, Steps (machine base cfg.spec aliasBinding) (shared cfg) tr t ∧ tr =
      [.tau, .vis (.memWrite 0 .normal 91 2 0x3456 .none),
       .vis (.dmaCompletion 3 0), .vis (.dmaCompletion 3 1),
       .vis (.memRead 1 .normal 91 2 0x3463 .none), .tau,
       .vis (.dmaCompletion 3 2), .vis (.memRead 1 .normal 91 2 0x363 .none)] ∧
      observe "before" (t.cpus 1).control = some .poison ∧
      observe "frozen" (t.cpus 1).control = some (.word 15) ∧
      observe "after" (t.cpus 1).control = some (.word 0x363) := by
  refine ⟨_, _,
    .step (.cpu 0 ?_ (.tau _ producer _ rfl rfl)) <|
    .step (.cpu 0 ?_ (.vis _ _ _ _ _ _ _ rfl rfl (.writePoison _ 0 91 2 0x3456 rfl (by decide)))) <|
    .step (.hardware (.complete _ ⟨3, 0, ⟨16⟩, 92, none⟩
      { cfg.initial with completions := 1, lastData := 0x34 } List.mem_cons_self (by rfl))) <|
    .step (.hardware (.complete _ ⟨3, 1, ⟨17⟩, 91, some 99⟩
      { cfg.initial with completions := 2, lastData := 0x56 } List.mem_cons_self (by rfl))) <|
    .step (.cpu 1 ?_ (.vis _ _ consumer _ _ _ _ rfl rfl (.read _ 1 91 2 rfl))) <|
    .step (.cpu 1 ?_ (.tau _ _ _ rfl rfl)) <|
    .step (.hardware (.complete _ ⟨3, 2, ⟨18⟩, 92, some 3⟩
      { cfg.initial with completions := 3, lastData := 0x34 } List.mem_cons_self (by rfl))) <|
    .single (.cpu 1 ?_ (.vis _ _ _ _ _ _ _ rfl rfl (.read _ 1 91 2 rfl))),
    ?_, ?_, ?_, ?_⟩
  all_goals try exact fun _ _ _ _ _ _ => rfl
  · simp only [DMA.store, Effect.setControl, shared, DMA.commit, initial]
    decide
  all_goals
    simp [DMA.store, Effect.setControl, DMA.update, shared, DMA.commit, initial,
      readResponse, DMA.completeMarks, DMA.hasPoison, DMA.mark]
    decide

private def done : Label := .vis (.dmaCompletion 3 1)
private def irq (cfg : DeviceConfig) : Label := .vis (.irqRaise 3 cfg.vector)

private def concurrent (cfg : DeviceConfig) : System base cfg.spec :=
  { initial cfg.spec 64 spilling with iommu := (pending cfg).iommu }

-- Neither order of the private spill and the DMA write loses the physical
-- update. Both reach the same continuation just before the MMIO request.
example (cfg : DeviceConfig) :
    let silent := List.replicate spill.length Label.tau
    ∃ t, Steps (machine base cfg.spec binding) (concurrent cfg) (silent ++ [done]) t ∧
      Steps (machine base cfg.spec binding) (concurrent cfg) (done :: silent) t ∧
      t.memory 91 = 99 ∧ (t.cpus 0).control = Effect.resume spilling publish spilled := by
  have run := Steps.single (M := DMA.machine (Effect.platform base) cfg.spec)
    (DMA.Step.complete (base := Effect.platform base) (d := cfg.spec) (concurrent cfg) ⟨3, 1, ⟨17⟩, 91, some 99⟩
      { cfg.initial with completions := 1, lastData := 42 } List.mem_cons_self rfl)
  obtain ⟨first, last⟩ := internal_commutes (p := base) (d := cfg.spec) binding 0
    spilling spill publish (t := spilled) rfl rfl run
  exact ⟨_, first, last, rfl, rfl⟩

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

private def region : Region := fun p => p == 91

-- Two CPU aliases and one stale device mapping survive table revocation.
-- A different translation at VA 9 must remain usable.
private def stale (cfg : DeviceConfig) : System base cfg.spec :=
  let s := initial cfg.spec 91 writing
  { s with
    cpus := fun c => { s.cpus c with tlb := (fun v =>
      if (c = 0 ∧ v.addr = 7) ∨ (c = 1 ∧ v.addr = 8) then some 91
      else if v.addr = 9 then some 93 else none) }
    iommu := { (s.iommu : IommuState) with iotlb := (fun k v =>
      if k = 3 ∧ v.addr = 17 then some ⟨91, true, true⟩ else none) } }

private def localAck : Label := .vis (.tlbInvalidate 0 (some 7))
private def remoteAck : Label := .vis (.tlbInvalidate 1 (some 8))
private def deviceAck : Label := .vis (.iommuInvalidate 3 (some 17))

private theorem aliases (cfg : DeviceConfig) (tr : Trace)
    (a : localAck ∈ tr) (b : remoteAck ∈ tr) (i : deviceAck ∈ tr) :
    DMA.Covered (base := Effect.platform base) (d := cfg.spec) (stale cfg) region tr := by
  refine ⟨by simp [stale, initial], by simp [DMA.NoDeviceRights, stale, initial], ?_, ?_⟩
  · intro c v p hit
    simp only [stale] at hit
    split at hit
    · rename_i alias
      rcases alias with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact .inr (by rw [h]; exact a)
      · exact .inr (by rw [h]; exact b)
    · split at hit
      · obtain rfl := Option.some.inj hit
        exact .inl rfl
      · contradiction
  · intro k v m hit
    simp only [stale] at hit
    split at hit
    · rename_i alias
      obtain ⟨rfl, h⟩ := alias
      exact .inr (.inl (by rw [h]; exact i))
    · contradiction

-- A local invalidation cannot acknowledge the remote alias. Even a
-- device-wide invalidation is ineffective when addressed to another device.
example (cfg : DeviceConfig) :
    ¬ DMA.Covered (base := Effect.platform base) (d := cfg.spec)
      (stale cfg) region [localAck, deviceAck] := by
  intro h
  have miss := h.2.2.1 1 ⟨8⟩ 91 rfl
  simp [region, localAck, deviceAck] at miss

example (cfg : DeviceConfig) :
    ¬ DMA.Covered (base := Effect.platform base) (d := cfg.spec)
      (stale cfg) region [localAck, remoteAck, .vis (.iommuInvalidate 4 none)] := by
  intro h
  have miss := h.2.2.2 3 ⟨17⟩ ⟨91, true, true⟩ rfl
  simp [region, localAck, remoteAck] at miss

-- Overflow produces poison, then freeze resumes after an invalidation.
-- The store faults on the missing mapping while VA 9 survives.
example (cfg : DeviceConfig) :
    ∃ u, DMA.Free (base := Effect.platform base) (d := cfg.spec) u region ∧
      (u.cpus 0).tlb ⟨9⟩ = some 93 ∧
      ∀ tr t, Steps (machine base cfg.spec binding) u tr t → t.memory 91 = u.memory 91 := by
  let tr : Trace := [.tau, localAck, .tau, remoteAck, deviceAck, .vis (.fault 0 "invalid store")]
  have run : ∃ t, Steps (machine base cfg.spec binding) (stale cfg) tr t ∧
      (t.cpus 0).tlb ⟨9⟩ = some 93 ∧ DMA.drained (base := Effect.platform base) (d := cfg.spec) t region := by
    refine ⟨_, .step (.cpu 0 (by unfold Ready; intros; rfl) (.tau _ writing _ rfl rfl))
      (.step (.hardware (.invlpg _ 0 ⟨7⟩))
      (.step (.cpu 0 (by unfold Ready; intros; rfl) (.tau _ _ _ rfl rfl))
      (.step (.hardware (.invlpg _ 1 ⟨8⟩))
      (.step (.hardware (.invalidate _ 3 (some ⟨17⟩)))
      (.single (.cpu 0 (by unfold Ready; intros; rfl) (.vis _ _ _ _ _ _ _ rfl rfl
        (.fault _ _ "invalid store")))))))), rfl, fun _ => rfl, rfl⟩
  obtain ⟨_, path, kept, drain⟩ := run
  obtain ⟨u, _, free, cpus, _, _, safe⟩ := selective_teardown
    (aliases cfg tr (by simp [tr]) (by simp [tr]) (by simp [tr])) path drain
  exact ⟨u, free, by rw [cpus]; exact kept, fun xs t h => (safe xs t h).2.2 91 rfl⟩

-- A stale IOTLB hit can start a transfer after an initially successful
-- drain. A later invalidation removes the alias but leaves the write pinned.
example (cfg : DeviceConfig) (permit : cfg.spec.dmaAllowed cfg.initial 17 true = true) :
    DMA.drained (base := Effect.platform base) (d := cfg.spec) (stale cfg) region ∧
    ∃ t, Steps (machine base cfg.spec binding) (stale cfg)
        [localAck, remoteAck, .vis (.dmaWrite 3 17 91 1), deviceAck] t ∧
      DMA.Covered (base := Effect.platform base) (d := cfg.spec) t region [] ∧
      ¬ DMA.drained (base := Effect.platform base) (d := cfg.spec) t region := by
  let tx : Transfer := ⟨3, 1, ⟨17⟩, 91, some 99⟩
  let io := (stale cfg).iommu
  let busy : IommuState := { io with outstanding := [tx], iotlb := (fun k a =>
    if k = 3 ∧ a = ⟨17⟩ then some ⟨91, true, true⟩ else io.iotlb k a) }
  have path : Steps (machine base cfg.spec binding) (stale cfg)
      [localAck, remoteAck, .vis (.dmaWrite 3 17 91 1), deviceAck] _ :=
    .step (.hardware (.invlpg (base := Effect.platform base) (d := cfg.spec) (stale cfg) 0 ⟨7⟩))
      (.step (.hardware (.invlpg _ 1 ⟨8⟩))
      (.step (.hardware (.issue _ 3 1 ⟨17⟩ (some 99) tx busy permit rfl))
      (.single (.hardware (.invalidate _ 3 (some ⟨17⟩))))))
  have late := drain_iff (r := region) (init := stale cfg) rfl ⟨_, path⟩
    (Steps.refl (M := machine base cfg.spec binding) _) (by simp)
  refine ⟨⟨fun _ => rfl, rfl⟩, _, path,
    covered_trace (aliases cfg _ (by simp) (by simp) (by simp)) path, ?_⟩
  intro drain
  have accepted := late.mpr (by simpa [DMA.NoOutstandingDMA, List.any_eq_false] using drain.2)
  change false = true at accepted
  contradiction

private def pinned : Transfer := ⟨3, 1, ⟨17⟩, 91, some 99⟩
private def other : Transfer := ⟨3, 2, ⟨18⟩, 92, none⟩

-- Unrelated reads can stay pinned. An interrupt, invalidation, or a
-- completion with the wrong key cannot stand in for the required one.
#guard DMA.Drain.check region [pinned, other] [deviceAck, done]
#guard !DMA.Drain.check region [pinned, other] [.vis (.dmaCompletion 3 2)]
#guard !DMA.Drain.check region [pinned] [.vis (.dmaCompletion 4 1)]
#guard !DMA.Drain.check region [pinned] [deviceAck, .vis (.irqRaise 3 9)]
#guard !DMA.Drain.check region [pinned, { other with id := 1 }] [done]
#guard !DMA.Drain.check region [pinned] [done, .vis (.dmaRead 3 17 91 1)]
#guard !DMA.Drain.check region [] [.vis (.dmaWrite 3 17 91 1), done]
#guard DMA.Drain.check region [pinned] [done, .vis (.dmaRead 3 18 92 1), done]

-- Reverse completion order across devices sharing transaction IDs.
private def batch : Bool :=
  let requests := (List.range 4096).map fun i =>
    { pinned with dev := i % 8, id := i / 8 }
  let tr := requests.reverse.map fun x => Label.vis (.dmaCompletion x.dev x.id)
  DMA.Drain.check region requests tr && !DMA.Drain.check region requests tr.tail

#guard batch

-- Real ID reuse on a different byte is allowed only after completion.
private def reuse : Bool := Id.run do
  let io : IommuState := ⟨fun _ => some 0, fun _ _ => some ⟨92, true, true⟩,
    fun _ _ => none, [pinned]⟩
  if (io.submit 3 1 ⟨18⟩ none).isSome then return false
  let retired := { io with outstanding := io.outstanding.erase pinned }
  let some (x, _) := retired.submit 3 1 ⟨18⟩ none | return false
  return x.pa == 92 && DMA.Drain.check region [pinned] [done, .vis (DMA.transferEvent x)]

#guard reuse

-- A stale hit submits during invalidation. Completion between the LLVM
-- overflow and freeze commits the last byte before selective release.
example (cfg : DeviceConfig) (permit : cfg.spec.dmaAllowed cfg.initial 17 true = true) :
    ∃ u, Steps (machine base cfg.spec binding) (stale cfg)
        [localAck, .vis (.dmaWrite 3 17 91 1), .tau, deviceAck, done, .tau, remoteAck, .tau] u ∧
      DMA.Free (base := Effect.platform base) (d := cfg.spec) u region ∧
      (u.cpus 0).tlb ⟨9⟩ = some 93 ∧
      ∀ tr z, Steps (machine base cfg.spec binding) u tr z → z.memory 91 = 99 := by
  let io := (stale cfg).iommu
  let busy : IommuState := { io with outstanding := [pinned], iotlb := (fun k a =>
    if k = 3 ∧ a = ⟨17⟩ then some ⟨91, true, true⟩ else io.iotlb k a) }
  let pre : Trace := [localAck, .vis (.dmaWrite 3 17 91 1)]
  let window : Trace := [.tau, deviceAck, done, .tau, remoteAck]
  let mid : System base cfg.spec := { stale cfg with
    iommu := busy
    cpus := DMA.update (stale cfg).cpus 0 { (stale cfg).cpus 0 with
      tlb := MMU.invlpg ((stale cfg).cpus 0).tlb ⟨7⟩ } }
  have before : Steps (machine base cfg.spec binding) (stale cfg) pre mid :=
    .step (.hardware (.invlpg (base := Effect.platform base) (d := cfg.spec) (stale cfg) 0 ⟨7⟩))
      (.single (.hardware (.issue _ 3 1 ⟨17⟩ (some 99) pinned busy permit rfl)))
  have path : Steps (machine base cfg.spec binding) mid window _ :=
    .step (.cpu 0 (by unfold Ready; intros; rfl) (.tau _ writing _ rfl rfl))
      (.step (.hardware (.invalidate _ 3 (some ⟨17⟩)))
      (.step (.hardware (.complete _ pinned { cfg.initial with completions := 1, lastData := 42 }
        List.mem_cons_self (by rfl)))
      (.step (.cpu 0 (by unfold Ready; intros; rfl) (.tau _ _ _ rfl rfl))
      (.single (.hardware (.invlpg _ 1 ⟨8⟩))))))
  obtain ⟨u, steps, free, cpus, _, _, safe⟩ := checked_teardown
    (aliases cfg (pre ++ window) (by simp [pre]) (by simp [window]) (by simp [window]))
    before path (by
      change DMA.Drain.check region [pinned] window = true
      unfold window
      decide) (fun _ => rfl)
  exact ⟨u, steps, free, by rw [cpus]; rfl, fun tr z run => (safe tr z run).2.2 91 rfl⟩

end Linked

def main : IO Unit := do
  let cfg ← EnvSpec.Hardware.load "tests/llvm/device.toml"
  unless exercise cfg == some true do throw (IO.userError "hardware replay failed")
  let [a] := cfg.residual cfg.spec.behavior | throw (IO.userError "missing assumption")
  unless a.kind == .deviceSpec do throw (IO.userError "wrong assumption kind")
  IO.println "device, translation, DMA, poison and effect replay passed"
