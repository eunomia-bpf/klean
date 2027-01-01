import Solver.Machine.Interrupt.PortTrace
import EnvSpec.Hardware

open Solver.Core Solver.Machine Solver.Machine.Interrupt.PortTrace
open Solver.Certificate.LinkedPort (decode)

/- Exercise the observable at the register-bank boundary. The caller
supplies register inputs at each invocation. No control path is inferred. -/
private def exercise (cfg : DeviceConfig) (payload : List UInt8) : Option Bool := do
  let some tx := cfg.registers.find? (·.reset == 0) | none
  let some status := cfg.registers.find? (·.reset != 0) | none
  let some read := decode [0xec] | none
  let some write := decode [0xee] | none
  let cpu (r : Register) (v : UInt8) : Arch.X86.State :=
    let isa := (({} : X86.Cpu).setReg .w .rdx r.address.toBitVec).setReg .b .rax
      (BitVec.ofNat 64 v.toNat)
    ⟨isa, .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩
  let port := tx.address.toUInt16
  let poll := Label.vis (read.event 0 (cpu status 0) status.reset.toBitVec)
  let tr := payload.flatMap fun b =>
    [poll, .vis (.irqRaise 0 cfg.vector), .vis (write.event 0 (cpu tx b) 0)]
  let (last, queue, data) ← play cfg port cfg.initial [] tr
  guard (data == payload && bytes port tr == payload && queue.isEmpty)
  guard (bytes status.address.toUInt16 tr == [])
  guard (last.value .pio tx.address == (payload.getLast?.getD 0).toUInt64)
  let bad := Label.vis (read.event 0 (cpu status 0) 0)
  guard (play cfg port cfg.initial [] (bad :: tr)).isNone
  guard (play cfg port cfg.initial [] (.vis (.portOut 0 port 2 0) :: tr)).isNone
  let posted := { tx with posted := true }
  let buffered := { cfg with registers := [posted, status] }
  let first := Label.vis (write.event 0 (cpu tx 1) 0)
  let (bank, pending, issued) ← play buffered port buffered.initial [] [first]
  guard (issued == [1] && bank.value .pio tx.address == 0 && pending.length == 1)
  return (play buffered port buffered.initial [] [first, poll]).isNone

run_cmd do
  let cfg ← EnvSpec.Hardware.load "usecases/linux/packs/serial-ready.toml"
  unless exercise cfg "hello world\n".toUTF8.data.toList == some true do
    throwError "port trace replay failed"
