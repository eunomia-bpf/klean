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

def main : IO Unit := do
  let cfg ← EnvSpec.Hardware.load "tests/llvm/device.toml"
  unless exercise cfg == some true do throw (IO.userError "hardware replay failed")
  let [a] := cfg.residual cfg.spec.behavior | throw (IO.userError "missing assumption")
  unless a.kind == .deviceSpec do throw (IO.userError "wrong assumption kind")
  IO.println "device, translation, DMA, poison and effect replay passed"
