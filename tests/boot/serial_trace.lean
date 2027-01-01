import Solver.EndToEnd.SerialTrace

open Solver.Core Solver.Machine.SerialPort Solver.EndToEnd.SerialTrace
open Solver.Certificate.LinkedPort (System)

namespace SerialCheck

def uart : Config := { base := 0x3f8, status := 0x3fd, mask := 0x20 }
def payload := "hello world\n".toUTF8.data.toList
def samples : List UInt8 := List.flatten (List.replicate payload.length [0x80, 0x61])

example : uart.valid = true ∧ uart.bank.validBank = true := by decide +kernel

-- Each busy sample contributes an IN, but no OUT.
example : (trace uart 0 samples payload).length = 36 ∧
    observe uart 0 (trace uart 0 samples payload) = payload := by decide +kernel

example : observe uart 0 (trace uart 0 [1, 0x20, 0x40] payload) = payload.take 1 ∧
    observe uart 0 (trace uart 0 [0x40, 0] payload) = [] ∧
    observe uart 0 [send uart 1 7, .vis (.portOut 0 uart.status 1 8)] = [] := by decide +kernel

example : { uart with status := uart.base }.valid = false ∧
    { uart with mask := 0 }.valid = false := by decide +kernel

-- Instantiate both existence and exactness for every loaded matching image.
example {p : Platform} {x : Sites} {s : System p} (live : Live s 0)
    (h : Bound x uart.mask s.memory) :
    ∃ tr, Runs uart x 0 0 s samples payload tr ∧ observe uart 0 tr = payload := by
  refine ⟨_, execute (by decide +kernel) samples payload h live, ?_⟩
  exact complete uart 0 samples payload (by decide +kernel)

end SerialCheck
