import Solver.Certificate.Translation

open Klean.Llvm Solver.Certificate.LinkedValue Solver.Certificate.Translation

namespace Tests.Translation
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def cpu (n : Nat) : X86.Cpu :=
  { rip := 4096, regs := { rdi := BitVec.ofNat 64 n, rsi := 19, rsp := 0x1008 } }

private def choose : Fn :=
  ⟨"choose", [("x", .i 32)], .i 32,
    [⟨"entry", [⟨some "zero", .icmp .eq 32 (.reg "x") (.int 32 0)⟩],
      .cbr (.reg "zero") "yes" "no"⟩,
     ⟨"no", [], .ret (some (.reg "x"))⟩,
     ⟨"yes", [], .ret (some (.int 32 7))⟩], false⟩

-- test edi,edi; je yes; mov eax,edi; ret; yes: mov eax,7; ret
private def code (cc : UInt8 := 0x74) (src : UInt8 := 0xf8) : Chunks :=
  [[0x85, 0xff], [cc, 3], [0x89, src], [0xc3], [0xb8, 7, 0, 0, 0], [0xc3]]

example : checkInput choose 4096 (code) 4 (cpu 0) = some ([2,2,5,1],7) := by decide +kernel
example : checkInput choose 4096 (code) 4 (cpu 5) = some ([2,2,2,1],5) := by decide +kernel

example {file} (bound : Installed file choose 4096 (code)) :
    ClosedForProperty file choose 4096 (code) 4 (cpu 0) [2,2,5,1] 7 :=
  closed bound (by decide +kernel)

-- Both arms would return seven here. Flipping JE to JNE still fails at the selector.
example : checkInput choose 4096 (code 0x75) 4 (cpu 7) = none := by decide +kernel
example : checkInput choose 4096 (code 0x74 0xf0) 4 (cpu 5) = none := by decide +kernel
example : checkInput choose 4096 (code) 3 (cpu 0) = none := by decide +kernel
-- A matching scalar return cannot discharge a shared store.
private def writeThenReturn : Fn :=
  ⟨"write", [("p", .ptr)], .i 32,
    [⟨"entry", [⟨none, .store (.i 32) (.reg "p") (.int 32 1) 4⟩],
      .ret (some (.int 32 0))⟩], false⟩

example : checkInput writeThenReturn 4096 [[0x31,0xc0],[0xc3]] 2 (cpu 4096) =
    none := by decide +kernel

-- The seventh integer parameter is read beyond the return address.
private def seventh : Fn :=
  ⟨"seventh", (List.range 7).map fun i => (toString i, .i 64), .i 64,
    [⟨"entry", [], .ret (some (.reg "6"))⟩], false⟩
private def stack : X86.Cpu := { cpu 0 with mem := X86.Mem.empty.writeN 0x1010 42 8 }

example : checkInput seventh 4096 [[0x48,0x8b,0x44,0x24,8],[0xc3]] 2 stack =
    some ([5,1],42) := by decide +kernel
example : checkInput seventh 4096 [[0x48,0x8b,0x44,0x24,0],[0xc3]] 2 stack =
    none := by decide +kernel

end Tests.Translation
