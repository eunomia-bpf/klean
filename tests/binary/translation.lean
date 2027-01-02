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

private def graph : Solver.Binary.Graph := [
  (4096, .user ⟨.bin .test .d (.reg .rdi) (.reg .rdi), 2⟩),
  (4098, .user ⟨.jcc .e 3, 2⟩),
  (4100, .user ⟨.mov .d (.reg .rax) (.reg .rdi), 2⟩),
  (4102, .user ⟨.ret, 1⟩),
  (4103, .user ⟨.mov .d (.reg .rax) (.imm 7), 5⟩),
  (4108, .user ⟨.ret, 1⟩)]

example : Solver.Binary.lift (Solver.Binary.layout 4096 (code)) = some graph := by decide +kernel

example : Symbolic.Check choose 4096 (code) 4 graph := by tv_symbolic

example {file} (link : Installed file choose 4096 (code)) :
    Symbolic.Universal file choose 4096 (code) :=
  Symbolic.sound (fuel := 4) (g := graph) link (by decide +kernel) (by tv_symbolic)

example : Solver.Binary.lift (Solver.Binary.layout 4096 (code 0x75)) ≠ some graph := by
  decide +kernel

private def identityFn : Fn :=
  ⟨"identity", [("x", .i 32)], .i 32,
    [⟨"entry", [], .ret (some (.reg "x"))⟩], false⟩

-- A different register must fail even if the arguments happen to coincide.
private def other : Solver.Binary.Graph :=
  [(4096, .user ⟨.mov .d (.reg .rax) (.reg .rsi), 2⟩), (4098, .user ⟨.ret, 1⟩)]

example : ¬ Symbolic.Check identityFn 4096 [[0x89, 0xf0], [0xc3]] 2 other := by
  intro ok
  have bad : (19 : Nat) = 5 := (ok (cpu 5) { mem := Mem.empty }).2.2.2.2
  contradiction

private def shiftMask : Fn :=
  ⟨"shiftMask", [("x", .i 32)], .i 32,
    [⟨"entry", [⟨some "s", .binop .shl {} 32 (.reg "x") (.int 32 2)⟩,
      ⟨some "r", .binop .and {} 32 (.reg "s") (.int 32 127)⟩],
      .ret (some (.reg "r"))⟩], false⟩

private def scaled : Chunks :=
  [[0x8d, 4, 0xbd, 0, 0, 0, 0], [0x83, 0xe0, 127], [0xc3]]

example {file} (link : Installed file shiftMask 4096 scaled) :
    Symbolic.Universal file shiftMask 4096 scaled :=
  Symbolic.sound (fuel := 3) (g := [
    (4096, .user ⟨.lea .d .rax { index := some .rdi, scale := .s4 }, 7⟩),
    (4103, .user ⟨.bin .and .d (.reg .rax) (.imm 127), 3⟩),
    (4106, .user ⟨.ret, 1⟩)]) link (by decide +kernel) (by tv_symbolic)

open Solver.Core Solver.EndToEnd.Simulation

example {w n v guardAt s u} (proof : Transferred w n v guardAt s u)
    (P : Nat → Prop)
    (ssa : ContractSatisfied (silent SSA.source) u
      (observed SSA.result (fun _ => True) (fun r => ∀ x, r = some x → P x)
        (fun _ _ => True) (fun _ => True))) :
    ∀ t, Reachable machine s t → ∀ x, output w t = some x → P x :=
  (transfer_return_contract (w := w) (guardAt := guardAt) proof.1
    (pre := fun _ => True) (post := fun r => ∀ x, r = some x → P x)
    (guarantee := fun _ _ => True) (safe := fun _ => True) (fun _ => trivial) ssa).reachPost

example {w n v guardAt s u} (proof : Transferred w n v guardAt s u)
    {tr t} (path : Steps machine s tr t) : same s t ∧ tr.length ≤ n :=
  ⟨transfer_readonly proof ⟨_, path⟩, (transfer_step_bound proof).1 _ _ path⟩

end Tests.Translation
