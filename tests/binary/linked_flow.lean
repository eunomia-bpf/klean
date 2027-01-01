import Solver.Certificate.LinkedFlow

open Solver.Binary X86

-- Operand size, high bytes, REX extensions and exact instruction lengths.
example : decode [0x0f, 0x94, 0xc4] = some (.user ⟨.setcc .e (.reg .rax true), 3⟩) :=
  by decide +kernel
example : decode [0x41, 0x0f, 0x94, 0xc4] = some (.user ⟨.setcc .e (.reg .r12), 4⟩) :=
  by decide +kernel
example : decode [0x48, 0x63, 0x04, 0x8f] = some (.user
    ⟨.movx .sign .q .d .rax (.mem {base := some .rdi, index := some .rcx, scale := .s4}), 4⟩) :=
  by decide +kernel
example : decode [0x08, 0xc1] = some (.user ⟨.bin .or .b (.reg .rcx) (.reg .rax), 2⟩) :=
  by decide +kernel
example : decode [0x66, 0xc1, 0xc0, 8] = some (.user ⟨.rot .rol .w (.reg .rax) (.imm8 8), 4⟩) :=
  by decide +kernel
example : decode [0xf5] = some (.user ⟨.flagop .cmc, 1⟩) := by decide +kernel
example : decode [0xf8] = some (.user ⟨.flagop .clc, 1⟩) := by decide +kernel
example : decode [0xf9] = some (.user ⟨.flagop .stc, 1⟩) := by decide +kernel
#guard (decode [0xf5, 0x90]).isNone
#guard (decode [0xf8, 0xc3]).isNone
#guard (decode [0xf9, 0x90]).isNone
#guard (decode [0x41, 0x0f, 0x94]).isNone
#guard (decode [0x66, 0xc1, 0xc0]).isNone
#guard (decode [0x0f, 0x43, 0xc1, 0xc3]).isNone

namespace FlowTest
open Solver.Certificate.LinkedFlow

-- Only the complete graph with the right contexts and permission can pass.
private def caller : Code := [((100, false), [0xe8, 1, 0, 0, 0])]
private def resumeAt : Code := [((105, false), [0xc3])]
private def callee : Code := [((106, true), [0xc3])]

example : Verified 100 0 (caller ++ resumeAt ++ callee) true :=
  verified (by decide +kernel)
#guard !check (caller ++ resumeAt ++ callee) false 100
#guard !check (caller ++ resumeAt) true 100
#guard !check (caller ++ callee) true 100
#guard !check (caller ++ resumeAt ++ [((106, false), [0xc3])]) true 100
#guard !check [((0, false), [0x75, 0xfe])] false 0
#guard !check [((0, false), [0x75, 1]), ((2, false), [0xc3])] false 0
#guard check [((0, false), [0xf5]), ((1, false), [0xc3])] false 0
#guard check [((0, false), [0xf8]), ((1, false), [0xc3])] false 0
#guard check [((0, false), [0xf9]), ((1, false), [0xc3])] false 0
#guard !check [((0, false), [0xf5, 0x90]), ((2, false), [0xc3])] false 0
#guard !check [((0, false), [0xf8, 0x90]), ((2, false), [0xc3])] false 0
#guard !check [((0, false), [0xf9, 0x90]), ((2, false), [0xc3])] false 0
example : Verified 0 0 [((0, false), [0xf5]), ((1, false), [0xc3])] false :=
  verified (by decide +kernel)
example : Verified 0 0 [((0, false), [0xf8]), ((1, false), [0xc3])] false :=
  verified (by decide +kernel)
example : Verified 0 0 [((0, false), [0xf9]), ((1, false), [0xc3])] false :=
  verified (by decide +kernel)

end FlowTest
