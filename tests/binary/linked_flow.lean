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

end FlowTest

namespace FrameEpilogueTest
open Solver.Certificate.LinkedFlow

-- PUSH immediates are sign-extended to a quadword.
private def opOf (bs : List UInt8) : Option Op :=
  (Solver.Certificate.LinkedFlow.decode bs).map Action.op

example : opOf [0x6a, 0xff] = some (.push .q (.imm (-1))) := by decide +kernel
example : opOf [0x68, 0x78, 0x56, 0x34, 0x92] =
    some (.push .q (.imm 0xffffffff92345678)) := by decide +kernel
example : opOf [0xc9] = some .leave := by decide +kernel
#guard (Solver.Certificate.LinkedFlow.decode [0x6a]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x68, 0, 0, 0]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x66, 0x6a, 1]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x66, 0xc9]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0xc9, 0x90]).isNone

-- push $1; leave; ret
private def framed : Code :=
  [((0, false), [0x6a, 1]), ((2, false), [0xc9]), ((3, false), [0xc3])]

example : Verified 0 0 framed true := verified (by decide +kernel)
#guard !check framed false 0
#guard !check (framed.take 2) true 0
-- LEAVE moves RSP off the saved return word of a callee.
#guard !check [((0, false), [0xe8, 1, 0, 0, 0]), ((5, false), [0xc3]),
  ((6, true), [0xc9]), ((7, true), [0xc3])] true 0

end FrameEpilogueTest

namespace FlagOpTest
open Solver.Certificate.LinkedFlow

-- CLC, STC and CMC decode as flag-only ops, like CLD and STD.
example : Solver.Binary.decode [0xf8] = some (.user ⟨.flagop .clc, 1⟩) := by decide +kernel
example : Solver.Binary.decode [0xf9] = some (.user ⟨.flagop .stc, 1⟩) := by decide +kernel
example : Solver.Binary.decode [0xf5] = some (.user ⟨.flagop .cmc, 1⟩) := by decide +kernel
#guard (Solver.Binary.decode [0xf8, 0x90]).isNone
#guard (Solver.Binary.decode [0xf9, 0x90]).isNone
#guard (Solver.Binary.decode [0xf5, 0x90]).isNone
#guard (Solver.Binary.decode [0x66, 0xf8]).isNone

-- Flag-only steps fall through with no data write.
private def flagged : Code :=
  [((0, false), [0xf9]), ((1, false), [0xf5]), ((2, false), [0xf8]),
   ((3, false), [0xc3])]

example : Verified 0 0 flagged true := verified (by decide +kernel)
#guard check flagged false 0
#guard !check (flagged.take 3) true 0
-- A flag step inside a callee does not belong to the nested context.
#guard !check [((0, false), [0xe8, 1, 0, 0, 0]), ((5, false), [0xc3]),
  ((6, true), [0xf9]), ((7, true), [0xc3])] true 0

end FlagOpTest
