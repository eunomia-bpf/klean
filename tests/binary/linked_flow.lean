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

namespace CountedBranchTest
open Solver.Certificate.LinkedFlow

private def opOf (bs : List UInt8) : Option Op :=
  (Solver.Certificate.LinkedFlow.decode bs).map Action.op

example : opOf [0xe0, 0xfe] = some (.loop .loopne false (-2)) := by decide +kernel
example : opOf [0xe1, 1] = some (.loop .loope false 1) := by decide +kernel
example : opOf [0xe2, 1] = some (.loop .loop false 1) := by decide +kernel
example : opOf [0xe3, 1] = some (.jcxz false 1) := by decide +kernel
example : opOf [0x67, 0xe0, 1] = some (.loop .loopne true 1) := by decide +kernel
example : opOf [0x67, 0xe1, 1] = some (.loop .loope true 1) := by decide +kernel
example : opOf [0x67, 0xe2, 1] = some (.loop .loop true 1) := by decide +kernel
example : opOf [0x67, 0xe3, 0x80] = some (.jcxz true (-128)) := by decide +kernel
#guard (Solver.Certificate.LinkedFlow.decode [0xe2]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0xe3, 1, 0x90]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x67, 0xe3]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x66, 0xe2, 1]).isNone
#guard (Solver.Certificate.LinkedFlow.decode [0x67, 0xc3]).isNone

-- Each form needs both the fall-through row (2) and the target row (3).
private def graph (op : UInt8) : Code :=
  [((0, false), [op, 1]), ((2, false), [0xc3]), ((3, false), [0xc3])]

#guard [0xe0, 0xe1, 0xe2, 0xe3].all fun op =>
  check (graph op) false 0 &&
  !check [((0, false), [op, 1]), ((2, false), [0xc3])] false 0 &&
  !check [((0, false), [op, 1]), ((3, false), [0xc3])] false 0

example : Verified 0 0 (graph 0xe2) false := verified (by decide +kernel)
example : Verified 0 0 (graph 0xe3) false := verified (by decide +kernel)

-- Inside a callee the counter write keeps the saved return word.
example : Verified 0 0
    [((0, false), [0xe8, 1, 0, 0, 0]), ((5, false), [0xc3]),
      ((6, true), [0x67, 0xe2, 0xfd]), ((9, true), [0xc3])] true :=
  verified (by decide +kernel)

end CountedBranchTest
