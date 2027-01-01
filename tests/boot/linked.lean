import Solver.AxiomGate
import Solver.EndToEnd.LinkedSweep

/-! Byte-level tables for `LinkedText`, accepted and rejected. -/

open Solver.Core Solver.Machine.Arch Solver.EndToEnd.LinkedText _root_.X86

-- endbr64; test rdi, rdi; je +4; mov 8(rdi), rax; ret; xor eax, eax; ret
private def leaf : Table :=
  [(4096, [0xf3, 0x0f, 0x1e, 0xfa]), (4100, [0x48, 0x85, 0xff]), (4103, [0x74, 0x05]),
    (4105, [0x48, 0x8b, 0x47, 0x08]), (4109, [0xc3]), (4110, [0x31, 0xc0]), (4112, [0xc3])]

theorem leaf_checked : check leaf 4096 = true := by decide +kernel

theorem leaf_closed : Closed leaf 4096 := sound leaf_checked

example : ∃ m, Holds m leaf := satisfiable leaf_checked

-- Loops close over their own entries: dec rdi; jne -5; ret
example : check [(16, [0x48, 0xff, 0xcf]), (19, [0x75, 0xfb]), (21, [0xc3])] 16 = true := by
  decide +kernel

-- A missing branch target, an unlisted entry and a truncated table.
example : check [(16, [0x74, 0x05]), (18, [0xc3])] 16 = false := by decide +kernel
example : check [(16, [0xc3])] 17 = false := by decide +kernel
example : check [(16, [0x31, 0xc0])] 16 = false := by decide +kernel

-- A stored byte, a push, a call, an indirect jump and a locked increment.
example : check [(16, [0x48, 0x89, 0x07]), (19, [0xc3])] 16 = false := by decide +kernel
example : check [(16, [0x50]), (17, [0xc3])] 16 = false := by decide +kernel
example : check [(16, [0xe8, 0, 0, 0, 0]), (21, [0xc3])] 16 = false := by decide +kernel
example : check [(16, [0xff, 0xe0])] 16 = false := by decide +kernel
example : check [(16, [0xf0, 0xff, 0x07]), (19, [0xc3])] 16 = false := by decide +kernel

-- Overlapping entries must agree on shared bytes.
example : consistent [(16, [0x31, 0xc0]), (17, [0xc3])] = false := by decide +kernel
example : consistent [(16, [0x31, 0xc0]), (17, [0xc0])] = true := by decide +kernel

-- A repeat prefix or operand-size prefix never changes a branch silently.
example : Decode.decode [0xf3, 0xc3] = none := by decide +kernel
example : Decode.decode [0x66, 0xe9, 0, 0, 0, 0] = none := by decide +kernel
example : Decode.decode [0x66, 0x0f, 0x84, 0, 0, 0, 0] = none := by decide +kernel

example : Decode.decode [0x65, 0x48, 0x8b, 0x05, 0x10, 0, 0, 0] =
    some ⟨.mov .q (.reg .rax) (.mem { disp := 16, ripRel := true, seg := some .gs }), 8⟩ := by
  decide +kernel

run_cmd do
  let names := [``leaf_closed, ``Solver.EndToEnd.LinkedText.sound,
    ``Solver.EndToEnd.LinkedText.satisfiable, ``Solver.Machine.Arch.Decode.decode_append]
  let bad := Klean.badAxiomsOf (← Lean.getEnv) names
  unless bad.isEmpty do throwError m!"bad axioms: {bad}"
