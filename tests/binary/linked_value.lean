import Solver.Certificate.LinkedOperand

open Solver.Certificate.LinkedValue

-- Check signed displacements in both encodings, including a high load address.
example : check 0xffff800000001000 none [[0xeb, 0xf6]] =
    some (.tail 0xffff800000000ff8) := by decide +kernel
example : check 0x1000 none [[0x48, 0x63, 0xff], [0xe9, 0xf0, 0xff, 0xff, 0xff]] =
    some (.tail 0xff8) := by decide +kernel
example : check 0x7ffffffffff0 none [[0xeb, 0x20]] = none := by decide +kernel

-- Width and byte mutations must not certify a truncated or shifted event.
example : check 0 none [[0xb8, 1, 0, 0], [0x0f, 5]] = none := by decide +kernel
example : check 0 none [[0xb8, 1, 0, 0, 0], [0x0f, 5, 0xc3]] = none := by decide +kernel
example : check 0 none [[0x31, 0xc0], [0x0f, 5]] = some (.enter 0 4) := by decide +kernel
example : check 0 none [[0x31, 0xc0], [0x48, 0x89, 0xfc], [0xc3]] = none := by decide +kernel
example : check 0 none [[0x31, 0xc0], [0xb0, 1], [0xc3]] = none := by decide +kernel
example : check 0 none [[0x31, 0xc0], [0xc3], [0xc3]] = none := by decide +kernel
