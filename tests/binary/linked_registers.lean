import Solver.Certificate.LinkedBlock
import Solver.EndToEnd.SerialTrace

open Solver.EndToEnd.LinkedBlock X86

-- Bit test, bit scan, byte swap and accumulator extension touch registers only.
example : Closed 0 [[0x0f, 0xa3, 0xd0], [0x48, 0x0f, 0xab, 0xd0], [0x0f, 0xb3, 0xd0],
    [0x4d, 0x0f, 0xbb, 0xc8], [0x48, 0x0f, 0xba, 0xe0, 0x3f], [0x0f, 0xba, 0xf8, 1],
    [0x48, 0x0f, 0xbc, 0xc7], [0x0f, 0xbd, 0x07], [0x0f, 0xc8], [0x49, 0x0f, 0xc9],
    [0x98], [0x48, 0x98], [0x99], [0x48, 0x99], [0xc3]] :=
  closed (by decide +kernel)

-- A register offset into memory addresses a bit string, so those forms stay open.
example : (decode [0x0f, 0xab, 0x07]).isNone := by decide +kernel
example : (decode [0x0f, 0xba, 0x2f, 1]).isNone := by decide +kernel
-- Group 8 extensions below four are undefined.
example : (decode [0x0f, 0xba, 0xc0, 1]).isNone := by decide +kernel

-- Keep high bytes, segment overrides and word stores outside the block fragment.
example : (decode [0x88, 0xe0]).isNone ∧ (decode [0x64, 0x8b, 0x00]).isNone ∧
    (decode [0x66, 0x89, 0x00]).isNone ∧ (decode [0x66, 0x89, 0xc0]).isSome ∧
    (decode [0x40, 0x88, 0xe0]).isSome := by
  decide +kernel

-- Neither truncation nor an extra byte supplies an exact bit instruction.
example : (decode [0x0f, 0xba, 0xe0]).isNone ∧ (decode [0x0f, 0xbc, 0xc7, 0xc3]).isNone ∧
    (decode [0x48, 0xa9, 0xff, 0xff, 0xff, 0xff]).isSome := by decide +kernel

open Solver.EndToEnd

-- A high-bit mask must still match the serial gate after decoding.
example : LinkedGraph.decodeNode [0xa8, 0x80] = some (SerialTrace.testNode 0x80) := by rfl

-- Both displacements end at a boundary. Only the forward graph earns a bound.
private def loopBody : Block := [[0x75, 0xfe], [0xc3]]
private def forwardBody : Block := [[0x0f, 0x84, 2, 0, 0, 0], [0x89, 0xc0], [0xc3]]

example : LinkedGraph.accept 0 loopBody = true ∧
    LinkedGraph.forwardTable (LinkedGraph.layout 0 loopBody) = false ∧
    LinkedGraph.accept 0 forwardBody = true ∧
    LinkedGraph.forwardTable (LinkedGraph.layout 0 forwardBody) = true ∧
    LinkedGraph.accept 0 [[0x75, 1], [0x89, 0xc0], [0xc3]] = false := by decide +kernel
