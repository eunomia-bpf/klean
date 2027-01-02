import Solver.Llvm.Buffer

/-! Negative soundness tests for the fixed-offset byte-buffer checker, which
no other negative suite pins: a load before the store that initializes its
byte, a load wider than the stored prefix, an access past the declared
size, an exported output byte that was never written, and a high-address
guard whose cutoff, range, or modulus is tampered. Each rejection is a
kernel computation paired with the untampered case, so a refusal is
attributable to the tamper, not to the object shape. -/

open Klean.Llvm.Buffer

private def acc (write : Bool) (offset width : Nat) : Access :=
  ⟨write, offset, width⟩

private def uninit : Nat → Bool := fun _ => false
private def first : Nat → Bool := fun i => decide (i < 1)

/-- Store byte 0, then load byte 0, exporting byte 0: accepted. -/
example : check 4 1 uninit [acc true 0 1, acc false 0 1] = true := by decide +kernel

-- The same load before the store reads an uninitialized byte.
example : check 4 1 uninit [acc false 0 1, acc true 0 1] = false := by decide +kernel
example : check 4 0 uninit [acc false 0 1] = false := by decide +kernel

-- A load wider than the stored prefix reaches an uninitialized byte,
-- even when the first byte was stored.
example : check 4 0 uninit [acc true 0 1, acc false 0 2] = false := by decide +kernel
-- A zero-width store initializes nothing, so the following load fails.
example : check 4 0 uninit [acc true 0 0, acc false 0 1] = false := by decide +kernel

-- Accesses at or past the declared size are rejected, on writes and on
-- reads alike; the last in-bounds byte still verifies.
example : check 4 0 uninit [acc true 4 1] = false := by decide +kernel
example : check 4 0 uninit [acc true 3 2] = false := by decide +kernel
example : check 4 0 uninit [acc true 3 1, acc false 3 1] = true := by decide +kernel

-- Exporting a second byte that was never written is rejected, while
-- exporting only the stored byte (or nothing) verifies.
example : check 4 2 uninit [acc true 0 1, acc false 0 1] = false := by decide +kernel
example : check 4 0 uninit [acc true 0 1, acc false 0 1] = true := by decide +kernel

-- The initial prefix is part of the verdict: byte 0 initialized at
-- entry lets a bare load verify, but an empty prefix does not.
example : check 4 0 first [acc false 0 1] = true := by decide +kernel
example : check 4 0 uninit [acc false 0 1] = false := by decide +kernel

-- The high-address guard: cutoff strictly below the sentinel range,
-- range ordered and negative, modulus large enough to keep the cutoff
-- from wrapping.
example : validGuard (2 ^ 64) (-4096) (-2048) (-8192) = true := by decide +kernel
-- Cutoff touching the range start, a reversed range, a range reaching
-- zero, or a modulus too small to hold the cutoff all fail.
example : validGuard (2 ^ 64) (-4096) (-2048) (-4096) = false := by decide +kernel
example : validGuard (2 ^ 64) (-1) (-2048) (-8192) = false := by decide +kernel
example : validGuard (2 ^ 64) (-4096) (-2048) 0 = false := by decide +kernel
example : validGuard 50 (-40) (-10) (-60) = false := by decide +kernel
