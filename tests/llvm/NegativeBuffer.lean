import Solver.Llvm.Buffer

/-! Negative soundness tests for `Buffer.check` and `Buffer.validGuard`,
which no other negative suite pins: the byte-level safety gate for a
projected sequence of fixed-offset accesses to one live object, and the
unsigned-sentinel guard built on signed offsets relative to the address
space. A read of a byte no earlier write (or the initial prefix)
initialized, an access running past the object, or a guard whose cutoff,
window, or modulus is tampered must be rejected, while the untampered
sequence — including writes that initialize exactly what a later read
consumes — is accepted. Each rejection is paired with that acceptance,
so a checker that rejected or accepted everything fails the suite. -/

open Klean.Llvm.Buffer

private def allInit : Nat → Bool := fun _ => true
private def noInit : Nat → Bool := fun _ => false
private def lowInit : Nat → Bool := fun i => decide (i < 4)

-- An empty sequence accepts exactly when the initial prefix covers the
-- exported output: all-initialized accepts, nothing initialized rejects
-- for any nonempty output, and zero exported bytes needs no prefix.
example : check 8 4 allInit [] = true := by decide
example : check 8 4 noInit [] = false := by decide
example : check 8 0 noInit [] = true := by decide
example : check 8 1 lowInit [] = true := by decide
-- Output past the initialized prefix rejects even though every access
-- list is empty: the terminal rule, not an access, is what fails.
example : check 8 5 lowInit [] = false := by decide

-- A write initializes exactly the bytes it covers, so a read of those
-- bytes accepts from an empty initial prefix.
example : check 8 4 noInit [⟨true, 0, 4⟩, ⟨false, 0, 4⟩] = true := by decide
example : check 8 2 noInit [⟨true, 0, 2⟩, ⟨false, 0, 2⟩] = true := by decide
-- Reading a byte the write did not reach rejects: the write covers
-- bytes 0–1, so reading byte 2 (or the whole 4-byte window) is not
-- initialized, even though the read stays inside the object.
example : check 8 4 noInit [⟨true, 0, 2⟩, ⟨false, 2, 1⟩] = false := by decide
example : check 8 4 noInit [⟨true, 0, 2⟩, ⟨false, 0, 4⟩] = false := by decide
-- A read that starts inside the written range but extends past it
-- rejects: bytes 2–3 are written, bytes 4–5 are not.
example : check 8 6 noInit [⟨true, 0, 4⟩, ⟨false, 2, 4⟩] = false := by decide

-- A read with no prior write is a read of the initial prefix only: an
-- initialized byte accepts, an uninitialized one rejects.
example : check 8 0 lowInit [⟨false, 3, 1⟩] = true := by decide
example : check 8 0 lowInit [⟨false, 4, 1⟩] = false := by decide

-- The bound is on the end of the access, not its start: an access
-- ending exactly at the object end accepts, one byte past rejects.
example : check 8 0 allInit [⟨true, 4, 4⟩] = true := by decide
example : check 8 0 allInit [⟨true, 5, 4⟩] = false := by decide
example : check 8 0 allInit [⟨false, 7, 2⟩] = false := by decide
example : check 8 0 allInit [⟨false, 8, 1⟩] = false := by decide
-- A write past the end does not initialize anything for a later read.
example : check 8 0 noInit [⟨true, 5, 4⟩, ⟨false, 0, 4⟩] = false := by decide

-- Writes alone need no initialization and no exported output.
example : check 8 0 noInit [⟨true, 0, 8⟩] = true := by decide
-- A zero-width access touches no byte and accepts from any prefix.
example : check 8 0 noInit [⟨false, 0, 0⟩] = true := by decide

-- `validGuard`: the cutoff sits strictly below the window, the window
-- is nonempty and strictly negative, and the modulus keeps the cutoff
-- nonnegative as an unsigned address.
example : validGuard 256 (-8) (-1) (-16) = true := by decide
-- The cutoff reaching the window start collapses the gap it guards.
example : validGuard 256 (-8) (-1) (-8) = false := by decide
example : validGuard 256 (-8) (-1) (-7) = false := by decide
-- An inverted or empty-window guard is not a window at all.
example : validGuard 256 (-1) (-8) (-16) = false := by decide
example : validGuard 256 (-8) (-1) (-16) = true := by decide
-- The window must stay strictly negative: `hi = 0` reaches the origin.
example : validGuard 256 (-8) 0 (-16) = false := by decide
-- The cutoff must stay nonnegative modulo the address space.
example : validGuard 8 (-8) (-1) (-16) = false := by decide
-- Boundaries that still satisfy every clause accept: the cutoff at
-- exactly `-modulus`, and a degenerate `lo = hi` window.
example : validGuard 16 (-8) (-1) (-16) = true := by decide
example : validGuard 256 (-4) (-4) (-16) = true := by decide
