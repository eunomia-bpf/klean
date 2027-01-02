import Solver.Llvm.Buffer

/-! Negative soundness tests for the byte-level access checker
(`Klean.Llvm.Buffer.check` / `validGuard`), which the boot suites
exercise only through honest write paths: a tampered offset, width,
read-before-write, or output prefix must be rejected, while the
untampered access sequence is accepted. The guard pins the signed
cutoff window: widening any bound admits an address the theorem must
exclude, so each boundary is checked from both sides. -/

open Klean.Llvm.Buffer

-- A write covering the whole output prefix is accepted; a write one
-- byte short leaves the last output byte uninitialized and rejects.
example : check 8 4 (fun _ => false) [{ write := true, offset := 0, width := 4 }] = true :=
  by decide
example : check 8 4 (fun _ => false) [{ write := true, offset := 0, width := 3 }] = false :=
  by decide

-- Tampering the offset moves the written window off the output:
-- a write past the output prefix, or one whose end overruns `size`,
-- rejects even though its width is unchanged.
example : check 8 4 (fun _ => false) [{ write := true, offset := 5, width := 4 }] = false :=
  by decide
example : check 8 4 (fun _ => false) [{ write := true, offset := 4, width := 4 }] = false :=
  by decide
example : check 8 4 (fun _ => false) [{ write := true, offset := 0, width := 4 },
  { write := false, offset := 4, width := 1 }] = false := by decide
example : check 8 4 (fun _ => false) [{ write := true, offset := 0, width := 4 },
  { write := true, offset := 4, width := 1 }] = true := by decide

-- A read before any write rejects, and a partial initial prefix does
-- not rescue a read that reaches past it; a write covering the gap
-- first makes the same read sound.
example : check 8 4 (fun _ => false) [{ write := false, offset := 0, width := 4 }] = false :=
  by decide
example : check 8 4 (fun i => i < 2) [{ write := false, offset := 0, width := 4 }] = false :=
  by decide
example : check 8 4 (fun i => i < 2)
    [{ write := true, offset := 2, width := 2 }, { write := false, offset := 0, width := 4 }] =
  true := by decide
example : check 8 4 (fun i => i < 2)
    [{ write := true, offset := 2, width := 1 }, { write := false, offset := 0, width := 4 }] =
  false := by decide

-- The output prefix itself is checked against the final state: an
-- output one byte wider than what was written rejects, and widening
-- the object size does not substitute for a write.
example : check 8 5 (fun i => i < 4) [{ write := true, offset := 0, width := 4 }] = false :=
  by decide
example : check 8 4 (fun i => i < 4) [{ write := true, offset := 0, width := 4 }] = true :=
  by decide

-- Width zero: a zero-width write writes nothing, so the terminal
-- output check still decides the sequence.
example : check 8 4 (fun _ => true) [{ write := true, offset := 0, width := 0 }] = true :=
  by decide
example : check 8 4 (fun _ => false) [{ write := true, offset := 0, width := 0 }] = false :=
  by decide

-- `validGuard`: the untampered window (cutoff -4, lo -2, hi -1 over
-- modulus 256) accepts; each tamper breaks one conjunct. A cutoff at
-- or above `lo` stops excluding the sentinel range, a `hi` at or
-- above zero admits a non-sentinel address, and a `lo` above `hi`
-- is an empty window.
example : validGuard 256 (-2) (-1) (-4) = true := by decide
example : validGuard 256 (-2) (-1) (-2) = false := by decide
example : validGuard 256 (-2) (-1) (-3) = true := by decide
example : validGuard 256 (-2) 0 (-4) = false := by decide
example : validGuard 256 (-2) (-1) (-5) = true := by decide
example : validGuard 256 (-1) (-2) (-4) = false := by decide
example : validGuard 256 (-2) (-2) (-4) = true := by decide
-- The modulus must not push the cutoff to a non-negative address.
example : validGuard 2 (-2) (-1) (-4) = false := by decide
example : validGuard 4 (-2) (-1) (-4) = true := by decide
