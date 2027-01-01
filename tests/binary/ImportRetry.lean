import Solver.Certificate.LinkedArrayRetry

/-! Retries before the last distinct write, with a fourth slot still pending. -/
open Solver.Certificate.LinkedArray Solver.Binary.Import X86

private def row (site pc : Nat) : Row := ⟨0, 0, site, 0, 0, 0, 0, 0, [], pc, 0⟩

private def done := [row 0 10, row 8 20, row 24 30]
private def writes := [row 8 20, row 0 10, row 8 20, row 24 30]

private theorem interleaved (a b c : Row) : Covers [b, a, b, c] [a, b, c] := by
  simp [Covers, List.subset_def, or_comm, or_left_comm]

-- A repeated row is legal only in the schedule.
example : checkSlots (done ++ [row 16 40]) = true := by decide +kernel
example : checkSlots writes = false := by decide +kernel

example (m : Mem) (base q : Val) :
    (install m base writes).read q = (install m base done).read q :=
  coveringReads (interleaved _ _ _) m base
    (fun r hr => (install_read (rows := done) (by decide +kernel) m base done (.refl _) r hr).2) q

-- Neither omitting a completed row nor changing a repeated binding is covered.
example : ¬ Covers [row 8 20, row 0 10, row 8 20] done := by
  intro cover
  have h := cover.2 (show row 24 30 ∈ done by simp [done])
  simp [row] at h

example : ¬ Covers (row 8 21 :: writes) done := by
  intro cover
  have h := cover.1 (List.Mem.head _)
  simp [done, row] at h

-- The repeated schedule also decodes exactly as the completed batch, on
-- both pointer paths, with the fourth slot still pending.
example {client provider c p bias text array targets} (a b d waiting : Row)
    (stages : PartialFetch client provider c p bias text array targets [a, b, d, waiting]) :
    JointDecode client provider c p bias text array targets [b, a, b, d] ∧
    Pending [b, a, b, d] [waiting] := by
  have result := retryDecode stages (todo := [waiting]) (.refl _) (interleaved a b d)
  exact ⟨result.decode, result.pending⟩

-- Reuse the checked partial batch for any artifacts and bindings, including
-- the client dispatch path and every provider fetch through a repeated slot.
example {client provider c p bias text array targets} (a b d waiting : Row)
    (stages : PartialFetch client provider c p bias text array targets [a, b, d, waiting]) :
    JointFetch client provider c p bias text array targets [b, a, b, d] ∧
    Pending [b, a, b, d] [waiting] := by
  have result := retryFetch stages (todo := [waiting]) (.refl _) (interleaved a b d)
  exact ⟨result.fetch, result.pending⟩
