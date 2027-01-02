import Solver.Resource

/-! Negative soundness tests for the counter-trace transformers that the
main negative suites do not pin: `ofTrace` must charge the requirement of
the release that follows an acquisition and the peak of the acquisition
that precedes a release; `run` must fail below the requirement and never
past the peak; and `Tx.WellFormed` must reject a summary whose requirement
and peak cannot both hold. Each rejection is a kernel computation paired
with the untampered trace that satisfies the same bound. -/

open Solver.Resource

-- A release followed by an acquisition needs one entry value: the
-- acquisition alone needs none, so the requirement comes from the order.
example : (Solver.Resource.ofTrace [false, true]).req = 1 := by decide
example : (Solver.Resource.ofTrace [true, false]).req = 0 := by decide
-- The net of a release then an acquisition is 0, and the peak is 0:
-- the acquisition only climbs back to the entry height, never above it.
example : (Solver.Resource.ofTrace [false, true]).delta = 0 := by decide
example : (Solver.Resource.ofTrace [false, true]).peak = 0 := by decide
-- Two releases need two entry values and reach a peak of 0.
example : (Solver.Resource.ofTrace [false, false]).req = 2 := by decide
example : (Solver.Resource.ofTrace [false, false]).peak = 0 := by decide
-- Two acquisitions rise to a peak of 2 with no requirement.
example : (Solver.Resource.ofTrace [true, true]).req = 0 := by decide
example : (Solver.Resource.ofTrace [true, true]).peak = 2 := by decide
-- A release, acquisition, release nets -1 with requirement 1 and peak 0:
-- the acquisition only climbs back to the entry height.
example : (Solver.Resource.ofTrace [false, true, false]).delta = -1 := by decide
example : (Solver.Resource.ofTrace [false, true, false]).req = 1 := by decide
example : (Solver.Resource.ofTrace [false, true, false]).peak = 0 := by decide
-- The empty trace is the identity: no requirement, no delta, no peak.
example : (Solver.Resource.ofTrace []).req = 0 := by decide
example : (Solver.Resource.ofTrace []).delta = 0 := by decide
example : (Solver.Resource.ofTrace []).peak = 0 := by decide

-- `run` fails exactly below the requirement: the release-first trace
-- needs one, so 0 rejects and 1 succeeds with the acquisition's net 0.
example : run 0 [false, true] = none := by decide
example : run 1 [false, true] = some 1 := by decide
-- A double release needs two entry values.
example : run 1 [false, false] = none := by decide
example : run 2 [false, false] = some 0 := by decide
-- A double acquisition from 0 reaches 2, never above the peak of 2.
example : run 0 [true, true] = some 2 := by decide
example : run 0 [true, true, false, false] = some 0 := by decide
-- The empty trace returns the entry value unchanged.
example : run 3 [] = some 3 := by decide
example : run 0 [] = some 0 := by decide

-- A summary whose peak is below its delta cannot be realised: the
-- acquisition reaches 1, so a peak of 0 is rejected even with the
-- requirement right.
example : ¬ Tx.WellFormed ⟨0, 1, 0⟩ := by simp [Tx.WellFormed]
example : Tx.WellFormed ⟨0, 1, 1⟩ := by simp [Tx.WellFormed]
-- A release of 2 needs a requirement of 2: claiming 1 is rejected even
-- though the peak bound holds.
example : ¬ Tx.WellFormed ⟨1, -2, 0⟩ := by simp [Tx.WellFormed]
example : Tx.WellFormed ⟨2, -2, 0⟩ := by simp [Tx.WellFormed]
-- A summary with a positive delta above its peak is rejected, and a
-- negative delta with a zero requirement is rejected.
example : ¬ Tx.WellFormed ⟨0, 2, 1⟩ := by simp [Tx.WellFormed]
example : ¬ Tx.WellFormed ⟨0, -1, 5⟩ := by simp [Tx.WellFormed]
example : Tx.WellFormed ⟨1, -1, 0⟩ := by simp [Tx.WellFormed]
-- The primitive summaries are themselves well formed; a tampered
-- `release` with no requirement is not.
example : Tx.WellFormed Tx.acquire := by simp [Tx.WellFormed, Tx.acquire]
example : Tx.WellFormed Tx.release := by simp [Tx.WellFormed, Tx.release]
example : ¬ Tx.WellFormed ⟨0, -1, 0⟩ := by simp [Tx.WellFormed]

-- `seq` propagates the requirement through the first summary's delta: a
-- release after an acquisition needs no entry value, but the same release
-- first needs one, so swapping the order changes the requirement.
example : (Tx.acquire.seq Tx.release).req = 0 := by decide
example : (Tx.release.seq Tx.acquire).req = 1 := by decide
-- The peak of a sequence is the higher of the first peak and the first
-- delta plus the second peak.
example : (Tx.acquire.seq Tx.acquire).peak = 2 := by decide
example : (Tx.acquire.seq Tx.release).peak = 1 := by decide
example : (Tx.release.seq Tx.acquire).peak = 0 := by decide
-- `one` is a two-sided identity on the requirement and peak.
example : (Tx.one.seq Tx.release).req = 1 := by decide
example : (Tx.release.seq Tx.one).req = 1 := by decide
example : (Tx.one.seq Tx.acquire).peak = 1 := by decide
example : (Tx.acquire.seq Tx.one).peak = 1 := by decide
