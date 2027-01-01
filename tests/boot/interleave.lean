import Solver.EndToEnd.LinkedRange

open Solver.EndToEnd.LinkedBlock

-- endbr64; mov rax, [rdi+8]; ret
def readBlock : Block := [[0xf3, 0x0f, 0x1e, 0xfa], [0x48, 0x8b, 0x47, 0x08], [0xc3]]

theorem readBlock_interleaved : Interleaved 0x401000 readBlock :=
  Closed.interleaved (closed (by decide +kernel))

-- The same range with the load turned into a store is not accepted.
example : accept 0x401000 [[0xf3, 0x0f, 0x1e, 0xfa], [0x48, 0x89, 0x47, 0x08], [0xc3]] = false := by
  decide +kernel

open Solver.Core Solver.EndToEnd

-- Two silent transitions, but only the selected instruction consumes a step.
example {p : Platform} {s u t : State p} {i : CpuId} {x : LinkedRange.Row}
    (ok : LinkedRange.Interleaved x.extent x.graph x.rank s i x.steps)
    (outside : LinkedGraph.Keeps x.graph i s u)
    (run : (LinkedGraph.machine p i x.graph true (LinkedRange.finish x.extent)).step u .tau t) :
    1 + LinkedRange.budget x.rank t i ≤ x.steps := by
  have path : InstSteps (LinkedRange.counted i x.graph x.extent true)
      (s, 0) [.tau, .tau] (t, 1) :=
    .step (sg₂ := (u, 0)) (.inr ⟨outside, rfl⟩)
      (.step (.inl ⟨run, rfl⟩) (.refl _))
  exact (ok.2 _ _ _ path).2.1
