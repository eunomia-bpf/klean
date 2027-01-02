import Solver.Certificate.LinkedGraph

open Solver.Core
open Solver.EndToEnd.LinkedBlock (State)
open Solver.EndToEnd.LinkedGraph

-- A taken or fall-through branch reaches the same RET. The decoded rule
-- lifts the concrete trace and bounds it without a separate trace induction.
example {p : Platform} {s t : State p} {i : CpuId} {tr : Trace}
    (ok : Good (layout 0 [[0x75, 0], [0xc3]]) s i)
    (path : Steps (machine p i (layout 0 [[0x75, 0], [0xc3]]) true) s tr t) :
    Steps (machine p i (layout 0 [[0x75, 0], [0xc3]]) false) s (mapTrace some tr) t ∧
    tr.length ≤ 2 := by
  have cert := rule p i (layout 0 [[0x75, 0], [0xc3]])
  exact ⟨(cert.replay ok path).1, (ok.bounded (by decide +kernel) _ _ path).1⟩
