import Solver.Flow.Edge
import EnvSpec.Flow

open Solver.Core Solver.Flow.Edge Klean.Flow Solver.EndToEnd.Flow

/- A retry loop around a conditional acquisition. Block 0 repeats until the
acquisition succeeds; block 1 requires the resource and releases it. -/
def retry : Program where
  cfg := { n := 2, entry := 0, edges := [(0, 0)],
           actions := [(1, "req:lock"), (1, "rel:lock"), (1, "ret")] }
  arms := [⟨0, 2, 1, ["acq:lock"]⟩]

def retryLow : Cfg :=
  { n := 3, entry := 0, edges := [(0, 0), (0, 2), (2, 1)],
    actions := retry.cfg.actions ++ [(2, "acq:lock")] }

def retryInv : Inv := #[some [], some ["lock"], some []]

theorem retry_covers : covers retry retryLow = true := by decide
theorem retry_checked : EnvSpec.Flow.check retryLow retryInv [] [] = true := by decide

/- The release and the required resource hold at every reachable boundary. -/
theorem retry_safe {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point)
    (ledger : AllAssumptionsHold (residual M init read retry [])) :
    ContractSatisfied M init (balance retry [] [] EnvSpec.Flow.guardsHold read) := by
  have checked := retry_checked
  rw [EnvSpec.Flow.check, Bool.and_eq_true, List.all_eq_true] at checked
  refine verified M init read checked.1 retry_covers (fun b bn h atBlock => ?_) ledger
  have row := checked.2 b (List.mem_range.mpr bn)
  simpa only [atBlock] using row

/- An effect on the failing outcome leaves the release unheld. -/
def inverted : Cfg :=
  { retryLow with edges := [(0, 1), (0, 2), (2, 0)] }

theorem inverted_rejected :
    checkInvE inverted #[some [], some [], some []] [] [] = false := by decide

/- When both outcomes reach one block, the graph must keep the plain transfer. -/
def merged : Program where
  cfg := { n := 2, entry := 0, edges := [(0, 1)],
           actions := [(1, "rel:lock"), (1, "ret")] }
  arms := [⟨0, 2, 1, ["acq:lock"]⟩]

def dropped : Cfg :=
  { n := 3, entry := 0, edges := [(0, 2), (2, 1)],
    actions := merged.cfg.actions ++ [(2, "acq:lock")] }

theorem dropped_passes_alone :
    checkInvE dropped #[some [], some ["lock"], some []] [] [] = true := by decide
theorem dropped_rejected : covers merged dropped = false := by decide

/- A certificate graph cannot change the actions of an original block. -/
theorem removed_release_rejected :
    covers retry { retryLow with actions := [(1, "ret"), (2, "acq:lock")] } = false := by
  decide

/- The failing outcome is a real execution of the program. -/
theorem retry_can_fail : Move retry ⟨some 0, some []⟩ ⟨some 0, some []⟩ := by
  refine Or.inl ⟨⟨0, rfl, by decide⟩, fun b h => ?_⟩
  cases h
  decide

theorem retry_can_succeed : Move retry ⟨some 0, some []⟩ ⟨some 1, some ["lock"]⟩ :=
  Or.inr ⟨⟨0, 2, 1, ["acq:lock"]⟩, List.mem_cons_self .., rfl, rfl, by decide⟩
