import Solver.CallGraph.SccSummary
import Solver.Certificate.FlowOwnership
import Solver.EndToEnd.CallFrame

namespace Solver.CallGraph
open Solver.Core Solver.EndToEnd Klean.Flow Solver.Certificate.FlowOwnership Iris

/-- Apply a neutral SCC summary to the block effects required by the
ownership checker. Entry, control, dispatch and interference bindings stay
explicit. The resulting update holds under an arbitrary separate frame. -/
theorem ownership {P : Platform} {M : MachineSemantics P} {init : MachineState P}
    {g : Graph} (proof : Verified g) {r : Row} (mem : r ∈ g.toList)
    (quiet : .resource ∉ r.effects) (obs : Observations)
    (read : MachineState P → Flow.Point) {cfg : Cfg} {inv : Inv} {entry : List String}
    (silent : CallFrame.silent cfg = true) (bound : cfg.entry < cfg.n)
    (checked : checkInvE cfg inv entry entry = true)
    (ledger : AllAssumptionsHold [
      ⟨"entry and control-flow binding", .binaryBinding,
        read init = ⟨some cfg.entry, some entry⟩ ∧
        ∀ s l t, M.step s l t → read t ≠ read s → Flow.control cfg (read s) (read t)⟩,
      ⟨"initializer, ownership and dispatch binding", .binaryBinding, TablesBound g M init obs⟩,
      ⟨"unresolved call effects", .softwareContract, ExternalsBound g obs⟩,
      ⟨"resource projection", .binaryBinding, ∀ s l t, Reachable M init s → M.step s l t →
        (read t).held ≠ (read s).held → ∃ n, Emits g obs r n .resource⟩])
    (extra : UPred (Option (Excl (DiscreteO (List String))))) :
    ∀ s, Reachable M init s → ∃ held, (read s).held = some held ∧
      (UPred.ownM (snapshot entry) ∗ extra ⊢ |==> (UPred.ownM (snapshot held) ∗ extra)) := by
  have sat := proof M init (fun s => (read s).held) obs r .resource mem quiet ledger.2
  have initial : (read init).held = some entry := congrArg Flow.Point.held ledger.1.1
  have impl : ContractSatisfied M init
      (CallFrame.frame (CallFrame.observe read (fun _ => [0])) 1 0 (some entry)) := by
    refine ⟨by simp [CallFrame.frame, CallFrame.observe, initial], sat.stepGuar, ?_, fun _ _ _ => trivial⟩
    intro s hr
    exact ⟨by simp [CallFrame.observe], (sat.reachPost s hr).trans initial⟩
  exact Solver.Certificate.FlowOwnership.verified snapshot (snapshot_updates cfg) read bound checked
    ⟨ledger.1, CallFrame.effects M init read _ silent impl, trivial⟩ extra

end Solver.CallGraph
