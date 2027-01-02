import Lean
import Solver.EndToEnd.LinkedCounter

open Lean Solver.Certificate Solver.EndToEnd

/-- Breadth-first search over proof bodies only. A type, import, or
registration in the axiom audit cannot introduce a witness edge. -/
private def witness (env : Environment) (root target : Name) : Elab.Command.CommandElabM (List Name) := do
  let mut queue := #[[root]]
  let mut seen : NameSet := (∅ : NameSet).insert root
  let mut cursor := 0
  while h : cursor < queue.size do
    let path := queue[cursor]
    cursor := cursor + 1
    let some (.thmInfo th) := env.find? path.head! | continue
    for child in th.value.getUsedConstants do
      if child == target then return (child :: path).reverse
      if !seen.contains child then
        seen := seen.insert child
        if let some (.thmInfo _) := env.find? child then
          queue := queue.push (child :: path)
  throwError "no proof dependency from {root} to {target}"

run_cmd do
  let env ← getEnv
  for root in [``LinkedCounter.closed, ``LinkedCounter.Fast.replay] do
    for target in [``Iris.BI.sep_mono_left, ``UPred.bupd_ownM_update, ``MoverLogic.thread_effect_reducible,
                   ``MoverLogic.right_commute_state] do
      let path ← witness env root target
      IO.println (String.intercalate " -> " (path.map toString))
