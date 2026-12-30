import Klean.AxiomGate
import Klean.Proofs.BoundsStatements
import Klean.Proofs.Posix
import Klean.Lifecycle
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let cs : List Name := [
    ``Klean.Bounds.clamp_nonneg_spec,
    ``Klean.Bounds.clamp_nonneg_safe,
    ``Klean.Bounds.slot_ok_spec,
    ``Klean.Bounds.slot_ok_safe,
    ``Klean.Bounds.Ring.mask_slot_spec,
    ``Klean.Bounds.Ring.mask_slot_safe,
    ``Klean.Posix.str_len_spec,
    ``Klean.Posix.str_len_safe]
  let bad := Klean.badAxiomsOf env cs
  if !bad.isEmpty then panic! s!"bad axioms: {bad}"
  IO.println s!"AxiomGate ok ({cs.length} statements)"
