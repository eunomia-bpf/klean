import Solver.Flow

namespace Klean.FlowCheck

open Klean.Flow

-- Balanced diamond: acquire at entry, release on both arms before ret.
def okCfg : Cfg :=
  { n := 3, entry := 0, edges := [(0, 1), (0, 2)],
    actions := [(0, "acq:resource"), (1, "rel:resource"), (1, "ret"),
                (2, "rel:resource"), (2, "ret")] }
def okInv : Inv := #[some [], some ["resource"], some ["resource"]]

-- Leak on the second arm.
def leakCfg : Cfg :=
  { n := 3, entry := 0, edges := [(0, 1), (0, 2)],
    actions := [(0, "acq:resource"), (1, "rel:resource"), (1, "ret"),
                (2, "ret")] }
def leakInv : Inv := #[some [], some ["resource"], some ["resource"]]

-- Double release.
def badCfg : Cfg :=
  { n := 2, entry := 0, edges := [(0, 1)],
    actions := [(0, "acq:resource"), (0, "rel:resource"),
                (1, "rel:resource"), (1, "ret")] }
def badInv : Inv := #[some [], some []]

-- Caller-held resource: function only takes/releases auxiliary resource; entry state is
-- `["resource"]` and the exit must return the same state.
def heldCfg : Cfg :=
  { n := 2, entry := 0, edges := [(0, 1)],
    actions := [(0, "acq:auxiliary"), (0, "rel:auxiliary"), (1, "ret")] }
def heldInv : Inv := #[some ["resource"], some ["resource"]]

-- `kCfg`: block 0 takes resource; arm 0->1 takes+releases auxiliary resource and reaches
-- exit 3 still holding resource (leak); arm 0->2 releases resource.
def kCfg : Cfg :=
  { n := 4, entry := 0, edges := [(0, 1), (0, 2), (1, 3), (2, 3)],
    actions := [(0, "acq:resource"), (1, "acq:auxiliary"), (1, "rel:auxiliary"),
                (2, "rel:resource"), (3, "ret")] }
def kInv : Inv :=
  #[some [], some ["resource"], some ["resource"], none]
def kInvLeak : Inv :=
  #[some [], some ["resource"], some ["resource"], some ["resource"]]

-- Balanced kind-coded loop: lock, loop body (no change), unlock then ret.
def loopCfg : Cfg :=
  { n := 4, entry := 0, edges := [(0, 1), (1, 2), (2, 2), (2, 3)],
    actions := [(0, "acq:resource"), (1, "rel:resource"),
                (2, "acq:auxiliary"), (2, "rel:auxiliary"), (3, "ret")] }
def loopInv : Inv := #[some [], some ["resource"], some [], some []]

-- Acquisition inside a loop (state changes each iteration) -> no 1-state cert.
def growCfg : Cfg :=
  { n := 3, entry := 0, edges := [(0, 1), (1, 1), (1, 2)],
    actions := [(0, "acq:resource"), (1, "acq:auxiliary"), (2, "ret")] }
def growInv : Inv := #[some [], some ["resource"], none]

-- Explicit exclusion while holding a resource.
def sleepCfg : Cfg :=
  { n := 2, entry := 0, edges := [(0, 1)],
    actions := [(0, "acq:resource"), (0, "ban:resource"), (0, "rel:resource"),
                (1, "ret")] }
def sleepInv : Inv := #[some [], some []]

-- Positive and negative obligations, all kernel-checked.
theorem ok_balanced : checkInv okCfg okInv = true := by decide
theorem leak_rejected : checkInv leakCfg leakInv = false := by decide
theorem double_release_rejected : checkInv badCfg badInv = false := by decide
-- `kCfg` leaks resource on arm 1 -> no certificate can prove it; the leak-consistent
-- certificate fails the exit-empty obligation.
theorem kCfg_leak_rejected : checkInv kCfg kInvLeak = false := by decide
theorem loop_balanced : checkInv loopCfg loopInv = true := by decide
theorem grow_rejected : checkInv growCfg growInv = false := by decide
theorem sleep_atomic_rejected : checkInv sleepCfg sleepInv = false := by decide
theorem held_balanced : checkInvH heldCfg heldInv ["resource"] = true := by decide
theorem held_entry_rejected : checkInvH heldCfg heldInv ["auxiliary"] = false := by decide
-- Lock taker: entry `[]`, exit `["resource"]`.
def takeCfg : Cfg :=
  { n := 1, entry := 0, edges := [],
    actions := [(0, "acq:resource"), (0, "ret")] }
def takeInv : Inv := #[some []]
theorem take_balanced : checkInvE takeCfg takeInv [] ["resource"] = true := by decide
-- Lock releaser: entry `["resource"]`, exit `[]`.
def relCfg : Cfg :=
  { n := 1, entry := 0, edges := [],
    actions := [(0, "rel:resource"), (0, "ret")] }
def relInv : Inv := #[some ["resource"]]
theorem rel_balanced : checkInvE relCfg relInv ["resource"] [] = true := by decide

-- Soundness statements usable by clients.
theorem ok_sound :
    exists hf, foldEffects okCfg [0, 1] [] = some hf :=
  (checkInv_sound okCfg okInv ok_balanced 0 [0, 1] [] (WalkFrom.step (by decide)
    (WalkFrom.here 1)) (by decide) (by decide)).1

end Klean.FlowCheck

namespace Klean.FlowCheck
open Klean.Flow

/-- A balanced inner pair preserves the outer acquisition of the same kind. -/
theorem nested_release_preserves_outer :
    balanceListK [] ["acq:resource", "acq:resource", "rel:resource"] =
      some ["resource"] := by decide

/-- Two releases consume two acquisitions of the same kind. -/
theorem nested_release_balanced :
    balanceListK [] ["acq:resource", "acq:resource", "rel:resource", "rel:resource"] =
      some [] := by decide

/-- A third release remains invalid after the nested pair. -/
theorem nested_overrelease_rejected :
    balanceListK [] ["acq:resource", "acq:resource", "rel:resource", "rel:resource",
      "rel:resource"] = none := by decide

end Klean.FlowCheck
