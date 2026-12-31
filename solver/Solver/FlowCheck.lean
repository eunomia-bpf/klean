import Solver.Flow

namespace Klean.FlowCheck

open Klean.Flow

-- Balanced diamond: acquire at entry, release on both arms before ret.
def okCfg : Cfg :=
  { n := 3, entry := 0, edges := [(0, 1), (0, 2)],
    actions := [(0, "acq:spinlock"), (1, "rel:spinlock"), (1, "ret"),
                (2, "rel:spinlock"), (2, "ret")] }
def okInv : Inv := #[some [], some ["spinlock"], some ["spinlock"]]

-- Leak on the second arm.
def leakCfg : Cfg :=
  { n := 3, entry := 0, edges := [(0, 1), (0, 2)],
    actions := [(0, "acq:spinlock"), (1, "rel:spinlock"), (1, "ret"),
                (2, "ret")] }
def leakInv : Inv := #[some [], some ["spinlock"], some ["spinlock"]]

-- Double release.
def badCfg : Cfg :=
  { n := 2, entry := 0, edges := [(0, 1)],
    actions := [(0, "acq:spinlock"), (0, "rel:spinlock"),
                (1, "rel:spinlock"), (1, "ret")] }
def badInv : Inv := #[some [], some []]

-- Caller-held spinlock: function only takes/releases RCU; entry state is
-- `["spinlock"]` and the exit must return the same state.
def heldCfg : Cfg :=
  { n := 2, entry := 0, edges := [(0, 1)],
    actions := [(0, "acq:rcu"), (0, "rel:rcu"), (1, "ret")] }
def heldInv : Inv := #[some ["spinlock"], some ["spinlock"]]

-- `kCfg`: block 0 takes spinlock; arm 0->1 takes+releases RCU and reaches
-- exit 3 still holding spinlock (leak); arm 0->2 releases spinlock.
def kCfg : Cfg :=
  { n := 4, entry := 0, edges := [(0, 1), (0, 2), (1, 3), (2, 3)],
    actions := [(0, "acq:spinlock"), (1, "acq:rcu"), (1, "rel:rcu"),
                (2, "rel:spinlock"), (3, "ret")] }
def kInv : Inv :=
  #[some [], some ["spinlock"], some ["spinlock"], none]
def kInvLeak : Inv :=
  #[some [], some ["spinlock"], some ["spinlock"], some ["spinlock"]]

-- Balanced kind-coded loop: lock, loop body (no change), unlock then ret.
def loopCfg : Cfg :=
  { n := 4, entry := 0, edges := [(0, 1), (1, 2), (2, 2), (2, 3)],
    actions := [(0, "acq:spinlock"), (1, "rel:spinlock"),
                (2, "acq:rcu"), (2, "rel:rcu"), (3, "ret")] }
def loopInv : Inv := #[some [], some ["spinlock"], some [], some []]

-- Acquisition inside a loop (state changes each iteration) -> no 1-state cert.
def growCfg : Cfg :=
  { n := 3, entry := 0, edges := [(0, 1), (1, 1), (1, 2)],
    actions := [(0, "acq:spinlock"), (1, "acq:rcu"), (2, "ret")] }
def growInv : Inv := #[some [], some ["spinlock"], none]

-- Sleep while holding a spinlock.
def sleepCfg : Cfg :=
  { n := 2, entry := 0, edges := [(0, 1)],
    actions := [(0, "acq:spinlock"), (0, "sleep"), (0, "rel:spinlock"),
                (1, "ret")] }
def sleepInv : Inv := #[some [], some []]

-- Positive and negative obligations, all kernel-checked.
theorem ok_balanced : checkInv okCfg okInv = true := by decide
theorem leak_rejected : checkInv leakCfg leakInv = false := by decide
theorem double_release_rejected : checkInv badCfg badInv = false := by decide
-- `kCfg` leaks spinlock on arm 1 -> no certificate can prove it; the leak-consistent
-- certificate fails the exit-empty obligation.
theorem kCfg_leak_rejected : checkInv kCfg kInvLeak = false := by decide
theorem loop_balanced : checkInv loopCfg loopInv = true := by decide
theorem grow_rejected : checkInv growCfg growInv = false := by decide
theorem sleep_atomic_rejected : checkInv sleepCfg sleepInv = false := by decide
theorem held_balanced : checkInvH heldCfg heldInv ["spinlock"] = true := by decide
theorem held_entry_rejected : checkInvH heldCfg heldInv ["rcu"] = false := by decide
-- Lock taker: entry `[]`, exit `["spinlock"]`.
def takeCfg : Cfg :=
  { n := 1, entry := 0, edges := [],
    actions := [(0, "acq:spinlock"), (0, "ret")] }
def takeInv : Inv := #[some []]
theorem take_balanced : checkInvE takeCfg takeInv [] ["spinlock"] = true := by decide
-- Lock releaser: entry `["spinlock"]`, exit `[]`.
def relCfg : Cfg :=
  { n := 1, entry := 0, edges := [],
    actions := [(0, "rel:spinlock"), (0, "ret")] }
def relInv : Inv := #[some ["spinlock"]]
theorem rel_balanced : checkInvE relCfg relInv ["spinlock"] [] = true := by decide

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
