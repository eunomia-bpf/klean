import Solver.Resource

/-! Transformer laws on concrete traces, a composed call graph with recursion,
rejection of wrong summaries, and a machine witness for the lifted contract. -/

open Solver.Core Solver.Resource

-- A release before any acquisition becomes an entry requirement.
example : ofTrace [false, true] = ⟨1, 0, 0⟩ := by decide
example : ofTrace [true, true, false] = ⟨0, 1, 2⟩ := by decide
example : run 0 [false, true] = none := by decide
example : run 1 [false, true] = some 1 := by decide
example : ofTrace ([true] ++ [false, false]) = (ofTrace [true]).seq (ofTrace [false, false]) :=
  ofTrace_append _ _

def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

def unlock : Fn := line ⟨1, 0, [-1], []⟩ [.rel 1] [0]
def lock : Fn := line ⟨0, 1, [1], []⟩ [.acq 1] [0]
def nested : Fn := line ⟨0, 2, [0], []⟩ [.call 1, .call 1, .call 0, .call 0] [0]
/-- Either returns or recurses inside a balanced pair. -/
def again : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[], [1, 2], false, [0], [], []⟩, ⟨[], [], true, [0], [], []⟩,
    ⟨[.acq 1, .need, .rel 1], [1], false, [0], [], []⟩]⟩
/-- One path keeps what it acquired. -/
def attempt : Fn :=
  ⟨⟨0, 1, [1, 0], []⟩, [⟨[], [1, 2], false, [0], [], []⟩, ⟨[.acq 1], [], true, [0], [], []⟩,
    ⟨[], [], true, [0], [], []⟩]⟩

def table (a b c d e : Fn) : Tree :=
  .fork 2 (.fork 1 (.leaf 0 a) (.leaf 1 b))
    (.fork 3 (.leaf 2 c) (.fork 4 (.leaf 3 d) (.leaf 4 e)))

def good : Tree := table unlock lock nested again attempt

theorem good_checked : check good = true := by decide

/-- Holds the counter across its own recursive call: no peak covers it. -/
def deeper : Fn :=
  ⟨⟨0, 0, [0], []⟩, [⟨[], [1, 2], false, [0], [], []⟩, ⟨[], [], true, [0], [], []⟩,
    ⟨[.acq 1, .call 0, .rel 1], [1], false, [0], [], []⟩]⟩

example : check (.leaf 0 deeper) = false := by decide
theorem deeper_net : checkNet (.leaf 0 deeper) = true := by decide

/-- Every execution from entry is free of underflow and returns the entry value. -/
example (c₀ : Nat) (u : State)
    (run : Steps (.leaf 0 deeper) (initial 0 ⟨[], [1, 2], false, [0], [], []⟩ c₀) u) :
    NetSafe ⟨0, 0, [0], []⟩ c₀ u :=
  soundNet deeper_net (f := 0) (F := deeper) rfl rfl (Nat.zero_le _) run

-- A release before the recursive call is not a zero requirement.
example : checkNet (.leaf 0 ⟨⟨0, 0, [0], []⟩, [⟨[.rel 1, .call 0], [], true, [0], [], []⟩]⟩) = false := by
  decide

/-- The caller discharges the requirement of `unlock`. -/
example : (good.lookup 2).map (fun f => f.sum.req) = some 0 := by decide

-- A function that releases what it never acquired cannot claim no requirement.
example : check (table (line ⟨0, 0, [-1], []⟩ [.rel 1] [0]) lock nested again attempt) = false := by
  decide
-- A leak cannot claim balance.
example : check (table unlock (line ⟨0, 1, [0], []⟩ [.acq 1] [0]) nested again attempt) = false := by
  decide
-- A caller cannot hide a callee requirement.
example : check (.fork 1 (.leaf 0 unlock) (.leaf 1 (line ⟨0, 0, [-1], []⟩ [.call 0] [0]))) = false := by
  decide
-- A missing callee is rejected.
example : check (.leaf 0 (line ⟨0, 0, [0], []⟩ [.call 7] [0])) = false := by decide

def platform : Platform where
  archId := .custom "resource-test"
  memoryModel := .sequential
  ArchState := Unit
  ControlState := State
  TlbState := Unit
  PendingState := Unit
  MemoryState := Unit
  DeviceState := Unit
  IrqState := Unit
  IommuState := Unit
  BusState := Unit

def at_ (s : State) : MachineState platform where
  cpus := fun _ => ⟨(), s, (), ()⟩
  memory := fun _ => 0
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

def read (m : MachineState platform) : State := (m.cpus 0).control

def machine : MachineSemantics platform where
  step m _ m' := Step good (read m) (read m')

def entry : Block := ⟨[.call 1, .call 1, .call 0, .call 0], [], true, [0], [], []⟩

theorem safe : ContractSatisfied machine (at_ (initial 2 entry 0))
    (contract read nested.sum 2 entry 0) := by
  refine verified good_checked 2 nested entry rfl rfl 0 (by decide) _ _ _ ?_
  exact ⟨rfl, fun _ _ _ _ step => .tail (.refl _) step, trivial⟩

/-- The contract is not vacuous: the machine enters its first callee. -/
theorem moves : machine.step (at_ (initial 2 entry 0)) .tau
    (at_ ⟨0, false, [⟨1, 0, [.acq 1], none⟩, ⟨2, 0, [.call 1, .call 0, .call 0], none⟩]⟩) :=
  .call (G := lock) (B := ⟨[.acq 1], [], true, [0], [], []⟩) rfl rfl

/-- Saves the counter, calls a function that keeps a unit, and writes the saved
value back. The net change is the one at the save. -/
def restoring : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[.save, .call 1, .restore], [], true, [0], [], []⟩]⟩
def pair (caller : Fn) : Tree := .fork 1 (.leaf 0 caller) (.leaf 1 lock)

theorem restoring_checked : check (pair restoring) = true := by decide
-- The saved value includes what was acquired before the save.
example : check (pair ⟨⟨0, 2, [1], []⟩,
    [⟨[.acq 1, .save, .call 1, .restore], [], true, [0], [], []⟩]⟩) = true := by decide
-- A later block keeps the saved height.
example : check (pair ⟨⟨0, 1, [0], []⟩, [⟨[.save, .call 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], [(1, 0)], []⟩]⟩) = true := by decide
-- A restore needs a save in the same invocation.
example : check (pair ⟨⟨0, 1, [0], []⟩, [⟨[.call 1, .restore], [], true, [0], [], []⟩]⟩) = false := by
  decide
-- The saved value of a caller is not visible to its callee.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 0, [0], []⟩, [⟨[.save, .call 1], [], true, [0], [], []⟩]⟩)
    (.leaf 1 (line ⟨0, 0, [0], []⟩ [.restore] [0]))) = false := by decide
-- The restored value cannot be claimed as anything else.
example : check (pair ⟨⟨0, 1, [1], []⟩, restoring.blocks⟩) = false := by decide
-- A block cannot forget that a value was saved, or invent one.
example : check (pair ⟨⟨0, 1, [0], []⟩, [⟨[.save, .call 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [1], [(1, 1)], []⟩]⟩) = false := by decide

/-- The restore really removes the unit its callee kept. -/
example : Steps (pair restoring) ⟨3, false, [⟨0, 0, [.save, .call 1, .restore], none⟩]⟩
    ⟨3, false, []⟩ :=
  .tail (.tail (.tail (.tail (.tail (.tail (.refl _) .save)
    (.call (G := lock) (B := ⟨[.acq 1], [], true, [0], [], []⟩) rfl rfl)) .acq)
    (.ret (F := lock) (B := ⟨[.acq 1], [], true, [0], [], []⟩) rfl rfl rfl)) .restore)
    (.ret (F := restoring) (B := ⟨[.save, .call 1, .restore], [], true, [0], [], []⟩) rfl rfl rfl)

/-- Fixes the counter to one, whatever it was. -/
def setter : Fn := ⟨⟨0, 1, [], [1]⟩, [⟨[.set 1], [], true, [0], [], []⟩]⟩
def after (caller : Fn) : Tree := .fork 1 (.leaf 0 caller) (.leaf 1 setter)
/-- The constant absorbs the callee, and later changes are relative to it. -/
def reset : Fn := ⟨⟨0, 2, [], [2]⟩, [⟨[.call 1, .acq 1], [], true, [0], [], []⟩]⟩

theorem reset_checked : check (after reset) = true := by decide
-- A later block keeps the constant height.
example : check (after ⟨⟨0, 1, [], [0]⟩, [⟨[.call 1], [1], false, [0], [], []⟩,
    ⟨[.rel 1], [], true, [], [], [(.abs 1, none)]⟩]⟩) = true := by decide
-- The constant bounds what can be released, whatever the entry value.
example : check (after ⟨⟨5, 1, [], [0]⟩, [⟨[.call 1, .rel 2], [], true, [0], [], []⟩]⟩)
    = false := by decide
-- The outcome is neither a net change nor another constant.
example : check (after ⟨⟨0, 2, [2], []⟩, reset.blocks⟩) = false := by decide
example : check (after ⟨⟨0, 2, [], [1]⟩, reset.blocks⟩) = false := by decide
-- The peak covers the constant.
example : check (after ⟨⟨0, 1, [], [2]⟩, reset.blocks⟩) = false := by decide
-- A saved value survives a constant write and restores a net change.
example : check (after ⟨⟨0, 1, [0], []⟩,
    [⟨[.save, .call 1, .restore], [], true, [0], [], []⟩]⟩) = true := by decide

/-! Integer flag-mask guards at a concrete word width. The proposer's
`flags_only` checks only the low `width` bits, so the `Nat` lemmas take
that width and its truncated masked equality. -/

-- Bit 63 is the flag and the low 63 bits are the counter.
example : (2 ^ 63 - 1) &&& Solver.Resource.counterBits 64 (2 ^ 63) =
    Solver.Resource.counterBits 64 (2 ^ 63) := by decide

-- Clearing bit 62 of the counter breaks the and guard.
example : (2 ^ 63 - 1 ^^^ 2 ^ 62) &&& Solver.Resource.counterBits 64 (2 ^ 63) ≠
    Solver.Resource.counterBits 64 (2 ^ 63) := by decide

-- The preserved counter bit survives an admitted and, and a cleared bit is
-- witnessed by an input that sets only that bit.
example (x : Nat) :
    (x &&& (2 ^ 63 - 1)).testBit 62 = x.testBit 62 :=
  Solver.Resource.andMask_preserves_testBit
    (by decide : (2 ^ 63 - 1) &&& Solver.Resource.counterBits 64 (2 ^ 63) =
      Solver.Resource.counterBits 64 (2 ^ 63)) 62 (by decide) (by decide)

example : ((2 ^ 62) &&& (2 ^ 63 - 1 ^^^ 2 ^ 62)).testBit 62 = false ∧
    (2 ^ 62 : Nat).testBit 62 = true := by decide

-- An out-of-width operand bit is ignored by the or guard, as `flags_only`
-- masks it away; an in-width counter bit still breaks the guard.
example : (2 ^ 64 : Nat) &&& Solver.Resource.counterBits 64 (2 ^ 63) = 0 := by decide
example : (1 : Nat) &&& Solver.Resource.counterBits 64 (2 ^ 63) ≠ 0 := by decide

example (x : Nat) :
    (x ||| 2 ^ 64).testBit 62 = x.testBit 62 :=
  Solver.Resource.orMask_preserves_testBit
    (by decide : (2 ^ 64 : Nat) &&& Solver.Resource.counterBits 64 (2 ^ 63) = 0)
    62 (by decide) (by decide)

-- Setting a counter bit through the or is visible to the projection.
example : ((2 ^ 62) ||| 1).testBit 0 = true ∧ (2 ^ 62 : Nat).testBit 0 = false := by
  decide

/-- The entry value is discarded on the machine too. -/
example : Steps (after reset) ⟨7, false, [⟨0, 0, [.call 1, .acq 1], none⟩]⟩ ⟨2, false, []⟩ :=
  .tail (.tail (.tail (.tail (.tail (.refl _)
    (.call (G := setter) (B := ⟨[.set 1], [], true, [0], [], []⟩) rfl rfl)) .set)
    (.ret (F := setter) (B := ⟨[.set 1], [], true, [0], [], []⟩) rfl rfl rfl)) .acq)
    (.ret (F := reset) (B := ⟨[.call 1, .acq 1], [], true, [0], [], []⟩) rfl rfl rfl)

-- Owner-local counter steps satisfy the vendored mover validity conditions.
example (cell : MoverLogic.Tid → MoverLogic.Var) (inj : ∀ t u, cell t = cell u → t = u) :
    MoverLogic.Valid (counterMovers cell) := counter_valid cell inj

/-! Splits on a repeated branch value. Value 0 guards the acquisition in block 0
and the release in block 2. -/

def flagged (defs : List Nat) : Correlated.GFn :=
  [⟨[], [], [(1, some (0, true)), (2, some (0, false))], false⟩,
   ⟨[.acq 1], [], [(2, none)], false⟩,
   ⟨[], defs, [(3, some (0, true)), (4, some (0, false))], false⟩,
   ⟨[.rel 1], [], [(4, none)], false⟩, ⟨[], [], [], true⟩]

/-- Blocks 1, 2, 3 and 4 are copied per outcome; blocks 5 to 8 are the false side. -/
def copies : Fn :=
  ⟨⟨0, 1, [0], []⟩,
    [⟨[], [1, 5], false, [0], [], []⟩, ⟨[.acq 1], [2], false, [0], [], []⟩, ⟨[], [3], false, [1], [], []⟩,
     ⟨[.rel 1], [4], false, [1], [], []⟩, ⟨[], [], true, [0], [], []⟩, ⟨[], [6], false, [0], [], []⟩,
     ⟨[], [], true, [0], [], []⟩]⟩

def origin : List (Nat × Correlated.Facts) :=
  [(0, []), (1, [(0, true)]), (2, [(0, true)]), (3, [(0, true)]), (4, []),
   (2, [(0, false)]), (4, [])]

def splitOf (defs : List Nat) : Correlated.Split := ⟨0, flagged defs, origin⟩

theorem copies_checked : check (.leaf 0 copies) = true ∧
    Correlated.checkSplits (.leaf 0 copies) [splitOf []] = true := by decide

-- A block which defines the value again forgets it, so the dropped arms return.
example : Correlated.checkSplits (.leaf 0 copies) [splitOf [0]] = false := by decide
-- A copy cannot claim an outcome which no arm established.
example : Correlated.checkSplit copies
    ⟨0, flagged [], origin.set 5 (2, [(0, true)])⟩ = false := by decide
-- A split of a function without a summary is rejected.
example : Correlated.checkSplits (.leaf 0 copies) [⟨1, flagged [], origin⟩] = false := by decide

example : Correlated.CorrelatedVerified (.leaf 0 copies) [splitOf []] 0 :=
  Correlated.verified_correlated copies_checked.1 copies_checked.2 0
