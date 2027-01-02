import Solver.Flow.Dispatch

/-! A bound on the number of steps taken by one LLVM invocation. A rank
records the remaining budget *after* each block's terminator. The checker
uses the actual dispatch lookup and the lengths of the emitted bodies.

`VerifiedReturning` covers functions that make calls or use `asm goto`: each
return to the selected CPU and each resumed `asm goto` counts as one of its own
steps. Callee and assembly steps are excluded. -/
namespace Solver.EndToEnd.StepBound
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

abbrev Ranks := List (String × Nat)

def credit (r : Ranks) (label : String) := (r.lookup label).getD 0

def cost (r : Ranks) (b : Block) := b.body.length + 1 + credit r b.label

def edges (f : Fn) (r : Ranks) (b : Block) : Bool :=
  (targets b.term).all fun dest =>
    ((f.blocks.find? fun a => a.label == dest).any fun a => cost r a ≤ credit r b.label)

def check (f : Fn) (r : Ranks) (limit : Nat) : Bool :=
  ((f.blocks.find? fun a => a.label == "entry").any fun a => cost r a == limit) &&
  f.blocks.all (edges f r)

def remaining (r : Ranks) : Control → Nat
  | .running f => cost r f.block
  | _ => 0

private def valid (r : Ranks) : Control → Prop
  | .running f => f.fn.blocks.all (edges f.fn r) = true ∧ edges f.fn r f.block = true
  | _ => True

private def drops (r : Ranks) (f : Frame) (x : Control) : Prop :=
  valid r x ∧ remaining r x < cost r f.block

private def decreases (r : Ranks) (f : Frame) : Outcome → Prop
  | .tau x => drops r f x
  | .ret v => drops r f (.halted v)
  | .vis _ k => ∀ res, drops r f (k res)

private theorem faulted (r : Ranks) (f : Frame) (why : String) :
    drops r f (.faulted why) := by
  refine ⟨trivial, ?_⟩
  simp only [remaining, cost]
  omega

private theorem descent {r : Ranks} {f : Frame} (addr : Resolve)
    (ok : valid r (.running f)) : decreases r f (next addr f) := by
  obtain ⟨all, here⟩ := ok
  unfold next
  split
  · split
    · exact fun _ => faulted ..
    dsimp only
    split
    · exact fun _ => faulted ..
    · refine ⟨trivial, ?_⟩
      simp only [remaining, cost]
      omega
    · rename_i dest dispatch
      split
      · exact fun _ => faulted ..
      · rename_i blk found
        have edge := List.all_eq_true.mp here dest (jump dispatch)
        simp only [found, Option.any_some, decide_eq_true_eq] at edge
        refine ⟨⟨all, List.all_eq_true.mp all blk (List.mem_of_find?_eq_some found)⟩, ?_⟩
        change cost r blk < cost r f.block
        unfold cost at *
        omega
  · rename_i st rest eq
    have tail (t : Rt) : drops r f (resume f rest t) := by
      refine ⟨⟨all, here⟩, ?_⟩
      simp [remaining, resume, cost, eq, Nat.add_assoc]
    dsimp only
    split
    · split
      · exact tail _
      · exact fun _ => faulted ..
    · split <;> repeat' first
        | exact fun _ => faulted ..
        | exact tail _
        | exact faulted ..
        | (intro res; cases res <;> dsimp only)
        | split

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t : System p d} {l : Label} {r : Ranks}

private theorem cpu (step : selected b c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control := by
  cases step with
  | tau f x pc h | ret f x pc h =>
    rw [pc] at ok ⊢
    have nextOk := descent (Hardware.resolve b s c) ok
    rw [h] at nextOk
    simp only [setControl, ↓reduceIte]
    exact nextOk
  | vis u f req k res l pc h _ =>
    rw [pc] at ok ⊢
    have nextOk := descent (Hardware.resolve b s c) ok
    rw [h] at nextOk
    simp only [setControl, ↓reduceIte]
    exact nextOk res

/-- One step of this invocation on the branching machine: a CPU step, the
return from one of its calls, or the branch taken by an `asm goto`. -/
def own (b : Binding) (c : CpuId) (s : System p d) (l : Label) (t : System p d) : Prop :=
  selected b c s l t ∨ Dispatch.CallReturn c s l t ∨ Dispatch.AsmGoto c s l t

private theorem resumed (step : Dispatch.CallReturn c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control := by
  cases step with
  | resume u f name a rest rt pc body external keeps =>
    rw [pc] at ok ⊢
    simp only [setControl, ↓reduceIte]
    refine ⟨ok, ?_⟩
    simp [remaining, Effect.resume, cost, body, Nat.add_assoc]

private theorem branched (step : Dispatch.AsmGoto c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control := by
  cases step with
  | resume u f a text effect t others dest blk rt pc empty term assembly outputFree listed
      found keeps =>
    rw [pc] at ok ⊢
    obtain ⟨all, here⟩ := ok
    have edge := List.all_eq_true.mp here dest (by rw [term]; exact listed)
    simp only [found, Option.any_some, decide_eq_true_eq] at edge
    simp only [setControl, ↓reduceIte]
    refine ⟨⟨all, List.all_eq_true.mp all blk (List.mem_of_find?_eq_some found)⟩, ?_⟩
    change cost r blk < cost r f.block
    unfold cost at *
    omega

/-- The machine of each contract family. -/
private def machine (returns : Bool) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  if returns then Dispatch.branching p d b c else Hardware.machine p d b

/-! Both machines use the same instrumented transition. The only difference
is whether callee returns and `asm goto` branches also consume credit. -/
private def counts (returns : Bool) (b : Binding) (c : CpuId) (s : System p d) :=
  if returns then own b c s else selected b c s

variable {returns : Bool}

private theorem counts_drop (run : counts returns b c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control := by
  cases returns
  · exact cpu run ok
  · exact Or.elim (show own b c s l t from run) (fun h => cpu h ok)
      (·.elim (fun h => resumed h ok) (fun h => branched h ok))

private theorem split_step (h : (machine returns p d b c).step s l t) :
    (t.cpus c).control = (s.cpus c).control ∨ counts returns b c s l t := by
  cases returns
  · exact frame h c
  · change (Dispatch.branching p d b c).step s l t at h
    rcases h with (hw | ret) | goto
    · exact (frame hw c).imp_right (fun run => Or.inl run)
    · exact .inr (.inr (.inl ret))
    · exact .inr (.inr (.inr goto))

/-- Count by transition, since the label alone cannot identify the CPU. -/
private def instrument (returns : Bool) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (a : System p d × Nat) (l : Label) (z : System p d × Nat) : Prop :=
  (machine returns p d b c).step a.1 l z.1 ∧
    (((z.1.cpus c).control = (a.1.cpus c).control ∧ z.2 = a.2) ∨
     (counts returns b c a.1 l z.1 ∧ z.2 = a.2 + 1))

private theorem erase (returns : Bool) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    GhostErasure (machine returns p d b c).step (instrument returns p d b c) where
  sound _ _ _ _ _ h := h.1
  complete s n l t step := by
    rcases split_step step with eq | run
    · exact ⟨n, step, .inl ⟨eq, rfl⟩⟩
    · exact ⟨n + 1, step, .inr ⟨run, rfl⟩⟩

private theorem budget {a z : System p d × Nat} {tr : Trace}
    (path : InstSteps (instrument returns p d b c) a tr z) (ok : valid r (a.1.cpus c).control) :
    z.2 + remaining r (z.1.cpus c).control ≤ a.2 + remaining r (a.1.cpus c).control := by
  induction path with
  | refl => exact Nat.le_refl _
  | step h _ ih =>
    rcases h.2 with ⟨eq, same⟩ | ⟨run, inc⟩
    · have tail := ih (by rwa [eq])
      rwa [same, eq] at tail
    · obtain ⟨after, lt⟩ := counts_drop run ok
      have tail := ih after
      omega

private def limits (returns : Bool) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (r : Ranks) (limit : Nat) : Contract (DMA.platform (platform p) d) where
  pre s := remaining r (s.cpus c).control = limit
  post s := (∀ l t, counts returns b c s l t →
      remaining r (t.cpus c).control < remaining r (s.cpus c).control) ∧
    ∀ tr t n, InstSteps (instrument returns p d b c) (s, 0) tr (t, n) →
      n + remaining r (t.cpus c).control ≤ remaining r (s.cpus c).control
  rely _ _ := True
  guarantee s t := remaining r (t.cpus c).control ≤ remaining r (s.cpus c).control
  traceSafe _ := True

/-- Entry must exist for every argument list and runtime. The contract
applies to any initial machine with that control, including pending DMA. -/
private def Checked (returns : Bool) (f : Fn) (r : Ranks) (limit : Nat) : Prop :=
  ∀ (args : List Word) (rt : Rt), ∃ x, enter f args rt = some x ∧
    ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) (s : System p d),
      (s.cpus c).control = x →
      ContractSatisfied (machine returns p d b c) s (limits returns p d b c r limit)

private theorem sound (returns : Bool) {f : Fn} {limit : Nat} (ok : check f r limit = true) :
    Checked returns f r limit := by
  intro args rt
  obtain ⟨entry, all⟩ := Bool.and_eq_true_iff.mp ok
  cases found : f.blocks.find? (fun a => a.label == "entry") with
  | none => simp [found] at entry
  | some blk =>
    simp only [found, Option.any_some, beq_iff_eq] at entry
    let x := Control.running ⟨f, blk, entryState f args rt⟩
    refine ⟨x, by simp [enter, found, x], ?_⟩
    intro p d b c s pc
    have start : valid r (s.cpus c).control := by
      rw [pc]
      exact ⟨all, List.all_eq_true.mp all blk (List.mem_of_find?_eq_some found)⟩
    have inv := View.frameLift_sound (M := machine returns p d b c) (Inv := valid r)
      (fun u => (u.cpus c).control)
      (fun a _ z => valid r a → valid r z)
      (fun _ _ _ h => (split_step h).imp_right fun run v => (counts_drop run v).1)
      start (fun _ _ _ v h => h v)
    refine ⟨?_, ?_, ?_, fun _ _ _ => trivial⟩
    · change remaining r (s.cpus c).control = limit
      rw [pc]
      exact entry
    · intro a l t reach h
      change remaining r (t.cpus c).control ≤ remaining r (a.cpus c).control
      rcases split_step h with same | run
      · simp only [same, Nat.le_refl]
      exact Nat.le_of_lt (counts_drop run (inv a reach)).2
    · intro a reach
      refine ⟨fun _ _ run => (counts_drop run (inv a reach)).2, ?_⟩
      intro tr t n path
      simpa using budget path (inv a reach)

def counted (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  instrument false p d b c

theorem erasure (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    GhostErasure (Hardware.machine p d b).step (counted p d b c) :=
  erase false p d b c

def contract (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  limits false p d b c

def Verified (f : Fn) (r : Ranks) (limit : Nat) : Prop := Checked false f r limit

theorem verified {f : Fn} {limit : Nat} (ok : check f r limit = true) :
    Verified f r limit := sound false ok

theorem Verified.satisfied {f : Fn} {limit : Nat} {args : List Word} {rt : Rt}
    (proof : Verified f r limit) (entry : enter f args rt = some (s.cpus c).control) :
    ContractSatisfied (Hardware.machine p d b) s (contract p d b c r limit) := by
  obtain ⟨x, start, sat⟩ := proof args rt
  exact sat p d b c s (Option.some.inj (entry.symm.trans start))

/-- At a reachable state the counter advances exactly on selected CPU
steps, even if an unrelated step could emit the same label. -/
theorem counted_iff {init : System p d} {limit n m : Nat}
    (sat : ContractSatisfied (Hardware.machine p d b) init (contract p d b c r limit))
    (reach : Reachable (Hardware.machine p d b) init s)
    (step : counted p d b c (s, n) l (t, m)) :
    m = n + 1 ↔ selected b c s l t := by
  rcases step.2 with ⟨same, eq⟩ | ⟨run, inc⟩
  · change (t.cpus c).control = (s.cpus c).control at same
    change m = n at eq
    constructor
    · intro h
      omega
    · intro run
      have lt := (sat.reachPost s reach).1 l t run
      rw [same] at lt
      exact (Nat.lt_irrefl _ lt).elim
  · exact ⟨fun _ => run, fun _ => inc⟩

/-- Every counted prefix fits the checked entry bound. No scheduling,
successful return or fault freedom hypothesis is needed. -/
theorem Verified.bound {f : Fn} {limit n : Nat} {args : List Word} {rt : Rt} {tr : Trace}
    (proof : Verified f r limit) (entry : enter f args rt = some (s.cpus c).control)
    (path : InstSteps (counted p d b c) (s, 0) tr (t, n)) : n ≤ limit := by
  have sat := proof.satisfied (b := b) entry
  have budgetLeft := (sat.reachPost s (Reachable.refl s)).2 tr t n path
  have initial : remaining r (s.cpus c).control = limit := sat.initPre
  omega

theorem Verified.discharge {f : Fn} {limit : Nat} {args : List Word} {rt : Rt}
    {name : String} {rest : List Assumption} {goal : Prop} (proof : Verified f r limit)
    (entry : enter f args rt = some (s.cpus c).control)
    (caller : AllAssumptionsHold (requiresContract (Hardware.machine p d b) s name
      (contract p d b c r limit) :: rest) → goal) :
    AllAssumptionsHold rest → goal := by
  exact Solver.EndToEnd.discharge caller (proof.satisfied entry)

def countedReturning (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  instrument true p d b c

theorem returningErasure (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    GhostErasure (Dispatch.branching p d b c).step (countedReturning p d b c) :=
  erase true p d b c

def returningContract (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  limits true p d b c

/-- The bound of `Verified` on the machine where calls may return and `asm goto`
resumes. Termination of callees and assembly is not claimed. -/
def VerifiedReturning (f : Fn) (r : Ranks) (limit : Nat) : Prop := Checked true f r limit

theorem verifiedReturning {f : Fn} {limit : Nat} (ok : check f r limit = true) :
    VerifiedReturning f r limit := sound true ok

/-- Every counted prefix, including returns from calls and `asm goto`
branches, fits the entry bound. -/
theorem VerifiedReturning.bound {f : Fn} {limit n : Nat} {args : List Word} {rt : Rt}
    {tr : Trace} (proof : VerifiedReturning f r limit)
    (entry : enter f args rt = some (s.cpus c).control)
    (path : InstSteps (countedReturning p d b c) (s, 0) tr (t, n)) : n ≤ limit := by
  obtain ⟨x, start, all⟩ := proof args rt
  have sat := all p d b c s (Option.some.inj (entry.symm.trans start))
  have budgetLeft := (sat.reachPost s (Reachable.refl s)).2 tr t n path
  have initial : remaining r (s.cpus c).control = limit := sat.initPre
  omega

end Solver.EndToEnd.StepBound
