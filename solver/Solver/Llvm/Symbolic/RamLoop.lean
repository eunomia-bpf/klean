import Solver.Llvm.Symbolic.Ram

/-!
Loops over translated RAM. `Ram.Returns` spends a fixed amount of fuel, which
cannot cover a trip count taken from an input. `Completes` leaves the amount
open, so every symbolic rule for one step still applies through `via`, and a
well-founded loop rule closes the back edge. The conclusion remains one
uninterrupted execution of the hardware machine under the supplied binding.
It is not a guarantee about other schedules or interference.
-/
namespace Klean.Llvm.Symbolic.Ram
open Solver.Core Solver.Machine Effect Effect.Hardware

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t : System p d} {post next : Post p d}

/-- Some finite amount of fuel reaches a return satisfying the postcondition.
Faults, unsupported operations and divergence do not satisfy it. -/
def Completes (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (post : Post p d) : Prop :=
  ∃ fuel, Returns p d b c fuel s post

theorem Completes.of_returns {fuel : Nat} (h : Returns p d b c fuel s post) :
    Completes p d b c s post := ⟨fuel, h⟩

/-- Reuse a one-step rule of the bounded replay. The rule is given for every
fuel, and the successor supplies the amount. -/
theorem Completes.via
    (rule : ∀ fuel, Returns p d b c fuel t next → Returns p d b c (fuel + 1) s post)
    (tail : Completes p d b c t next) : Completes p d b c s post :=
  let ⟨fuel, h⟩ := tail
  ⟨fuel + 1, rule fuel h⟩

/-- A larger amount of fuel never changes a successful replay. -/
theorem run_mono {n m : Nat} {res : Trace × System p d}
    (ok : run p d b c n s = some res) (le : n ≤ m) : run p d b c m s = some res := by
  induction n generalizing m s res with
  | zero =>
    cases pc : (s.cpus c).control <;> simp [run, pc] at ok
    cases m <;> simp [run, pc, ok]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [run] at ok ⊢
    split
    next pc => simpa [pc] using ok
    next running =>
      split at ok
      next x pc => exact absurd pc (running x)
      next =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok ⊢
        obtain ⟨move, step, ⟨tr, u⟩, path, out⟩ := ok
        exact ⟨move, step, (tr, u), ih path (by omega), out⟩

/-- The scheduler is deterministic, so a proof about one amount of fuel
constrains every successful replay from the same state. -/
theorem Completes.sound (h : Completes p d b c s post) {fuel : Nat} {tr : Trace}
    {u : System p d} (ok : run p d b c fuel s = some (tr, u)) :
    ∃ x, (u.cpus c).control = .halted x ∧ post tr u x := by
  obtain ⟨n, tr', u', x, path, done, spec⟩ := h
  have first := run_mono path (Nat.le_max_left n fuel)
  rw [run_mono ok (Nat.le_max_right n fuel)] at first
  cases first
  exact ⟨x, done, spec⟩

theorem Completes.machine_path (h : Completes p d b c s post) :
    ∃ tr t x, Steps (Hardware.machine p d b) s tr t ∧ t.iommu = s.iommu ∧
      (t.cpus c).control = .halted x ∧ post tr t x := by
  obtain ⟨_, h⟩ := h
  obtain ⟨tr, t, x, path, _, pins, done, spec⟩ := Ram.machine_path h
  exact ⟨tr, t, x, path, pins, done, spec⟩

theorem Completes.stop {x} (pc : (s.cpus c).control = .halted x) (result : post [] s x) :
    Completes p d b c s post := .of_returns (fuel := 0) (Ram.stop pc result)

/-- One scheduler step, including a single byte translation on a miss. -/
theorem Completes.advance {f m} (pc : (s.cpus c).control = .running f)
    (step : tick p d b c s = some m)
    (tail : let t := m.dest
      Completes p d b c t (fun tr => post (m.label :: tr))) :
    Completes p d b c s post :=
  Completes.via (fun _ => Ram.advance pc step) tail

/-- The rules below take their side conditions as propositions, so facts
that a loop invariant knows about translations or registers apply without
the state reducing to a literal. A page walk fills one missing byte. -/
theorem Completes.walk {v pa} (needed : missing b s c = some v)
    (miss : (s.cpus c).tlb v = none) (mapped : MMU.walk (s.memorySys.tables c) v = some pa)
    (tail : Completes p d b c
      { s with cpus := DMA.update s.cpus c { s.cpus c with
        tlb := (MMU.translate (s.memorySys.tables c) (s.cpus c).tlb v).2 } }
      (fun tr => post (.vis (.pageWalk c v.addr (some pa)) :: tr))) :
    Completes p d b c s post := by
  cases pc : (s.cpus c).control with
  | halted => simp [missing, operand, pc] at needed
  | faulted => simp [missing, operand, pc] at needed
  | running f =>
    let m : Move p d b s :=
      ⟨_, _, .hardware (.walk (base := Effect.platform p) (d := d) s c v miss), rfl⟩
    refine .advance (m := m) pc ?_ ?_
    · simp [tick, needed, miss, mapped, m, guard]
    · simpa only [m, mapped] using tail

/-- A shared load through present translations binds the marked bytes. -/
theorem Completes.load {f pa w k} (pc : (s.cpus c).control = .running f)
    (translated : missing b s c = none) (ok : supported f = true)
    (req : Effect.next (Hardware.resolve (p := p) (d := d) b s c) f =
      .vis (.load .normal pa w .none) k)
    (route : routed (p := p) (d := d) b s c pa w none = true)
    (tail : Completes p d b c
      (setControl (p := DMA.platform p d) s c (k (readResponse (p := p) (d := d) s pa w)))
      (fun tr => post (.vis (.memRead c .normal pa w (DMA.readLE s.memory pa w) .none) :: tr))) :
    Completes p d b c s post := by
  let m : Move p d b s :=
    ⟨_, _, .cpu c (routed_ready route) (.vis s _ f _ k _ _ pc req (.read s c pa w route)), rfl⟩
  refine .advance (m := m) pc ?_ tail
  simp only [tick, translated]
  split
  · rename_i g hg
    have eq := Control.running.inj (pc.symm.trans hg)
    subst g
    simp only [ok, ↓reduceDIte]
    split <;> grind
  · grind

/-- A defined shared store through present translations. -/
theorem Completes.store {f pa w x k} (pc : (s.cpus c).control = .running f)
    (translated : missing b s c = none) (ok : supported f = true)
    (req : Effect.next (Hardware.resolve (p := p) (d := d) b s c) f =
      .vis (.store .normal pa w x .none) k)
    (route : routed (p := p) (d := d) b s c pa w none = true) (fits : x.toNat < 2 ^ (8 * w))
    (tail : Completes p d b c
      (setControl (p := DMA.platform p d)
        (DMA.store (base := Effect.platform p) (d := d) s pa w x false) c (k .unit))
      (fun tr => post (.vis (.memWrite c .normal pa w x .none) :: tr))) :
    Completes p d b c s post := by
  let m : Move p d b s := ⟨_, _, .cpu c (routed_ready route)
    (.vis s _ f _ k _ _ pc req (.write s c pa w x route fits)), rfl⟩
  refine .advance (m := m) pc ?_ tail
  simp only [tick, translated]
  split
  · rename_i g hg
    have eq := Control.running.inj (pc.symm.trans hg)
    subst g
    simp only [ok, ↓reduceDIte]
    split <;> grind
  · grind

/-- A block edge whose target was decided by a separate argument, such as a
loop guard over symbolic inputs. -/
theorem Completes.jump {f dest blk} (pc : (s.cpus c).control = .running f)
    (empty : f.block.body = []) (localOk : localTerm f.block.term = true)
    (exit : finish f.rt f.fn.ret f.block.term = some (.jump dest))
    (found : f.fn.blocks.find? (fun a => a.label == dest) = some blk)
    (tail : Completes p d b c (setControl (p := DMA.platform p d) s c
      (.running ⟨f.fn, blk, f.rt.arrive f.block.label⟩)) (fun tr => post (.tau :: tr))) :
    Completes p d b c s post :=
  Completes.via (fun _ h => Ram.jump pc empty localOk exit ⟨blk, found, h⟩) tail

/-- A cut point knows its control only through an equation. Restating it in
the state lets the scheduler reduce while everything else stays abstract. -/
theorem Completes.at_control {x : Control} (pc : (s.cpus c).control = x)
    (h : Completes p d b c (setControl (p := DMA.platform p d) s c x) post) :
    Completes p d b c s post := by
  have same : setControl (p := DMA.platform p d) s c x = s := by
    subst x
    simp only [setControl]
    congr 1
    funext k
    by_cases hk : k = c <;> simp [hk]
  rwa [same] at h

/-- The loop rule. The invariant is indexed by a ghost measure and relates a
cut-point state to the postcondition still owed from there, which accounts
for the trace already emitted without naming it. One iteration can use the
conclusion at any state satisfying the invariant at a smaller index. Nested
loops can use a lexicographic index. -/
theorem Completes.loop {α : Type} {rel : α → α → Prop} (wf : WellFounded rel)
    (Inv : α → System p d → Post p d → Prop)
    (step : ∀ a s post, Inv a s post →
      (∀ a' t next, rel a' a → Inv a' t next → Completes p d b c t next) →
      Completes p d b c s post)
    {a : α} (h : Inv a s post) : Completes p d b c s post :=
  wf.induction (C := fun a => ∀ s post, Inv a s post → Completes p d b c s post) a
    (fun a ih s post inv => step a s post inv fun a' t next less inv' => ih a' less t next inv')
    s post h

end Klean.Llvm.Symbolic.Ram
