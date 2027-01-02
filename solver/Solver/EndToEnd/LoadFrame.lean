import Solver.Flow.DefinedStores
import Solver.Llvm.Private
import Solver.EndToEnd.PrivateSlot

/-! Discharge the load-result contracts from byte facts at the actual read.
A shared write alone cannot protect a subsequent read against interference.
The frame must cover the translated bytes, including their poison marks. -/
namespace Solver.EndToEnd.LoadFrame
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t init : System p d} {l : Label} {slice : Option Dispatch.Names}

/-- A defined private write covers every subrange of the written slot. -/
theorem privateStore {m u : Mem} {block off size x start width : Nat}
    (wf : m.Wf) (write : m.storeLE block off size x false = some u)
    (lo : off ≤ start) (hi : start + width ≤ off + size) :
    u.hasPoison block start width = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, Mem.hasPoison_iff]
  rintro ⟨k, lt, bad⟩
  rw [(Mem.storeLE_spec wf write).2.2.2.2.1, ite_eq_left ⟨rfl, by omega, by omega⟩] at bad
  contradiction

/-- A constant image or an earlier write suffices if intervening steps
preserve definedness on the read footprint. Other bytes are unrestricted. -/
theorem ramFrame {pa : PhysAddr} {w : Nat}
    (clean : DMA.hasPoison s.memorySys.poison pa w = false)
    (kept : ∀ i, i < w → t.memorySys.poison (pa.toNat + i).toUInt64 = true →
      s.memorySys.poison (pa.toNat + i).toUInt64 = true) :
    DMA.hasPoison t.memorySys.poison pa w = false := by
  simp only [DMA.hasPoison, List.any_eq_false, List.mem_range] at clean ⊢
  exact fun i hi bad => clean i hi (kept i hi bad)

theorem ramStore (s : System p d) {pa : PhysAddr} {w : Nat} (x : UInt64)
    (width : 0 < w) (extent : pa.toNat + w ≤ 2^64) :
    DMA.hasPoison (DMA.store (base := platform p) (d := d) s pa w x false).memorySys.poison
      pa w = false :=
  DMA.hasPoison_mark _ _ _ _ width extent

/-- Forward an exact-width store through the existing non-escaping slot
machine. The ordinary hardware machine also needs the embedding's private
block reservation, so this result alone never closes its shared reads. -/
theorem slotForward {f : Frame} {prior : Rt} {slot n : String} {bits wa ra rest value q x}
    (pc : (s.cpus c).control = .running f)
    (body : f.block.body = ⟨some n, .load (.i bits) (.reg slot) ra⟩ :: rest)
    (localSlot : PrivateSlot.nonEscaping f.fn slot = true)
    (wf : prior.mem.Wf) (fits : bits ≤ 8 * typeSize (.i bits))
    (addr : evalVal prior 64 (.reg slot) = some q)
    (data : evalScalar prior bits value = some (.word x))
    (write : applyInstr prior none (.store (.i bits) (.reg slot) value wa) = some f.rt) :
    PrivateSlot.Own (p := p) (d := d) b c s .tau (setControl s c (resume f rest
      (f.rt.bindResult (some n) (.word (maskU bits x))))) := by
  have same : evalVal f.rt 64 (.reg slot) = some q := by
    obtain ⟨_, _, _, _, _, eq⟩ := store_writes addr write
    rw [eq]
    exact addr
  have read := load_after_store (elem := .i bits) (name' := some n) (align' := ra) wf fits addr data same write
  have move := PrivateSlot.Own.slot (p := p) (d := d) (b := b) f _ _ pc body localSlot
  simpa only [PrivateSlot.slotStep, read, Ty.bits] using move

/-- Lift an initialized image region to any reachable read lying wholly
inside it. Preservation is over physical bytes, so writes through aliases
must be covered as well. -/
theorem image {M : MachineSemantics (Dispatch.Target p d)} (region : PhysAddr → Prop)
    (clean : ∀ a, region a → init.memorySys.poison a = false)
    (keep : ∀ u l v, Reachable M init u → M.step u l v →
      ∀ a, region a → v.memorySys.poison a = true → u.memorySys.poison a = true)
    (reach : Reachable M init t) {pa : PhysAddr} {w : Nat}
    (inside : ∀ i, i < w → region (pa.toNat + i).toUInt64) :
    DMA.hasPoison t.memorySys.poison pa w = false := by
  have inv := Reachable.invariant_induction (M := M) (init := init)
    (Inv := fun u => Reachable M init u ∧ ∀ a, region a → u.memorySys.poison a = false)
    ⟨.refl _, clean⟩ (fun u l v h run =>
      ⟨h.1.step run, fun a ha => Bool.eq_false_iff.mpr fun bad =>
        Bool.eq_false_iff.mp (h.2 a ha) (keep u l v h.1 run a ha bad)⟩) t reach
  simp only [DMA.hasPoison, List.any_eq_false, List.mem_range]
  exact fun i hi => Bool.eq_false_iff.mp (inv.2 _ (inside i hi))

/-- Unmapped accesses and MMIO need no RAM premise. A private load that
cannot read its bytes faults before binding any result. -/
def ReadyAt (b : Binding) (c : CpuId) (slice : Option Dispatch.Names) (s : System p d) : Prop :=
  ∀ f n ty ptr a rest, (s.cpus c).control = .running f →
    f.block.body = ⟨some n, .load ty ptr a⟩ :: rest → Dispatch.demanded slice n = true →
    if internal f.rt (.load ty ptr a) then
      ∀ q, evalVal f.rt 64 ptr = some q →
        f.rt.mem.hasPoison (blockOf q) (ofsOf q) (typeSize ty) = false
    else
      ∀ pa w, access (resolve b s c) f.rt ty ptr = some (pa, w) →
        routed (p := p) (d := d) b s c pa w none = true →
        DMA.hasPoison s.memorySys.poison pa w = false

private theorem response {u : System p d} {res : EffectResponse} {pa w}
    (h : Handle p d b s c (.load .normal pa w .none) res l u)
    (clean : routed (p := p) (d := d) b s c pa w none = true →
      DMA.hasPoison s.memorySys.poison pa w = false) : ∃ x, res = .word x := by
  generalize eq : EffectRequest.load .normal pa w .none = req at h
  cases h with
  | read _ _ _ _ ram => cases eq; simp [readResponse, clean ram]
  | io =>
    unfold request at eq
    split at eq <;> cases eq
    simp_all
  | _ => cases eq

private theorem loaded_word {m : Mem} {block off : Nat} {ty : Ty} {v : Scalar}
    (load : m.loadScalar block off ty = some v)
    (clean : m.hasPoison block off (typeSize ty) = false) : ∃ x, v = .word x := by
  simp only [Mem.loadScalar, clean, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at load
  obtain ⟨_, _, origin, _, load⟩ := load
  repeat' split at load
  all_goals first
    | contradiction
    | exact ⟨_, (Option.some.inj load).symm⟩

theorem step (ready : ReadyAt b c slice s) (run : Interleave p d b s l t) :
    Dispatch.loadStep slice true (s.cpus c).control (t.cpus c).control := by
  intro _ diff f g n ty ptr a rest needed pc dest body
  have clean := ready f n ty ptr a rest pc body needed
  have cpu := (SSA.frame run c).resolve_left diff
  cases cpu with
  | ret => simp [setControl] at dest
  | tau x y start move =>
    rw [pc] at start
    cases start
    simp only [setControl, ↓reduceIte] at dest
    subst y
    unfold Effect.next at move
    simp only [body] at move
    split at move
    · rename_i inside
      rw [ite_eq_left inside] at clean
      split at move
      · rename_i u applied
        cases move
        simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at applied
        obtain ⟨q, addr, v, load, rfl⟩ := applied
        obtain ⟨x, rfl⟩ := loaded_word load (clean q addr)
        simp [Rt.bindResult, Rt.get, Rt.set]
      · contradiction
    · split at move <;> contradiction
  | vis u x req k res label start move handled =>
    rw [pc] at start
    cases start
    simp only [setControl, ↓reduceIte] at dest
    unfold Effect.next at move
    simp only [body] at move
    split at move
    · split at move
      · contradiction
      · cases move; contradiction
    · rename_i outside
      rw [ite_eq_right outside] at clean
      split at move
      · rename_i pa w ac
        cases move
        obtain ⟨v, rfl⟩ := response handled (clean pa w ac)
        cases dest
        simp [Rt.bindResult, Rt.get, Rt.set]
      · cases move; contradiction

theorem selectors (ready : ∀ u, Reachable (machine p d b) init u → ReadyAt b c slice u) :
    ContractSatisfied (machine p d b) init (Dispatch.loads p d c slice) :=
  ⟨trivial, fun u _ _ reach run => step (ready u reach) run,
    fun _ _ => trivial, fun _ _ _ => trivial⟩

theorem returningSelectors
    (ready : ∀ u, Reachable (Dispatch.returning p d b c) init u → ReadyAt b c slice u) :
    ContractSatisfied (Dispatch.returning p d b c) init (Dispatch.loads p d c slice) := by
  refine ⟨trivial, ?_, fun _ _ => trivial, fun _ _ _ => trivial⟩
  intro u _ _ reach run
  rcases run with hw | ret
  · exact step (ready u reach) hw
  cases ret with
  | resume _ _ _ _ _ _ pc call _ _ =>
    intro _ _ f _ _ _ _ _ _ _ start _ body
    rw [pc] at start
    cases start
    rw [call] at body
    cases body

theorem stores {ns : DefinedStores.Sources}
    (ready : ∀ u, Reachable (machine p d b) init u → ReadyAt b c (some ns.keys) u) :
    ContractSatisfied (machine p d b) init (DefinedStores.reads p d c ns) := by
  refine ⟨trivial, ?_, fun _ _ => trivial, fun _ _ _ => trivial⟩
  intro u l v reach run diff f pc
  unfold DefinedStores.ReadStep
  split
  · rename_i st rest g body dest
    unfold DefinedStores.LoadResult
    split
    · intro _ key
      obtain ⟨x, word⟩ := step (ready u reach) run rfl diff f g _ _ _ _ rest
        (by simp [Dispatch.demanded, key]) pc dest body
      simp [word]
    · trivial
  · trivial

end Solver.EndToEnd.LoadFrame
