import Solver.Binary.BlockLift
import Solver.Isa.Jit.Literal

/-! A concrete fetch and a decoded node retire to the same state. A rule
relates their steps on an invariant, which may depend on the current PC,
registers, memory and control state. Only selected steps need a guarantee. -/
namespace Solver.Binary.LinkedCfg
open Solver.Core Solver.Isa.Jit X86
open Solver.Isa.Jit.Expansion.X64 (fetch fetch_append)

def mirror (m : Mem) : PhysicalMemory := fun a => UInt8.ofBitVec (m.read a.toBitVec)

theorem mirror_fetch (m : Mem) (pc n : Nat) :
    Solver.Isa.Jit.Expansion.X64.fetch m (BitVec.ofNat 64 pc) n =
      (Solver.Machine.Image.fetch (mirror m) pc n).map UInt8.toBitVec := by
  simp [fetch, Solver.Machine.Image.fetch_range, List.range'_eq_map_range, mirror,
    Function.comp_def]
  exact fun _ _ => rfl

/-- Copy the concrete executable slice over arbitrary initial data. -/
def overlay (m : Mem) (pc : Nat) : Bytes → Mem
  | [] => m
  | b :: bs => (overlay m (pc + 1) bs).write (BitVec.ofNat 64 pc) b

theorem fetched (m : Mem) (pc : Nat) (bs : Bytes) (bound : pc + bs.length ≤ 2^64) :
    fetch (overlay m pc bs) (BitVec.ofNat 64 pc) bs.length = bs := by
  induction bs generalizing pc with
  | nil => simp [fetch]
  | cons b bs ih =>
    simp only [List.length_cons] at bound
    rw [List.length_cons, Nat.add_comm, fetch_append]
    have first : ∀ v : Mem, fetch (v.write (BitVec.ofNat 64 pc) b) (BitVec.ofNat 64 pc) 1 = [b] :=
      fun v => by simp [fetch, List.range_one]
    rw [overlay, first, List.singleton_append, ← BitVec.ofNat_add]
    congr 1
    refine Eq.trans ?_ (ih (pc + 1) (by omega))
    apply List.map_congr_left
    intro j hj
    apply Mem.read_write_ne
    rw [← BitVec.ofNat_add]
    intro eq
    have hn := congrArg BitVec.toNat eq
    have hj' := List.mem_range.mp hj
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pc < 2^64 by omega),
      Nat.mod_eq_of_lt (show pc + 1 + j < 2^64 by omega)] at hn
    omega

/-- A failed decode leaves the successor unconstrained. -/
@[simp] def retireAt {α σ : Type} (decode : Bytes → Option α) (c : Cpu) (b : Bytes)
    (concrete : Bool) (next : α → σ) (t : σ) : Prop :=
  match decode (if concrete then fetch c.mem c.rip b.length else b) with
  | none => True
  | some a => t = next a

theorem retire_iff {α σ : Type} {decode : Bytes → Option α} {c : Cpu} {b : Bytes}
    {a : α} (hit : fetch c.mem c.rip b.length = b) (dec : decode b = some a)
    {concrete : Bool} {next : α → σ} {t : σ} :
    retireAt decode c b concrete next t ↔ t = next a := by simp [retireAt, hit, dec]

variable {p : Platform} {M N : MachineSemantics p} {I : MachineState p → Prop}
  {G R : MachineState p → MachineState p → Prop} {s t : MachineState p} {tr : Trace}

def Rule (M N : MachineSemantics p) (I : MachineState p → Prop)
    (G : MachineState p → MachineState p → Prop) : Prop :=
  ∀ ⦃s l t⦄, I s → M.step s l t → I t ∧ G s t ∧ N.step s l t

def Rule.simulation (h : Rule M N I G) : ForwardSim M N some where
  rel u v := I u ∧ u = v
  sim := by
    rintro u l v _ ⟨ok, rfl⟩ step
    obtain ⟨next, _, lifted⟩ := h ok step
    exact ⟨v, Steps.single lifted, next, rfl⟩

theorem Rule.replay (h : Rule M N I G) (init : I s) (path : Steps M s tr t) :
    Steps N s (mapTrace some tr) t ∧ I t := by
  obtain ⟨_, lifted, final, rfl⟩ := h.simulation.sound_steps path (s₂ := s) ⟨init, rfl⟩
  exact ⟨lifted, final⟩

def mix (M : MachineSemantics p) (R : MachineState p → MachineState p → Prop) :
    MachineSemantics p := ⟨fun u l v => M.step u l v ∨ R u v⟩

theorem Rule.rely (h : Rule M N I G) (keep : ∀ ⦃u v⦄, I u → R u v → I v) :
    Rule (mix M R) (mix N R) I (fun u v => G u v ∨ R u v) := by
  rintro u l v ok (own | env)
  · obtain ⟨next, frame, lifted⟩ := h ok own
    exact ⟨next, .inl frame, .inl lifted⟩
  · exact ⟨keep ok env, .inr env, .inr env⟩

theorem Rule.ranked (h : Rule M N I G) (rank : MachineState p → Nat)
    (less : ∀ ⦃u l v⦄, I u → M.step u l v → rank v < rank u)
    (init : I s) (path : Steps M s tr t) : tr.length + rank t ≤ rank s := by
  induction path with
  | refl => simp
  | step first _ ih =>
    rw [List.length_cons, Nat.succ_add]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (h init first).1) (less init first))

theorem Rule.verified {c : Contract p} (h : Rule M N I c.guarantee)
    (init : I s) (pre : c.pre s) (post : ∀ u, I u → c.post u)
    (safe : ∀ ⦃tr t⦄, Steps M s tr t → c.traceSafe tr) : ContractSatisfied M s c :=
  ⟨pre, fun _ _ _ ⟨_, path⟩ step => (h (h.replay init path).2 step).2.1,
    fun u ⟨_, path⟩ => post u (h.replay init path).2, fun _ _ path => safe path⟩

end Solver.Binary.LinkedCfg
